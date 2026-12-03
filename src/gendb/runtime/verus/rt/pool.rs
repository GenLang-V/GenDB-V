// FRAMEWORK FILE (TRUSTED): the worker pool of the parallel runtime crate `gendb_rt` (`runtime/verus/rt/pool.rs`).
//
// Plain safe Rust (`#![deny(unsafe_code)]` in the crate root; the crate's one `unsafe` call is in `placement.rs`):
// rustc checks its memory safety; Verus never sees it.
// What is trusted is its behaviour, stated by the contracts of `lib.rs` and the claim's assumptions `threads` and
// `fair_scheduling` (`gendb_verification::obligations::claim`):
// - `spawn` records a closure; the next `join` on the pool hands every closure recorded so far to the pool as one batch,
//   in the reverse order of their spawns (`fork_join` spawns its tasks from the back, so they start in task order);
// - every closure of a batch runs exactly once, on a pool thread or on a joining thread: each one is claimed by one
//   atomic increment of its batch's next index;
// - `join` returns the value of its closure after that closure has returned; the task's mutexes and its `finished` flag
//   order the closure's writes before `join`'s return (happens-before). While its closure has not finished, `join` runs
//   unclaimed closures itself (the calling thread is one of the call's workers), then waits: it spins, then parks until
//   the thread that runs its closure wakes it. No closure waits for a join: once published it is either claimed
//   (running or finished) or claimable by the joining thread, which claims until none is left;
// - when `join` returns, the closure and every value it captured have been dropped: the closure is consumed by its
//   call, before its value is stored;
// - a closure that unwinds aborts the process (no status, no rows); so does a failed thread start, a poisoned lock, or a
//   `join` inside a closure (a task that waits for a task; GenDB's query crates cannot do it, because a task cannot
//   reach a `Dispatch`);
// - at most `workers` closures run at a time per calling thread: pool threads with an index below `workers - 1` take
//   closures of a batch, one at a time each, and the joining thread is the other worker; `workers` is the worker count
//   of the current call (`begin_call`). A 1-worker call runs every closure on its calling thread.
// Costs (measured): a spawn is one allocation (the task: its closure
// or value, its flags) and an uncontended lock; a publication is one write lock of the board and one increment of the
// publication count; a claim is one atomic increment; a join of a finished closure takes its value under an
// uncontended lock. The earlier pool paid per task a global lock, two allocations, a condition variable and one wake.
// Waking: every publication starts a rally (`Pool::rally`): the calling thread wakes up to [`WAKE_FANOUT`] parked
// threads that may serve the call, and each thread woken while a call runs wakes as many more, until the rally's count
// (the batch's closures but one, at most the call's pool threads) is reached or none is parked. A wake costs the waking
// thread one system call (about 3 us on the measured host) and the woken one up to the exit latency of its core's idle
// state; the tree spreads the system calls over the threads. (Waking the call's threads already at `begin_call` was
// measured and left out: the serial start of a real call outlasted the spin, so the threads parked again.)
// Spinning: a pool thread that finds nothing to take, and a joining thread whose closure runs elsewhere, spin on a
// counter (the CPU's pause hint, and a yield of the CPU to any other runnable thread there every few us) before they
// park: for at most [`SPIN_IN_CALL`] while a call runs (from `begin_call` to `end_call`: a `fork_join` that follows a
// shorter serial part finds the threads awake), for at most [`SPIN_BETWEEN_CALLS`] after it. So a process idle between
// calls burns at most [`SPIN_BETWEEN_CALLS`] of CPU per pool thread after its last call, and a call at most
// [`SPIN_IN_CALL`] per pool thread and serial part. Pool threads with an index at or above the call's `workers - 1`
// park at once.
// A thread starts when a batch has more closures than the pool has threads for it (up to `workers - 1`), so a call that
// needs few threads starts few. When it starts, pool thread `index` binds itself to the CPUs of one physical core,
// chosen by `placement.rs` (the first threads on distinct cores, alternating the NUMA nodes), read once per pool, on
// the calling thread, by `prepare` (the host calls it through the shim before it binds its calling thread to one node,
// `runtime/src/worker/calling_thread.rs`) or else at the pool's first `begin_call`: from the CPUs the process gave that
// thread before anything narrowed it, so a thread started later still takes its core among all of them. Without it a
// child's pool threads stayed near the thread that started them, mostly on one node, often two per core (measured;
// `placement.rs`).
// Profile (`profile.rs`, performance only, off unless the host turns it on: one phase per `fork_join`).
// What survives a call: the pool threads (parked, holding no closure) and the allocator's free memory. No closure,
// captured value or result of one call is reachable from the next: a closure is consumed when it runs, its value is
// taken by its join, and `end_call` drops the call's batches.
// One pool per loaded library: each library links its own copy of this crate; GenDB never unloads a library, so pool
// threads never outlive their code. Calls of one process run one at a time (the worker child).

use super::placement::{self, Placement};
use super::profile::{CallProfile, Profile};
use std::cell::Cell;
use std::collections::VecDeque;
use std::io::Write;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, OnceLock, RwLock};
use std::thread::Thread;
use std::time::{Duration, Instant};

/// How long a thread with nothing to do spins while a call runs, before it parks: about what a park costs when the
/// thread is needed again (a wake: about 3 us of system call on the waking thread, then up to the exit latency of the
/// woken core's deepest idle state, 133 us for C6 on the measured host), so that spinning, then parking, costs at most
/// about twice the better of the two choices made in hindsight. The serial parts between the `fork_join`s of a call
/// that are shorter find the threads awake.
pub const SPIN_IN_CALL: Duration = Duration::from_micros(200);

/// How long a thread with nothing to do spins after the call ended (`end_call`), before it parks.
pub const SPIN_BETWEEN_CALLS: Duration = Duration::from_micros(50);

/// How many parked pool threads a thread wakes in a rally: the calling thread when it publishes, and every pool thread
/// woken while a call runs (so the call's threads wake as a tree; module documentation).
pub const WAKE_FANOUT: usize = 4;

/// The most pool threads (one bit each in the sleepers' mask): the host's largest worker count is 64, the calling
/// thread being one of them.
pub const MAX_POOL_THREADS: usize = 64;

/// A value alone on its cache lines (two lines: the adjacent-line prefetcher pairs them): a counter that many threads
/// write or poll must not share a line with another one.
#[repr(align(128))]
struct Alone<T>(T);

/// One spawned closure, its value's place and the thread that waits for it: one allocation per task. The closure,
/// then its value, lives in one slot under one lock.
struct Task<F, Ret> {
    finished: AtomicBool,
    /// Set by a joining thread before it parks; the thread that finishes the closure then wakes `waiter`.
    waited: AtomicBool,
    slot: Mutex<Slot<F, Ret>>,
    waiter: Mutex<Option<Thread>>,
}

/// A task's closure, then its value.
enum Slot<F, Ret> {
    Closure(F),
    Running,
    Value(Ret),
    Taken,
}

/// A task as a batch holds it: its closure's type erased.
trait Run: Send + Sync {
    /// Run the closure (once: a second call finds it taken), call `returned` (the profile's record of the run, which
    /// must precede the join), then store its value and wake the joining thread if it parked.
    fn run(&self, returned: &dyn Fn());
}

/// A task as its handle holds it: its closure's type erased.
trait Outcome<Ret>: Send + Sync {
    fn finished(&self) -> bool;
    /// The closure's value, once (`None` before it has finished, or after it was taken).
    fn take(&self) -> Option<Ret>;
    /// Park the calling thread until the closure has finished (the thread that finishes it wakes it).
    fn park_until_finished(&self);
}

impl<F, Ret> Run for Task<F, Ret>
where
    F: FnOnce() -> Ret + Send,
    Ret: Send,
{
    fn run(&self, returned: &dyn Fn()) {
        let closure = {
            let mut slot = lock(&self.slot);
            match std::mem::replace(&mut *slot, Slot::Running) {
                Slot::Closure(closure) => closure,
                other => {
                    *slot = other;
                    return;
                }
            }
        };
        // The closure is consumed by its call: every value it captured is dropped before its value is stored.
        let value = closure();
        returned();
        *lock(&self.slot) = Slot::Value(value);
        self.finished.store(true, Ordering::SeqCst);
        if self.waited.load(Ordering::SeqCst) {
            if let Some(waiter) = lock(&self.waiter).take() {
                waiter.unpark();
            }
        }
    }
}

impl<F, Ret> Outcome<Ret> for Task<F, Ret>
where
    F: FnOnce() -> Ret + Send,
    Ret: Send,
{
    fn finished(&self) -> bool {
        self.finished.load(Ordering::Acquire)
    }

    fn take(&self) -> Option<Ret> {
        let mut slot = lock(&self.slot);
        match std::mem::replace(&mut *slot, Slot::Taken) {
            Slot::Value(value) => Some(value),
            other => {
                *slot = other;
                None
            }
        }
    }

    fn park_until_finished(&self) {
        // The waiter is recorded before `waited` is set, and `waited` before `finished` is read; the finishing thread
        // sets `finished` before it reads `waited` (both sequentially consistent): one of the two sees the other.
        *lock(&self.waiter) = Some(std::thread::current());
        self.waited.store(true, Ordering::SeqCst);
        while !self.finished.load(Ordering::SeqCst) {
            std::thread::park();
        }
    }
}

/// The handle of one spawned closure: its value, once the closure has returned (`join`).
pub struct Ticket<Ret> {
    task: Arc<dyn Outcome<Ret>>,
}

/// The closures handed to the pool by one `join`, in the order they start; each claimed once by `next`.
struct Batch {
    tasks: Box<[Arc<dyn Run>]>,
    next: Alone<AtomicUsize>,
    /// Pool threads with an index below this take its closures: the call's workers minus the joining thread.
    pool_threads: usize,
}

impl Batch {
    fn unclaimed(&self) -> usize {
        self.tasks.len().saturating_sub(self.next.0.load(Ordering::Relaxed))
    }

    /// The next unclaimed closure, now claimed by the caller; `None` when every closure is claimed.
    fn claim(&self) -> Option<&Arc<dyn Run>> {
        if self.unclaimed() == 0 {
            return None;
        }
        self.tasks.get(self.next.0.fetch_add(1, Ordering::Relaxed))
    }
}

/// A pool of worker threads (module documentation). The process's pool is [`global`].
#[repr(align(128))]
pub struct Pool {
    /// Closures spawned and not yet handed to the pool, in spawn order (`join` publishes them).
    pending: Mutex<Vec<Arc<dyn Run>>>,
    /// Batches with unclaimed closures, oldest first: read by pool threads looking for work, written by `publish`.
    board: RwLock<VecDeque<Arc<Batch>>>,
    /// The batch the joining thread claims from (its last publication), so that a `join` needs no look at the board.
    joining: Mutex<Option<Arc<Batch>>>,
    /// Counts the batches published: a thread that found nothing waits for it to change.
    published: Alone<AtomicU64>,
    /// Bit `k` set: pool thread `k` parks, or is about to, until a wake.
    sleeping: Alone<AtomicU64>,
    /// Parked threads still to wake in the current rally (`rally`).
    to_wake: Alone<AtomicUsize>,
    /// The worker count of the current call (at least 1), set by `begin_call`.
    workers: AtomicUsize,
    /// Whether a call runs (`begin_call` to `end_call`): the spin bound, and whether a woken thread wakes more.
    in_call: AtomicBool,
    /// Batches that left the board or the joining thread, dropped when the joining thread would wait or the call ends
    /// (freeing their tasks is the joining thread's work, off the path to the batch's first closures).
    retired: Mutex<Vec<Arc<Batch>>>,
    /// Pool threads started so far (indices `0..started`); each lives as long as the process.
    started: Mutex<usize>,
    /// Each started pool thread's handle, by index (to wake it).
    threads: Box<[OnceLock<Thread>]>,
    /// The cores pool threads bind themselves to, read from the system by `prepare` or the first `begin_call` (or by the
    /// first thread that starts, when a closure was submitted without either) (`None`: it could not be read; threads
    /// keep the CPUs they inherit).
    placement: OnceLock<Option<Placement>>,
    profile: Profile,
}

thread_local! {
    /// Whether this thread is a pool thread (of any pool).
    static ON_POOL_THREAD: Cell<bool> = const { Cell::new(false) };
    /// Whether this thread runs a closure now (a joining thread that helps).
    static IN_TASK: Cell<bool> = const { Cell::new(false) };
}

impl Pool {
    pub fn new() -> Self {
        Pool {
            pending: Mutex::new(Vec::new()),
            board: RwLock::new(VecDeque::new()),
            joining: Mutex::new(None),
            published: Alone(AtomicU64::new(0)),
            sleeping: Alone(AtomicU64::new(0)),
            to_wake: Alone(AtomicUsize::new(0)),
            workers: AtomicUsize::new(1),
            in_call: AtomicBool::new(false),
            retired: Mutex::new(Vec::new()),
            started: Mutex::new(0),
            threads: (0..MAX_POOL_THREADS).map(|_| OnceLock::new()).collect(),
            placement: OnceLock::new(),
            profile: Profile::new(),
        }
    }

    /// Pool threads that may take closures of the current call: the workers minus the joining thread.
    fn pool_threads(&self) -> usize {
        self.workers.load(Ordering::Relaxed).saturating_sub(1).min(MAX_POOL_THREADS)
    }

    /// How long a thread with nothing to do spins now.
    fn spin_bound(&self) -> Duration {
        if self.in_call.load(Ordering::Relaxed) { SPIN_IN_CALL } else { SPIN_BETWEEN_CALLS }
    }

    /// Spin until `done()` holds or the spin bound has passed; whether it holds. Every 64 pause hints (a few us) the
    /// thread yields its CPU to any other runnable thread there (a pool thread bound to the same core, the calling
    /// thread), so a spinning thread never holds back one that has work.
    fn spin_until(&self, done: impl Fn() -> bool) -> bool {
        let start = Instant::now();
        loop {
            for _ in 0..64 {
                if done() {
                    return true;
                }
                std::hint::spin_loop();
            }
            if start.elapsed() >= self.spin_bound() {
                return done();
            }
            std::thread::yield_now();
        }
    }

    /// Drop the retired batches (on the joining thread, when it would wait, and at the end of the call).
    fn drop_retired(&self) {
        let retired = std::mem::take(&mut *lock(&self.retired));
        drop(retired);
    }

    /// The oldest batch with an unclaimed closure that a thread may take: pool thread `index`, or any (a joining
    /// thread, `None`).
    fn batch_for(&self, index: Option<usize>) -> Option<Arc<Batch>> {
        let board = self.board.read().unwrap_or_else(|_| abort("a pool lock is poisoned"));
        board.iter().find(|batch| batch.unclaimed() > 0 && index.is_none_or(|k| k < batch.pool_threads)).cloned()
    }

    /// Put `batch` on the board (none: only clear it); returns the batches whose closures are all claimed, which leave
    /// it (the caller drops them).
    fn post(&self, batch: Option<Arc<Batch>>) -> Vec<Arc<Batch>> {
        let mut board = self.board.write().unwrap_or_else(|_| abort("a pool lock is poisoned"));
        let mut left = vec![];
        let mut kept = VecDeque::with_capacity(board.len() + 1);
        for posted in board.drain(..) {
            if posted.unclaimed() > 0 { kept.push_back(posted) } else { left.push(posted) }
        }
        kept.extend(batch);
        *board = kept;
        left
    }

    /// The joining thread's batch with an unclaimed closure: its last publication, else one from the board.
    fn batch_for_joiner(&self) -> Option<Arc<Batch>> {
        let mut joining = lock(&self.joining);
        if joining.as_ref().is_none_or(|batch| batch.unclaimed() == 0) {
            *joining = self.batch_for(None);
        }
        joining.clone()
    }

    /// Have up to `threads` parked threads of the current call woken, as a tree: this thread wakes up to
    /// [`WAKE_FANOUT`] of them, and each woken one wakes as many more (`serve`) until `threads` were woken or none is
    /// parked. The count bounds the tree: a thread that parks again is not woken again by it.
    fn rally(&self, threads: usize) {
        self.to_wake.0.store(threads, Ordering::SeqCst);
        self.wake_some();
    }

    /// Wake up to [`WAKE_FANOUT`] parked pool threads that may serve the current call, lowest index first, while the
    /// current rally's count lasts.
    fn wake_some(&self) {
        let pool_threads = self.pool_threads();
        for _ in 0..WAKE_FANOUT {
            if self.to_wake.0.fetch_update(Ordering::SeqCst, Ordering::SeqCst, |left| left.checked_sub(1)).is_err() {
                return;
            }
            if !self.wake_one(pool_threads) {
                self.to_wake.0.store(0, Ordering::SeqCst);
                return;
            }
        }
    }

    /// Wake the parked pool thread with the lowest index below `pool_threads`; whether there was one.
    fn wake_one(&self, pool_threads: usize) -> bool {
        loop {
            let parked = self.sleeping.0.load(Ordering::SeqCst);
            let index = parked.trailing_zeros() as usize;
            if parked == 0 || index >= pool_threads {
                return false;
            }
            let bit = 1u64 << index;
            if self.sleeping.0.fetch_and(!bit, Ordering::SeqCst) & bit != 0 {
                if let Some(thread) = self.threads[index].get() {
                    thread.unpark();
                }
                return true;
            }
        }
    }
}

impl Default for Pool {
    fn default() -> Self {
        Pool::new()
    }
}

/// The pool of this process (of this library's copy of the crate).
pub fn global() -> &'static Pool {
    static POOL: OnceLock<Pool> = OnceLock::new();
    POOL.get_or_init(Pool::new)
}

/// Ends the process with `why` on stderr: no status, no rows.
fn abort(why: &str) -> ! {
    let _ = writeln!(std::io::stderr(), "gendb_rt: {why}; aborting the process");
    std::process::abort()
}

/// A lock of the pool. No thread panics while holding one (closures run outside every pool lock and an unwind aborts),
/// so a poisoned lock means the runtime is broken: abort.
fn lock<T: ?Sized>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(|_| abort("a pool lock is poisoned"))
}

/// Start pool threads until `wanted` exist (they stay for the life of the process).
fn start_threads(pool: &'static Pool, wanted: usize) {
    let mut started = lock(&pool.started);
    while *started < wanted.min(MAX_POOL_THREADS) {
        let index = *started;
        let spawned = std::thread::Builder::new().name(format!("gendb-rt-{index}")).spawn(move || serve(pool, index));
        if spawned.is_err() {
            abort("a pool thread could not be started");
        }
        *started += 1;
    }
}

/// Set the worker count of the call that starts now (the shim calls it before the verified entry): at most `workers`
/// closures run at a time from now on (at least 1): the joining thread and `workers - 1` pool threads. Threads start
/// and wake when batches need them. The first call reads the placement unless `prepare` did (module documentation).
pub fn begin_call(pool: &'static Pool, workers: usize) {
    prepare(pool);
    pool.workers.store(workers.max(1), Ordering::Relaxed);
    pool.in_call.store(true, Ordering::Relaxed);
    pool.profile.begin_call();
}

/// The call has returned (the shim calls it after the verified entry): its batches are dropped, idle threads spin no
/// longer than [`SPIN_BETWEEN_CALLS`], and the call's profile ends here.
pub fn end_call(pool: &'static Pool) {
    pool.in_call.store(false, Ordering::Relaxed);
    pool.to_wake.0.store(0, Ordering::SeqCst);
    let joined = lock(&pool.joining).take();
    let left = pool.post(None);
    drop((joined, left));
    pool.drop_retired();
    pool.profile.end_call();
}

/// Read the placement now, once per pool, from the CPUs the calling thread may use now (module documentation).
pub fn prepare(pool: &'static Pool) {
    pool.placement.get_or_init(Placement::of_system);
}

/// Record `f` for the pool; it starts once a `join` publishes it (module documentation); its value arrives through the
/// returned ticket.
pub fn spawn<F, Ret>(pool: &'static Pool, f: F) -> Ticket<Ret>
where
    F: FnOnce() -> Ret + Send + 'static,
    Ret: Send + 'static,
{
    let task = Arc::new(Task {
        finished: AtomicBool::new(false),
        waited: AtomicBool::new(false),
        slot: Mutex::new(Slot::Closure(f)),
        waiter: Mutex::new(None),
    });
    let run: Arc<dyn Run> = task.clone();
    lock(&pool.pending).push(run);
    pool.profile.spawned();
    Ticket { task }
}

/// Hand every recorded closure to the pool as one batch, in the reverse order of their spawns: start the pool threads
/// it can use (up to `workers - 1`, at most one per closure but the joining thread's) and wake as many parked ones (a
/// rally). Earlier batches whose closures are all claimed are retired (dropped later).
fn publish(pool: &'static Pool) {
    let mut tasks = {
        let mut pending = lock(&pool.pending);
        if pending.is_empty() {
            return;
        }
        std::mem::take(&mut *pending)
    };
    tasks.reverse();
    let helpers = tasks.len() - 1;
    let pool_threads = pool.pool_threads();
    start_threads(pool, pool_threads.min(helpers));
    let batch = Arc::new(Batch { tasks: tasks.into_boxed_slice(), next: Alone(AtomicUsize::new(0)), pool_threads });
    let earlier = lock(&pool.joining).replace(Arc::clone(&batch));
    let left = pool.post(Some(batch));
    pool.published.0.fetch_add(1, Ordering::SeqCst);
    pool.rally(helpers.min(pool_threads));
    let mut retired = lock(&pool.retired);
    retired.extend(earlier);
    retired.extend(left);
}

/// Run one claimed closure on this thread (pool thread `thread`, or the joining thread: `None`); an unwind aborts.
fn run_task(pool: &'static Pool, task: &dyn Run, thread: Option<usize>) {
    let timer = pool.profile.task_starts();
    let returned = || {
        if let Some(timer) = &timer {
            pool.profile.task_ended(timer, thread);
        }
    };
    IN_TASK.with(|on| on.set(true));
    if std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| task.run(&returned))).is_err() {
        abort(&format!("a task unwound on {}", std::thread::current().name().unwrap_or("the calling thread")));
    }
    IN_TASK.with(|on| on.set(false));
}

/// The value of the ticket's closure, once it has returned. Publishes the recorded closures first, then runs unclaimed
/// closures until its own has finished, then waits for it (module documentation). Called on a pool thread or inside a
/// closure, it aborts.
pub fn join<Ret>(pool: &'static Pool, ticket: Ticket<Ret>) -> Ret {
    if ON_POOL_THREAD.with(Cell::get) || IN_TASK.with(Cell::get) {
        abort("a task waited for another task (a join inside a task)");
    }
    publish(pool);
    let task = ticket.task;
    while !task.finished() {
        match pool.batch_for_joiner() {
            Some(batch) => {
                while !task.finished() {
                    let Some(other) = batch.claim() else { break };
                    run_task(pool, &**other, None);
                }
            }
            // Every closure is claimed: the ticket's runs on a pool thread, or has finished.
            None => {
                pool.drop_retired();
                if !pool.spin_until(|| task.finished()) {
                    task.park_until_finished();
                }
            }
        }
    }
    let value = task.take().unwrap_or_else(|| abort("a task's value was taken twice"));
    pool.profile.joined();
    value
}

/// The loop of pool thread `index`: bind itself to its core (once), then take closures of the batches it may serve,
/// one at a time; with none, spin (while it may serve the current call), then park until a wake. A thread woken while
/// a call runs first wakes up to [`WAKE_FANOUT`] more of the call's parked threads (the rally). The placement was read
/// by `prepare` or the first `begin_call`; only a closure submitted without either (tests) leaves it to the first
/// thread, which reads it from the CPUs it inherited from the submitting thread.
fn serve(pool: &'static Pool, index: usize) {
    ON_POOL_THREAD.with(|on| on.set(true));
    let _ = pool.threads[index].set(std::thread::current());
    if let Some(placement) = pool.placement.get_or_init(Placement::of_system) {
        placement::bind_current_thread(placement.cpus_of(index));
    }
    loop {
        let seen = pool.published.0.load(Ordering::SeqCst);
        if let Some(batch) = pool.batch_for(Some(index)) {
            while let Some(task) = batch.claim() {
                run_task(pool, &**task, Some(index));
            }
            continue;
        }
        let changed = || pool.published.0.load(Ordering::SeqCst) != seen;
        if index < pool.pool_threads() && pool.spin_until(changed) {
            continue;
        }
        let bit = 1u64 << index;
        pool.sleeping.0.fetch_or(bit, Ordering::SeqCst);
        if changed() {
            pool.sleeping.0.fetch_and(!bit, Ordering::SeqCst);
            continue;
        }
        while pool.sleeping.0.load(Ordering::SeqCst) & bit != 0 {
            std::thread::park();
        }
        if pool.in_call.load(Ordering::Relaxed) {
            pool.wake_some();
        }
    }
}

/// Turn the profile on or off for the calls that follow (performance only; the host's profile runs).
pub fn set_profiling(pool: &'static Pool, on: bool) {
    pool.profile.set(on);
}

/// The profile of the last call (empty when profiling was off), leaving an empty one.
pub fn take_profile(pool: &'static Pool) -> CallProfile {
    pool.profile.take()
}

#[cfg(test)]
mod tests {
    //! The pool's behaviour that the contracts and assumptions state, on private pools (`Box::leak`), so tests do not
    //! share one: each closure once, its own value, on pool threads or the joining thread; at most `workers` at a time;
    //! closures start in task order; threads started only for batches that need them, reused across calls and parked
    //! when idle; nothing of a call left after its joins; the profile of a call; an unwind, a failed allocation and a
    //! join in a task end the process (in a child of the test binary).
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::time::Duration;

    fn private_pool() -> &'static Pool {
        Box::leak(Box::new(Pool::new()))
    }

    fn started(pool: &'static Pool) -> usize {
        *lock(&pool.started)
    }

    /// `fork_join` as `parallel.rs` does it: spawn from the back, join in task order.
    fn fork_join<Ret: Send + 'static>(pool: &'static Pool, tasks: Vec<Box<dyn FnOnce() -> Ret + Send>>) -> Vec<Ret> {
        let mut tasks = tasks;
        let mut tickets = vec![];
        while let Some(task) = tasks.pop() {
            tickets.push(spawn(pool, task));
        }
        let mut outs = vec![];
        while let Some(ticket) = tickets.pop() {
            outs.push(join(pool, ticket));
        }
        outs
    }

    /// The name of the thread that runs this: a pool thread's, or "joiner".
    fn runner() -> String {
        if ON_POOL_THREAD.with(Cell::get) { std::thread::current().name().unwrap_or("").to_string() } else { "joiner".to_string() }
    }

    /// One call: `tasks` closures given to `fork_join`; each runs 1 ms and returns its index and the thread it ran on.
    fn call(pool: &'static Pool, workers: usize, tasks: usize) -> Vec<(usize, String)> {
        begin_call(pool, workers);
        let work: Vec<Box<dyn FnOnce() -> (usize, String) + Send>> = (0..tasks)
            .map(|i| -> Box<dyn FnOnce() -> (usize, String) + Send> {
                Box::new(move || {
                    std::thread::sleep(Duration::from_millis(1));
                    (i, runner())
                })
            })
            .collect();
        let outs = fork_join(pool, work);
        end_call(pool);
        outs
    }

    #[test]
    fn threads_start_only_for_batches_that_need_them() {
        let pool = private_pool();
        begin_call(pool, 8);
        assert_eq!(started(pool), 0, "a call starts no thread by itself");
        for i in 0..5u8 {
            assert_eq!(join(pool, spawn(pool, move || i)), i);
        }
        assert_eq!(started(pool), 0, "one closure at a time runs on the joining thread");
        call(pool, 8, 3);
        assert_eq!(started(pool), 2, "a batch of 3 starts 2 threads: the joining thread runs the third");
        call(pool, 8, 16);
        assert_eq!(started(pool), 7, "a larger batch starts threads up to workers - 1");
        call(pool, 8, 16);
        assert_eq!(started(pool), 7, "and no more");
        call(pool, 1, 16);
        assert_eq!(started(pool), 7, "a 1-worker call needs no pool thread");
    }

    /// The CPUs the calling thread may use (`Cpus_allowed_list`).
    fn allowed_cpus() -> String {
        let status = std::fs::read_to_string("/proc/thread-self/status").unwrap();
        status.lines().find_map(|line| line.strip_prefix("Cpus_allowed_list:")).unwrap().trim().to_string()
    }

    /// 16 closures of 2 ms at 5 workers: each returns the thread that ran it and that thread's allowed CPUs.
    fn where_closures_ran(pool: &'static Pool) -> Vec<(String, String)> {
        begin_call(pool, 5);
        let work: Vec<Box<dyn FnOnce() -> (String, String) + Send>> = (0..16)
            .map(|_| -> Box<dyn FnOnce() -> (String, String) + Send> {
                Box::new(|| {
                    std::thread::sleep(Duration::from_millis(2));
                    (runner(), allowed_cpus())
                })
            })
            .collect();
        fork_join(pool, work)
    }

    #[test]
    fn each_pool_thread_runs_on_the_cpus_of_its_core_within_the_cpus_of_the_thread_that_started_it() {
        // Started from a thread restricted to the CPUs of the host placement's first three cores.
        std::thread::spawn(|| {
            let host = Placement::of_system().unwrap();
            let cores: Vec<Vec<usize>> = (0..3).map(|k| host.cpus_of(k).to_vec()).collect();
            assert!(placement::bind_current_thread(&cores.concat()));
            let pool = private_pool();
            let ran = where_closures_ran(pool);
            assert_eq!(started(pool), 4);
            let list = |cpus: &[usize]| cpus.iter().map(|id| id.to_string()).collect::<Vec<_>>();
            for (name, cpus) in ran.into_iter().filter(|(name, _)| name != "joiner") {
                let index: usize = name.strip_prefix("gendb-rt-").unwrap().parse().unwrap();
                let core = &cores[index % 3];
                let found: Vec<String> = placement::cpu_list(&cpus).unwrap().iter().map(|id| id.to_string()).collect();
                assert_eq!(found, list(core), "{name} runs on the CPUs of core {} of its placement", index % 3);
            }
        })
        .join()
        .unwrap();
    }

    #[test]
    fn the_placement_read_before_the_calling_thread_is_narrowed_holds_for_threads_it_starts_later() {
        // The worker child's order: `prepare` from a thread with every CPU, then that thread narrowed (here to one
        // core of the host placement), then calls that start threads.
        std::thread::spawn(|| {
            let host = Placement::of_system().unwrap();
            let pool = private_pool();
            prepare(pool);
            assert_eq!(started(pool), 0, "preparing starts no thread");
            assert!(placement::bind_current_thread(host.cpus_of(1)));
            let ran = where_closures_ran(pool);
            assert_eq!(started(pool), 4);
            for (name, cpus) in ran.into_iter().filter(|(name, _)| name != "joiner") {
                let index: usize = name.strip_prefix("gendb-rt-").unwrap().parse().unwrap();
                let expected = placement::cpu_list(&cpus).unwrap();
                assert_eq!(host.cpus_of(index), &expected[..], "{name} runs on core {index} of the first call's placement");
            }
        })
        .join()
        .unwrap();
    }

    #[test]
    fn every_closure_runs_once_and_join_returns_its_value() {
        let pool = private_pool();
        let runs = Arc::new(AtomicUsize::new(0));
        begin_call(pool, 4);
        let work: Vec<Box<dyn FnOnce() -> (u64, String) + Send>> = (0..100u64)
            .map(|i| -> Box<dyn FnOnce() -> (u64, String) + Send> {
                let runs = Arc::clone(&runs);
                Box::new(move || {
                    runs.fetch_add(1, Ordering::SeqCst);
                    (i * i, runner())
                })
            })
            .collect();
        let values = fork_join(pool, work);
        assert_eq!(runs.load(Ordering::SeqCst), 100, "each closure exactly once");
        for (i, (square, name)) in values.iter().enumerate() {
            assert_eq!(*square, (i * i) as u64, "join returns its own closure's value, in the order joined");
            assert!(name == "joiner" || name.starts_with("gendb-rt-"), "{name} runs on a pool thread or the joining thread");
        }
    }

    #[test]
    fn at_one_worker_the_joining_thread_runs_the_closures_in_task_order() {
        let pool = private_pool();
        begin_call(pool, 1);
        let clock = Arc::new(AtomicUsize::new(0));
        let work: Vec<Box<dyn FnOnce() -> (usize, String) + Send>> = (0..64)
            .map(|_| -> Box<dyn FnOnce() -> (usize, String) + Send> {
                let clock = Arc::clone(&clock);
                Box::new(move || (clock.fetch_add(1, Ordering::SeqCst), runner()))
            })
            .collect();
        let starts = fork_join(pool, work);
        assert_eq!(starts, (0..64).map(|i| (i, "joiner".to_string())).collect::<Vec<_>>(), "spawned from the back, started from the front");
        assert_eq!(started(pool), 0);
    }

    #[test]
    fn at_most_workers_closures_run_at_a_time() {
        let pool = private_pool();
        for workers in [1, 3, 8] {
            begin_call(pool, workers);
            let (running, most) = (Arc::new(AtomicUsize::new(0)), Arc::new(AtomicUsize::new(0)));
            let work: Vec<Box<dyn FnOnce() + Send>> = (0..40)
                .map(|_| -> Box<dyn FnOnce() + Send> {
                    let (running, most) = (Arc::clone(&running), Arc::clone(&most));
                    Box::new(move || {
                        let now = running.fetch_add(1, Ordering::SeqCst) + 1;
                        most.fetch_max(now, Ordering::SeqCst);
                        std::thread::sleep(Duration::from_millis(2));
                        running.fetch_sub(1, Ordering::SeqCst);
                    })
                })
                .collect();
            fork_join(pool, work);
            let most = most.load(Ordering::SeqCst);
            assert!(most <= workers && most >= 1, "{most} closures at once at {workers} workers");
        }
    }

    #[test]
    fn threads_are_reused_across_calls_and_park_when_idle() {
        let pool = private_pool();
        let first = call(pool, 3, 10);
        assert_eq!(started(pool), 2);
        let second = call(pool, 3, 10);
        assert_eq!(started(pool), 2, "the second call starts no thread");
        for (_, name) in first.iter().chain(&second) {
            assert!(["gendb-rt-0", "gendb-rt-1", "joiner"].contains(&name.as_str()), "{name}: the threads of the first call serve the second");
        }
        call(pool, 5, 20);
        assert_eq!(started(pool), 4, "a larger worker count starts the missing threads");
        let one = call(pool, 1, 20);
        assert!(one.iter().all(|(_, name)| name == "joiner"), "at 1 worker the joining thread runs every closure: {one:?}");
        assert_eq!(one.iter().map(|(i, _)| *i).collect::<Vec<_>>(), (0..20).collect::<Vec<_>>());
        assert_eq!(started(pool), 4, "parked threads stay");
        // Idle: every started thread parks after at most SPIN (here within 50 ms).
        let all = (1u64 << started(pool)) - 1;
        let deadline = Instant::now() + Duration::from_millis(50);
        while pool.sleeping.0.load(Ordering::SeqCst) != all {
            assert!(Instant::now() < deadline, "threads still awake after an idle 50 ms: {:b}", pool.sleeping.0.load(Ordering::SeqCst));
            std::thread::sleep(Duration::from_millis(1));
        }
    }

    #[test]
    fn a_spawn_starts_its_closure_at_the_next_join() {
        let pool = private_pool();
        begin_call(pool, 4);
        let ran = Arc::new(AtomicUsize::new(0));
        let first = { let ran = Arc::clone(&ran); spawn(pool, move || ran.fetch_add(1, Ordering::SeqCst)) };
        let second = { let ran = Arc::clone(&ran); spawn(pool, move || ran.fetch_add(1, Ordering::SeqCst)) };
        std::thread::sleep(Duration::from_millis(5));
        assert_eq!(ran.load(Ordering::SeqCst), 0, "spawn only records");
        join(pool, second);
        join(pool, first);
        assert_eq!(ran.load(Ordering::SeqCst), 2, "the first join published both");
    }

    #[test]
    fn a_join_runs_every_claimable_closure_before_it_waits() {
        // Not `fork_join`'s order: closures of an earlier batch are still unclaimed when a later batch is published,
        // at one worker (no pool thread takes them): each join still returns.
        let pool = private_pool();
        begin_call(pool, 1);
        let (a, b, c) = (spawn(pool, || 'a'), spawn(pool, || 'b'), spawn(pool, || 'c'));
        assert_eq!(join(pool, c), 'c');
        let d = spawn(pool, || 'd');
        assert_eq!([join(pool, a), join(pool, b), join(pool, d)], ['a', 'b', 'd']);
        end_call(pool);
    }

    /// A value that counts its drops.
    struct Counted(Arc<AtomicUsize>);

    impl Drop for Counted {
        fn drop(&mut self) {
            self.0.fetch_add(1, Ordering::SeqCst);
        }
    }

    #[test]
    fn no_closure_capture_or_result_of_a_call_survives_its_joins() {
        let pool = private_pool();
        let dropped = Arc::new(AtomicUsize::new(0));
        begin_call(pool, 3);
        let work: Vec<Box<dyn FnOnce() -> (usize, Counted) + Send>> = (0..30)
            .map(|i| -> Box<dyn FnOnce() -> (usize, Counted) + Send> {
                let captured = Counted(Arc::clone(&dropped));
                let output = Counted(Arc::clone(&dropped));
                Box::new(move || {
                    let _keep = &captured;
                    (i, output)
                })
            })
            .collect();
        let outputs = fork_join(pool, work);
        assert_eq!(dropped.load(Ordering::SeqCst), 30, "every captured value is dropped before its join returns");
        drop(outputs);
        assert_eq!(dropped.load(Ordering::SeqCst), 60, "the outputs are the caller's only");
        assert!(lock(&pool.pending).is_empty(), "no closure is left to publish");
        assert!(pool.batch_for_joiner().is_none(), "no closure is left to claim");
    }

    #[test]
    fn a_profiled_call_records_one_phase_per_fork_join() {
        let pool = private_pool();
        set_profiling(pool, true);
        begin_call(pool, 4);
        let sleepy = |n: usize, ms: u64| -> Vec<Box<dyn FnOnce() + Send>> {
            (0..n).map(|_| -> Box<dyn FnOnce() + Send> { Box::new(move || std::thread::sleep(Duration::from_millis(ms))) }).collect()
        };
        fork_join(pool, sleepy(8, 2));
        std::thread::sleep(Duration::from_millis(3));
        fork_join(pool, sleepy(3, 1));
        end_call(pool);
        let profile = take_profile(pool);
        assert_eq!(profile.phases.len(), 2, "{profile:?}");
        let (a, b) = (profile.phases[0], profile.phases[1]);
        assert_eq!((a.tasks, b.tasks), (8, 3));
        assert!(a.task_ns >= 16_000_000 && a.task_max_ns >= 2_000_000 && a.task_max_ns <= a.wall_ns, "{a:?}");
        assert!(a.wall_ns >= 4_000_000, "8 closures of 2 ms on 4 workers take at least 4 ms: {a:?}");
        assert!(b.start_ns >= a.start_ns + a.wall_ns + 3_000_000, "the serial 3 ms lie between the phases: {profile:?}");
        assert!(profile.call_ns >= b.start_ns + b.wall_ns && a.pool_threads <= 3 && a.pool_threads + a.joiner_tasks >= 1, "{profile:?}");
        set_profiling(pool, false);
        begin_call(pool, 4);
        fork_join(pool, sleepy(4, 1));
        end_call(pool);
        assert_eq!(take_profile(pool), CallProfile::default(), "off: nothing recorded");
    }

    /// Runs `child` in a child process of this test binary and returns its signal: the child test does the failing
    /// thing only when `GENDB_RT_CHILD` names it.
    fn signal_of_child(child: &str) -> Option<i32> {
        use std::os::unix::process::ExitStatusExt;
        let status = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", &format!("{}::{child}", module_path!().split_once("::").map_or("", |(_, path)| path)), "--nocapture", "--test-threads", "1"])
            .env("GENDB_RT_CHILD", child)
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::null())
            .status()
            .unwrap();
        status.signal()
    }

    fn in_child(name: &str) -> bool {
        std::env::var("GENDB_RT_CHILD").is_ok_and(|n| n == name)
    }

    #[test]
    fn child_task_panics() {
        if in_child("child_task_panics") {
            let pool = private_pool();
            begin_call(pool, 2);
            join(pool, spawn(pool, || -> u8 { panic!("a task panics") }));
        }
    }

    #[test]
    fn child_task_allocation_fails() {
        if in_child("child_task_allocation_fails") {
            let pool = private_pool();
            begin_call(pool, 2);
            // 64 TiB: more than this host's memory and swap, refused by the kernel; Rust's handler aborts.
            join(pool, spawn(pool, || std::hint::black_box(vec![1u8; 1 << 46]).len()));
        }
    }

    #[test]
    fn child_task_joins_a_task() {
        if in_child("child_task_joins_a_task") {
            let pool = private_pool();
            begin_call(pool, 2);
            join(pool, spawn(pool, move || join(pool, spawn(pool, || 1u8))));
        }
    }

    #[test]
    fn a_panic_a_failed_allocation_or_a_join_in_a_task_aborts_the_process() {
        if std::env::var("GENDB_RT_CHILD").is_ok() {
            return;
        }
        for child in ["child_task_panics", "child_task_allocation_fails", "child_task_joins_a_task"] {
            assert_eq!(signal_of_child(child), Some(libc_sigabrt()), "{child} ends the process by abort");
        }
    }

    /// SIGABRT on Linux.
    fn libc_sigabrt() -> i32 {
        6
    }
}
