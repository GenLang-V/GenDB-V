//! Host-wide leases that keep timed measurements free of concurrent work.
//!
//! Untimed work shares the host with a timing under shared leases:
//! - **author shell commands** (every Bash call of an author, through the provider's guardian) hold the **shell lock**
//!   `<activity_lock>.shell` shared ([`HostLocks::shell`]);
//! - **long work** holds the **long-work lock** `<activity_lock>.long` shared ([`HostLocks::long_work`]): Verus runs,
//!   case generators and their statistics and data profiles, data loads and captures, the DuckDB helper's jobs, an
//!   evaluation's untimed test bindings, maintenance. A thread takes it once for a job's long part ([`one_gate`]): the
//!   job's later phases (a second generator run, the statistics) do not queue again, and a nested request on that
//!   thread is a no-op (it would otherwise wait behind a window that asked meanwhile, which waits for this lease).
//! - **small work** takes no lease and runs confined to one CPU of the host ([`small_work_cpu`], [`as_small_work`]): a
//!   trial-size case build of at most [`SMALL_WORK_BYTES`] requested bytes (`workload_folder::case::sandbox`,
//!   `workload_folder::data::duckdb`; such a generator run and its statistics take seconds), and the source check of a
//!   crate before its Verus run (`query::compile::check_source`: Verus's front end with `--no-verify`, well under a
//!   minute; as long work, a verify that fails on a compile error would first wait for the long-work lease, which can
//!   mean a whole window). On one CPU shared by every session's small work it adds at most one runnable task, while
//!   race pairs start beside a few runnable tasks in any case (`/proc/loadavg` field 4).
//!
//! A timing takes the machine in two steps (lock protocol 7):
//! 1. its **window** ([`HostLocks::timing_window`]): the activity lock exclusively, then the build and race locks, so
//!    one timing runs on the host at a time (the host's one **timing slot**); then, once it is the window's turn, the
//!    long-work lock exclusively until the window ends. Taking the long-work lock waits for the long work that runs at
//!    that moment (or asked before it), and from then on long work waits for the window's end: the window's cells never
//!    wait for long work, and long work never runs between two cells of a window. A window never waits for a shell
//!    command.
//! 2. each **timed cell** inside the window ([`TimingWindow::cell`]): the shell lock exclusively, so no author shell
//!    command runs beside the measured calls. It waits for those that run or asked before it. A cell of a worker child
//!    is held from the child's start to the end of its calls only (the caller passes the cell as the child's
//!    `gendb_runtime::worker::CallsLease`): the child's answers as text, its result file and the comparison run after
//!    the cell, beside shell commands, never beside another timing's cell (the window excludes every other timing).
//!
//! **Why the window keeps long work out for its whole time**: if each cell took the long-work lock in turn, long work
//! that asked during a window (other sessions' case loads of minutes, Verus builds, generators) would run between its
//! cells while the window held the slot: a window could then hold the slot far longer than its calls took, mostly
//! waiting behind other work, and every queued window would wait for that idle time. Kept out for the window's time,
//! long work that asks meanwhile runs after the window, together with the other long work that asked meanwhile, and the
//! next window waits only for that batch (a replay of recorded jobs gave a much smaller sum of all waits this way, and
//! smaller still with the source check as small work). Shell commands stay per cell: kept out for a window's time they
//! would wait many times longer in the same replay.
//!
//! The shell lock is taken per cell, not per window, so that an author's Bash command waits at most for the cell that
//! runs and the cells that asked before it.
//!
//! [`HostLocks::timing`] takes both steps for one timed piece of work. A timing of many cells (a race, a version timed
//! alone, a trial's or an evaluation's matrix, the baselines of a case) holds one window and takes a cell per cell (per
//! child of a race pair): authors' shell commands run between its cells. No holder keeps a cell's lock across two
//! cells.
//!
//! What can run beside a timed cell, then: small work (one CPU of the host at most, together: a trial-size case's
//! build, a source check), GenDB's own bookkeeping threads (request checks, freezing, records, MCP servers), the
//! authors' model clients, other users' processes, and work that takes no lease (storage asset builds, an Umbra timing
//! server's start). A shell command could already run anything between two cells.
//!
//! **First come, first served**. Each of the locks taken in turn (activity, long-work, shell) has a queue: the directory
//! `<lock>.queue`, one ticket file per waiting request, named by the request's time on the host's monotonic clock
//! (`CLOCK_MONOTONIC`, one clock for every process), its process (pid and start time) and its mode. A request takes its
//! lock only when no earlier live ticket conflicts with it (an exclusive request: any earlier ticket; a shared request:
//! an earlier exclusive one), then waits for the lock's present holders (`flock`) and leaves the queue once it holds the
//! lock. So long work that asks after a waiting window starts after that window, a window that asks after waiting long
//! work starts after it, a cell that asks after a waiting shell command starts after it, and neither side can starve the
//! other: a holder that releases a cell and asks for the next one at once is behind every request that asked meanwhile.
//! (`flock` alone prefers no one: a cell taken again within microseconds would pass shell commands that poll for the
//! lock.) Only a request with no earlier conflicting ticket waits in `flock`, and its ticket stays until
//! it holds the lock, so `flock` never reorders a queue. A ticket of a process that is gone (its pid ended, or now names
//! another process) is removed by the next request that reads it.
//!
//! **Who holds and who waits**: a ticket file holds its request's [`Holder`] (the session, the kind of work and the
//! job), and a request that holds its lock writes `<lock>.holders/<ticket name>` (the same, with the time it took the
//! lock) until it releases it. A waiting job's status (`job_status`) names the
//! lock it waits for, who holds it and since when, and the requests before it; a record of a process that is gone is
//! removed by the next reader, as a stale ticket.
//!
//! **The timing slot is first come, first served by window**: every timing window (a trial's, a profile's, `case_add`'s,
//! a case check's baselines, each window of a submission's evaluation and of a close) takes its turn when it asks, and no
//! window that runs is interrupted. Basis: recorded windows replayed in one slot gave the smallest sum of all waits
//! this way, against stage windows first (also with aging) and first come, first served by job: the stage windows are
//! longer than the local ones, so moving them ahead costs the windows they pass more than it saves. The slot's cure is
//! less slot use, not order.
//!
//! **Waits under the long-work lock** (no cycle; the cycle to avoid: a trial's gate keeps the lock after its source
//! check and waits for the build turn of the same crate, which a verify holds while its own ticket queues behind a
//! timed cell that waits for the trial's lock). A thread that holds the long-work lock waits only for its own child
//! processes (Verus, a generator, a DuckDB helper given no lock files): never for a timing window or a cell (refused,
//! `refuse_timing_under_long_work`), never for a second ticket (a nested lease is a no-op), never for another job of
//! its session (a build turn first releases a lock that only the gate keeps,
//! [`release_before_waiting_for_another_job`]; a live lease there is refused). So every holder of the lock ends, every
//! waiting cell gets it, and every timing ends: no wait can close a cycle through the long-work lock.
//!
//! **Lock order** (no deadlock): activity, build, race, long-work, shell. Long work holds only the long-work lock, a shell
//! command only the shell lock; a thread that holds the long-work lease takes no window and no cell (refused: its window
//! would wait for itself), a thread that holds a window takes no long-work lease (refused: it would wait for its own
//! window), and a process started under a long-work lease takes no lease of its own (the DuckDB helper is given no lock
//! files then). A window holder waits only for long work that runs when its turn comes (whose holders wait only for
//! their own child processes), for shell commands (which never ask for a window) and for its own children. A shell
//! command must not wait for a timing that waits for it (a timing started from inside an author's Bash call).
//!
//! Every process that shares a host's lock files must run the same protocol (a process of another protocol takes the
//! locks in another way: if its cells took the long-work lock per cell, such a cell would ask for the long-work lock
//! that a protocol-7 window holds, and its windows' long work would run between protocol-7 cells), so a helper refuses
//! another protocol at its usage, and no binary of an older protocol may run beside a protocol-7 one.
//!
//! Every wait counts on the thread that takes the lease, by lock (`time_ledger`): the timing window, the long work that
//! runs when the window's turn comes, a cell, long work, a shell lease; a window is held (the slot, `slot_held`) from
//! the moment it holds the long-work lock to its end, its held time less the waits inside it is that thread's timed
//! work, and its cells' held time (the timed calls) is counted apart. A helper process that takes its own
//! leases (the DuckDB and Umbra baselines of a case) reports its waits and holds, which the caller adds. A job's live
//! status (`job_status`) shows each wait with its place in the queue.
//!
//! Ported from the earlier GenDB version's `general_experiment::BarrierPaths` (the request field is `barriers`, with
//! the same keys).

use super::job_status::{self, Waiting};
use super::time_ledger::{self, HostWait, WindowHold};
use crate::controller::records::now_unix_ms;
use crate::file_lock::FileLock;
use serde::{Deserialize, Serialize};
use std::fs::{File, OpenOptions};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

/// The host lock protocol that this module, the provider's shell guardian and the baselines helpers
/// (`baselines/duckdb_baselines.py`) implement: the leases, the two-step timing and the queues above. A helper given
/// another protocol refuses at its usage, so an outdated helper never times out of turn.
pub const LOCK_PROTOCOL: u32 = 7;

/// How often a waiting request reads its lock's queue again.
const QUEUE_POLL: Duration = Duration::from_millis(10);

/// How often a waiting request reads again who holds its lock and who asked before it (its status, `job_status`).
const WHO_POLL: Duration = Duration::from_secs(1);

/// The environment variable through which a helper process learns whom its leases are for ([`Holder`] as JSON): the
/// baselines helpers and the data tools write it into their tickets and holder records.
pub const HOLDER_ENV: &str = "GENDB_LOCK_HOLDER";

/// Who asks for or holds a host lock (module documentation, **Who holds and who waits**): the session (its folder's
/// name, `query-0002`; empty when the work belongs to no session), the kind of work (a local job's action, `evaluation`,
/// `close`, `shell command`, ...) and the job (its folder's name, when it is a local job).
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Holder {
    #[serde(default)]
    pub session: String,
    pub what: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub job: Option<String>,
}

/// A holder record or ticket as read back: who, and since when it holds (a holder) or asked (a ticket).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Named {
    #[serde(flatten)]
    pub holder: Holder,
    pub since_unix_ms: u64,
}

thread_local! {
    /// The holder named by [`acting_as`] on this thread.
    static ACTING_AS: std::cell::RefCell<Option<Holder>> = const { std::cell::RefCell::new(None) };
    /// The timing windows this thread holds (a long-work lease asked under one would wait for itself).
    static WINDOWS_HELD: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Run `work` with this thread's lock requests named as `holder` (work that no local job owns: a submission's
/// evaluation, a close; module documentation, **Who holds and who waits**).
pub fn acting_as<T>(holder: Holder, work: impl FnOnce() -> T) -> T {
    let earlier = ACTING_AS.with(|a| a.borrow_mut().replace(holder));
    struct Restore(Option<Holder>);
    impl Drop for Restore {
        fn drop(&mut self) {
            let earlier = self.0.take();
            ACTING_AS.with(|a| *a.borrow_mut() = earlier);
        }
    }
    let _restore = Restore(earlier);
    work()
}

/// Who this thread's lock requests are for: the holder named by [`acting_as`], else the local job attached to the thread
/// (`job_status`), else this process's GenDB work without a session.
pub fn this_holder() -> Holder {
    ACTING_AS
        .with(|a| a.borrow().clone())
        .or_else(job_status::holder)
        .unwrap_or_else(|| Holder { session: String::new(), what: format!("GenDB work (pid {})", std::process::id()), job: None })
}

/// The live records in `dir` (a queue or a holders directory: one file per request, named as a ticket), oldest first,
/// before the record named `before` when given; a record of a process that is gone is removed (as a stale ticket).
fn named_in(dir: &Path, before: Option<&str>) -> Vec<Named> {
    let Ok(entries) = std::fs::read_dir(dir) else { return vec![] };
    let mut found: Vec<(String, Named)> = vec![];
    for entry in entries.flatten() {
        let name = entry.file_name().to_string_lossy().to_string();
        if before.is_some_and(|b| name.as_str() >= b) {
            continue;
        }
        let Some((pid, start, _)) = parse_ticket(&name) else { continue };
        if process_start(pid) != Some(start) {
            let _ = std::fs::remove_file(entry.path());
            continue;
        }
        let named = std::fs::read(entry.path()).ok().and_then(|bytes| serde_json::from_slice::<Named>(&bytes).ok());
        let named = named.unwrap_or(Named { holder: Holder { session: String::new(), what: format!("a process of pid {pid}"), job: None }, since_unix_ms: 0 });
        found.push((name, named));
    }
    found.sort_by(|a, b| a.0.cmp(&b.0));
    found.into_iter().map(|(_, named)| named).collect()
}

/// The holders directory of `lock` (`<lock>.holders`; module documentation).
pub fn holders_dir(lock: &Path) -> PathBuf {
    PathBuf::from(format!("{}.holders", lock.display()))
}

/// Who holds `lock` now, oldest first (module documentation, **Who holds and who waits**).
pub fn holders(lock: &Path) -> Vec<Named> {
    named_in(&holders_dir(lock), None)
}

/// The three lock files of a host (absolute paths; created on first use). The long-work and shell locks and the queues
/// are named after them ([`HostLocks::long_work_lock`], [`HostLocks::shell_lock`], [`queue`]).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HostLocks {
    pub activity_lock: PathBuf,
    pub build_lock: PathBuf,
    pub race_lock: PathBuf,
}

/// Held locks; dropping the lease releases them (and ends the window of [`HostLocks::timing`], or this thread's hold of
/// the long-work lock when it was the last one, [`ThreadHold`], or a timed cell, [`CellHold`]).
pub struct HostLease {
    _locks: Vec<HeldLock>,
    _window: Option<WindowHold>,
    _count: Option<WindowCount>,
    _shared: Option<SharedHold>,
    _cell: Option<CellHold>,
}

/// A lock held through its queue ([`in_turn`]) with its holder record (`<lock>.holders/<ticket name>`: who holds it and
/// since when, module documentation); dropping it removes the record, then releases the lock.
struct HeldLock {
    record: Option<PathBuf>,
    _lock: FileLock,
}

impl Drop for HeldLock {
    fn drop(&mut self) {
        if let Some(record) = &self.record {
            let _ = std::fs::remove_file(record);
        }
    }
}

/// This thread holds a timing window while it lives ([`WINDOWS_HELD`]).
struct WindowCount;

impl WindowCount {
    fn new() -> Self {
        WINDOWS_HELD.with(|w| w.set(w.get() + 1));
        WindowCount
    }
}

impl Drop for WindowCount {
    fn drop(&mut self) {
        WINDOWS_HELD.with(|w| w.set(w.get().saturating_sub(1)));
    }
}

/// A timed cell held on this thread: when dropped, its held time counts as this thread's timed calls
/// (`time_ledger::add_cell_held`; a cell of a worker child is held from the child's start to the end of its calls).
struct CellHold {
    taken: Instant,
    _not_send: std::marker::PhantomData<*const ()>,
}

impl CellHold {
    fn now() -> Self {
        job_status::child_started();
        CellHold { taken: Instant::now(), _not_send: std::marker::PhantomData }
    }
}

impl Drop for CellHold {
    fn drop(&mut self) {
        time_ledger::add_cell_held(self.taken.elapsed());
    }
}

/// The largest requested size of a trial-size case build that is small work (module documentation): 64 MiB.
pub const SMALL_WORK_BYTES: u64 = 64 << 20;

/// The one CPU on which every session's small work runs (module documentation): the highest CPU this process may run
/// on, the same for every session of the host. `None` when the affinity cannot be read (small work then takes the
/// long-work lease).
pub fn small_work_cpu() -> Option<usize> {
    // SAFETY: sched_getaffinity writes into the zeroed set it is given.
    let mut set: libc::cpu_set_t = unsafe { std::mem::zeroed() };
    if unsafe { libc::sched_getaffinity(0, std::mem::size_of::<libc::cpu_set_t>(), &mut set) } != 0 {
        return None;
    }
    (0..libc::CPU_SETSIZE as usize).rev().find(|&cpu| unsafe { libc::CPU_ISSET(cpu, &set) })
}

/// Run `work` as small work (module documentation): this thread, and every process it starts meanwhile (a child inherits
/// its starting thread's CPU set), confined to the small-work CPU ([`small_work_cpu`]); this thread's CPU set is restored
/// after. `None` when the CPU set cannot be read or set: the caller then runs `work` as long work.
pub fn as_small_work<T>(work: impl FnOnce() -> T) -> Option<T> {
    let cpu = small_work_cpu()?;
    // SAFETY: sched_getaffinity and sched_setaffinity read and write the sets given on this stack; pid 0 is this thread.
    let mut before: libc::cpu_set_t = unsafe { std::mem::zeroed() };
    if unsafe { libc::sched_getaffinity(0, std::mem::size_of::<libc::cpu_set_t>(), &mut before) } != 0 {
        return None;
    }
    let mut one: libc::cpu_set_t = unsafe { std::mem::zeroed() };
    unsafe { libc::CPU_SET(cpu, &mut one) };
    if unsafe { libc::sched_setaffinity(0, std::mem::size_of::<libc::cpu_set_t>(), &one) } != 0 {
        return None;
    }
    struct Restore(libc::cpu_set_t);
    impl Drop for Restore {
        fn drop(&mut self) {
            // SAFETY: as above; restoring the set this thread had cannot be refused (it was allowed before).
            unsafe { libc::sched_setaffinity(0, std::mem::size_of::<libc::cpu_set_t>(), &self.0) };
        }
    }
    let _restore = Restore(before);
    Some(work())
}

/// This thread's hold of the long-work lock shared (module documentation): the lock while a lease of this thread or an
/// open [`one_gate`] keeps it, the leases alive, and the gates open.
#[derive(Default)]
struct ThreadHold {
    lock: Option<HeldLock>,
    leases: usize,
    gates: usize,
}

impl ThreadHold {
    /// Release the lock once no lease and no gate keeps it.
    fn settle(&mut self) {
        if self.leases == 0 && self.gates == 0 {
            self.lock = None;
        }
    }
}

thread_local! {
    static SHARED: std::cell::RefCell<ThreadHold> = std::cell::RefCell::new(ThreadHold::default());
}

/// One lease of this thread's shared hold ([`HostLease`]); dropping it may release the lock ([`ThreadHold::settle`]).
struct SharedHold {
    _not_send: std::marker::PhantomData<*const ()>,
}

impl Drop for SharedHold {
    fn drop(&mut self) {
        SHARED.with(|hold| {
            let mut hold = hold.borrow_mut();
            hold.leases = hold.leases.saturating_sub(1);
            hold.settle();
        });
    }
}

/// Whether this thread holds the long-work lock (a long-work lease, or an open [`one_gate`] that took it): a helper
/// process it starts then takes no lease of its own (`workload_folder::data::duckdb`).
pub fn holds_long_work() -> bool {
    SHARED.with(|hold| hold.borrow().lock.is_some())
}

/// Run `work` (a job's long part) as one pass of the long-work gate (module documentation): the first long-work lease
/// that `work` takes on this thread is kept until `work` returns, so its later leases take no ticket and wait for
/// nothing. `work` must not take a timing window or a cell (they refuse while the lease is held).
pub fn one_gate<T>(work: impl FnOnce() -> T) -> T {
    struct Gate;
    impl Drop for Gate {
        fn drop(&mut self) {
            SHARED.with(|hold| {
                let mut hold = hold.borrow_mut();
                hold.gates = hold.gates.saturating_sub(1);
                hold.settle();
            });
        }
    }
    SHARED.with(|hold| hold.borrow_mut().gates += 1);
    let _gate = Gate;
    work()
}

/// Before this thread waits for another job of its session (a build turn, `tools::builds::BuildCaches::turn`): a
/// long-work lock that only an open [`one_gate`] keeps (no lease alive) is released, so that the thread waits holding
/// nothing a timed cell needs (module documentation, Waits under the long-work lock); the gate's next long-work lease
/// takes a new ticket. A live lease cannot be released: waiting under it is refused (`Err`), never a deadlock.
pub fn release_before_waiting_for_another_job() -> Result<(), String> {
    SHARED.with(|hold| {
        let mut hold = hold.borrow_mut();
        if hold.lock.is_none() {
            return Ok(());
        }
        if hold.leases > 0 {
            return Err("a job asked to wait for another job of its session while it holds the long-work lease (a cycle through a timed cell could form): wait before taking the lease".into());
        }
        hold.lock = None;
        Ok(())
    })
}

/// The refusal of a timing asked by a thread that holds the long-work lease (it would wait for itself).
fn refuse_timing_under_long_work() -> Result<(), String> {
    if holds_long_work() {
        return Err("a timing asked while its thread holds the long-work lease (it would wait for itself): end the long work first".into());
    }
    Ok(())
}

/// The refusal of long work asked by a thread that holds a timing window (the window keeps long work out until it ends,
/// so the long work would wait for itself; module documentation, **Lock order**).
fn refuse_long_work_under_window() -> Result<(), String> {
    if WINDOWS_HELD.with(|w| w.get()) > 0 {
        return Err("long work asked while its thread holds a timing window (the window keeps long work out until it ends, so it would wait for itself): end the window first".into());
    }
    Ok(())
}

/// A timing's window ([`HostLocks::timing_window`]): no other timing and no long work runs while it is held. Its cells
/// ([`TimingWindow::cell`]) keep authors' shell commands out of each timed piece. Dropping it releases the window (the
/// long-work lock first). It stays on the thread that took it (its held time is that thread's timed work).
pub struct TimingWindow {
    shell_lock: PathBuf,
    /// The window's locks, released in this order: the long-work lock, then the race, build and activity locks.
    _locks: Vec<HeldLock>,
    _hold: WindowHold,
    _count: WindowCount,
}

/// The queue directory of `lock` (`<lock>.queue`; module documentation).
pub fn queue(lock: &Path) -> PathBuf {
    PathBuf::from(format!("{}.queue", lock.display()))
}

/// A request's mode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Mode {
    Shared,
    Exclusive,
}

impl Mode {
    fn letter(self) -> char {
        match self {
            Mode::Shared => 's',
            Mode::Exclusive => 'x',
        }
    }

    fn flock(self) -> libc::c_int {
        match self {
            Mode::Shared => libc::LOCK_SH,
            Mode::Exclusive => libc::LOCK_EX,
        }
    }
}

/// The host's monotonic clock in nanoseconds (one clock for every process of the host).
fn monotonic_ns() -> u64 {
    let mut now = libc::timespec { tv_sec: 0, tv_nsec: 0 };
    // SAFETY: clock_gettime writes the timespec it is given.
    unsafe { libc::clock_gettime(libc::CLOCK_MONOTONIC, &mut now) };
    (now.tv_sec as u64).saturating_mul(1_000_000_000).saturating_add(now.tv_nsec as u64)
}

/// The start time of process `pid` (`/proc/<pid>/stat` field 22, clock ticks since boot); `None` when it is gone.
pub fn process_start(pid: u32) -> Option<u64> {
    let stat = std::fs::read_to_string(format!("/proc/{pid}/stat")).ok()?;
    // Field 2 (the command) is in parentheses and may hold spaces: the fields after the last `)` start at field 3.
    stat.rsplit_once(')')?.1.split_whitespace().nth(19)?.parse().ok()
}

/// A ticket of a waiting request (module documentation): removed when dropped.
struct Ticket {
    path: PathBuf,
    name: String,
    mode: Mode,
}

/// A ticket's fields from its name `<ns>-<pid>-<start>-<sequence>-<mode>`.
fn parse_ticket(name: &str) -> Option<(u32, u64, Mode)> {
    let fields: Vec<&str> = name.split('-').collect();
    let [_, pid, start, _, mode] = fields.as_slice() else { return None };
    let mode = match *mode {
        "s" => Mode::Shared,
        "x" => Mode::Exclusive,
        _ => return None,
    };
    Some((pid.parse().ok()?, start.parse().ok()?, mode))
}

impl Ticket {
    /// A new ticket of `holder` in `lock`'s queue (its file holds who asks and when, module documentation).
    fn take(lock: &Path, mode: Mode, holder: &Holder) -> Result<Self, String> {
        use std::io::Write;
        static SEQUENCE: AtomicU64 = AtomicU64::new(0);
        let queue = queue(lock);
        std::fs::create_dir_all(&queue).map_err(|e| format!("{}: {e}", queue.display()))?;
        let pid = std::process::id();
        let start = process_start(pid).unwrap_or(0);
        let name = format!("{:020}-{pid}-{start}-{}-{}", monotonic_ns(), SEQUENCE.fetch_add(1, Ordering::Relaxed), mode.letter());
        let path = queue.join(&name);
        let mut file = OpenOptions::new().write(true).create_new(true).open(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        let named = serde_json::to_vec(&Named { holder: holder.clone(), since_unix_ms: now_unix_ms() }).expect("a holder serializes");
        file.write_all(&named).map_err(|e| format!("{}: {e}", path.display()))?;
        Ok(Ticket { path, name, mode })
    }

    /// The live requests in the queue before this one that conflict with it (module documentation), oldest first.
    fn before_it(&self) -> Vec<Named> {
        let queue = self.path.parent().expect("a ticket lives in its queue");
        let conflicting = |name: &str| parse_ticket(name).is_some_and(|(_, _, mode)| self.mode == Mode::Exclusive || mode == Mode::Exclusive);
        let Ok(entries) = std::fs::read_dir(queue) else { return vec![] };
        let mut names: Vec<String> = entries.flatten().map(|e| e.file_name().to_string_lossy().to_string()).filter(|n| n.as_str() < self.name.as_str() && conflicting(n)).collect();
        names.sort();
        names
            .iter()
            .filter_map(|name| std::fs::read(queue.join(name)).ok().and_then(|bytes| serde_json::from_slice::<Named>(&bytes).ok()))
            .collect()
    }

    /// Hold the lock now taken (`lock` held on `path`): the holder record under `<path>.holders/<ticket name>` (module
    /// documentation), written before the ticket leaves the queue.
    fn holding(self, path: &Path, lock: FileLock, holder: &Holder) -> Result<HeldLock, String> {
        let dir = holders_dir(path);
        std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        let record = dir.join(&self.name);
        let named = serde_json::to_vec(&Named { holder: holder.clone(), since_unix_ms: now_unix_ms() }).expect("a holder serializes");
        std::fs::write(&record, named).map_err(|e| format!("{}: {e}", record.display()))?;
        Ok(HeldLock { record: Some(record), _lock: lock })
    }

    /// How many earlier live tickets conflict with this one (module documentation; a stale ticket is removed on the way).
    fn ahead(&self) -> Result<usize, String> {
        let queue = self.path.parent().expect("a ticket lives in its queue");
        let entries = std::fs::read_dir(queue).map_err(|e| format!("{}: {e}", queue.display()))?;
        let mut ahead = 0;
        for entry in entries.flatten() {
            let name = entry.file_name().to_string_lossy().to_string();
            if name >= self.name {
                continue;
            }
            let Some((pid, start, mode)) = parse_ticket(&name) else { continue };
            if process_start(pid) != Some(start) {
                let _ = std::fs::remove_file(entry.path());
                continue;
            }
            if self.mode == Mode::Exclusive || mode == Mode::Exclusive {
                ahead += 1;
            }
        }
        Ok(ahead)
    }
}

impl Drop for Ticket {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.path);
    }
}

fn open_lock_file(path: &Path) -> Result<File, String> {
    OpenOptions::new().read(true).write(true).create(true).truncate(false).open(path).map_err(|e| format!("{}: {e}", path.display()))
}

fn lock(path: &Path, mode: libc::c_int) -> Result<FileLock, String> {
    FileLock::acquire(open_lock_file(path)?, mode).map_err(|e| format!("{}: {e}", path.display()))
}

/// `path` in `mode`, first come, first served (module documentation), held with its holder record; the wait counts as
/// `wait` in this thread's job status (`job_status`: the requests before it and who they are, then who holds the lock
/// and since when, read again at most every [`WHO_POLL`]). Its first try of the lock does not block, only so that the
/// status can say whether a holder runs; then it waits in `flock` as the first of its queue.
fn in_turn(path: &Path, mode: Mode, wait: HostWait) -> Result<HeldLock, String> {
    let holder = this_holder();
    let ticket = Ticket::take(path, mode, &holder)?;
    let shows = job_status::is_attached();
    let mut shown: Option<(Waiting, Instant)> = None;
    let mut show = |waiting: Waiting, ticket: &Ticket| {
        let stale = shown.is_none_or(|(was, at)| was != waiting || at.elapsed() >= WHO_POLL);
        if shows && stale {
            job_status::waiting_on(waiting, job_status::WaitingOn { holders: holders(path), before: ticket.before_it() });
            shown = Some((waiting, Instant::now()));
        }
    };
    loop {
        let ahead = ticket.ahead()?;
        if ahead == 0 {
            break;
        }
        show(Waiting { lock: wait, ahead, holder_runs: false }, &ticket);
        std::thread::sleep(QUEUE_POLL);
    }
    let held = match FileLock::acquire(open_lock_file(path)?, mode.flock() | libc::LOCK_NB) {
        Ok(held) => held,
        Err(error) if error.kind() == std::io::ErrorKind::WouldBlock => {
            show(Waiting { lock: wait, ahead: 0, holder_runs: true }, &ticket);
            lock(path, mode.flock())?
        }
        Err(error) => return Err(format!("{}: {error}", path.display())),
    };
    let held = ticket.holding(path, held, &holder)?;
    if shown.is_some() {
        job_status::waited();
    }
    Ok(held)
}

/// `path` exclusively without a queue or holder record (the build and race locks, taken only by a window holder after
/// the activity lock, whose record names the window).
fn plain(path: &Path) -> Result<HeldLock, String> {
    Ok(HeldLock { record: None, _lock: lock(path, libc::LOCK_EX)? })
}

impl HostLocks {
    /// The shell lock of authors' shell commands (`<activity_lock>.shell`; module documentation).
    pub fn shell_lock(&self) -> PathBuf {
        PathBuf::from(format!("{}.shell", self.activity_lock.display()))
    }

    /// The long-work lock (`<activity_lock>.long`; module documentation).
    pub fn long_work_lock(&self) -> PathBuf {
        PathBuf::from(format!("{}.long", self.activity_lock.display()))
    }

    pub fn validate(&self) -> Result<(), String> {
        let paths = [&self.activity_lock, &self.build_lock, &self.race_lock];
        if paths.iter().any(|p| !p.is_absolute()) || paths.iter().collect::<std::collections::BTreeSet<_>>().len() != 3 {
            return Err("three distinct absolute activity/build/race lock paths required".into());
        }
        Ok(())
    }

    /// The lease of long work (module documentation): the long-work lock shared, after the timing windows that hold it
    /// or asked for it before (a window keeps long work out until it ends); a window that asks later waits for it. Once
    /// per thread: while this thread holds the lock (an earlier lease, a [`one_gate`]), it takes no ticket and waits for
    /// nothing. Refused while this thread holds a timing window (it would wait for that window).
    pub fn long_work(&self) -> Result<HostLease, String> {
        self.validate()?;
        if !holds_long_work() {
            refuse_long_work_under_window()?;
            let asked = Instant::now();
            let held = in_turn(&self.long_work_lock(), Mode::Shared, HostWait::LongWork)?;
            time_ledger::add_wait(HostWait::LongWork, asked.elapsed());
            SHARED.with(|hold| hold.borrow_mut().lock = Some(held));
        }
        SHARED.with(|hold| hold.borrow_mut().leases += 1);
        Ok(HostLease { _locks: vec![], _window: None, _count: None, _shared: Some(SharedHold { _not_send: std::marker::PhantomData }), _cell: None })
    }

    /// The lease of an author's shell work (the provider's guardian takes the same lock for every Bash call; a transport
    /// without that guardian holds it for the whole call): the shell lock shared, after the timed cells that hold it or
    /// asked for it before; never behind long work or a window.
    pub fn shell(&self) -> Result<HostLease, String> {
        self.validate()?;
        let asked = Instant::now();
        let held = in_turn(&self.shell_lock(), Mode::Shared, HostWait::Shell)?;
        time_ledger::add_wait(HostWait::Shell, asked.elapsed());
        Ok(HostLease { _locks: vec![held], _window: None, _count: None, _shared: None, _cell: None })
    }

    /// The lease of maintenance work (cleanup, reclaim, record repair) while author sessions may be live: the lease of
    /// long work. Maintenance never takes a timing lease.
    pub fn maintenance(&self) -> Result<HostLease, String> {
        self.long_work()
    }

    /// A timing's window (module documentation), for timed measurements only: the activity lock in its turn (other
    /// timings), the build and race locks, then the long-work lock exclusively (the long work that runs when its turn
    /// comes, or asked before: [`HostWait::LongWorkBeforeWindow`]), kept to the window's end. The window is held (the
    /// slot, `time_ledger::window_opened`) from then on. Refused while this thread holds the long-work lease (the window
    /// would wait for it).
    pub fn timing_window(&self) -> Result<TimingWindow, String> {
        self.validate()?;
        refuse_timing_under_long_work()?;
        let asked = Instant::now();
        let activity = in_turn(&self.activity_lock, Mode::Exclusive, HostWait::TimingWindow)?;
        let (build, race) = (plain(&self.build_lock)?, plain(&self.race_lock)?);
        time_ledger::add_wait(HostWait::TimingWindow, asked.elapsed());
        let turn = Instant::now();
        let long_work = in_turn(&self.long_work_lock(), Mode::Exclusive, HostWait::LongWorkBeforeWindow)?;
        time_ledger::add_wait(HostWait::LongWorkBeforeWindow, turn.elapsed());
        Ok(TimingWindow { shell_lock: self.shell_lock(), _locks: vec![long_work, race, build, activity], _hold: time_ledger::window_opened(), _count: WindowCount::new() })
    }

    /// The whole timing lease for one timed piece of work (a profile's cell, the final measurement, the engine kind's
    /// cells): its window and one cell, released together (the cell's lock first).
    pub fn timing(&self) -> Result<HostLease, String> {
        let window = self.timing_window()?;
        let cell = window.cell_lock()?;
        let TimingWindow { _locks: window_locks, _hold, _count, .. } = window;
        let mut locks = vec![cell];
        locks.extend(window_locks);
        Ok(HostLease { _locks: locks, _window: Some(_hold), _count: Some(_count), _shared: None, _cell: Some(CellHold::now()) })
    }
}

impl TimingWindow {
    /// One timed cell inside the window: the shell lock exclusively, after the shell commands that run or asked before
    /// (the window keeps long work out already). Refused while this thread holds the long-work lease.
    pub fn cell(&self) -> Result<HostLease, String> {
        Ok(HostLease { _locks: vec![self.cell_lock()?], _window: None, _count: None, _shared: None, _cell: Some(CellHold::now()) })
    }

    /// The lock of one cell ([`TimingWindow::cell`]).
    fn cell_lock(&self) -> Result<HeldLock, String> {
        refuse_timing_under_long_work()?;
        let asked = Instant::now();
        let shell = in_turn(&self.shell_lock, Mode::Exclusive, HostWait::Cell)?;
        time_ledger::add_wait(HostWait::Cell, asked.elapsed());
        Ok(shell)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::query::time_ledger::{Work, measure};
    use std::sync::mpsc::{Receiver, Sender, channel};

    const SETTLE: Duration = Duration::from_millis(300);

    fn locks(name: &str) -> (PathBuf, HostLocks) {
        let root = crate::controller::test_support::scratch_root(name);
        std::fs::create_dir_all(&root).unwrap();
        let locks = HostLocks { activity_lock: root.join("activity.lock"), build_lock: root.join("build.lock"), race_lock: root.join("race.lock") };
        (root, locks)
    }

    /// Run `take` on its own thread; the receiver gets `name` once it holds what it took, and the thread keeps it until
    /// `release` is dropped.
    fn holder<T: 'static>(name: &'static str, order: Sender<&'static str>, take: impl FnOnce() -> T + Send + 'static) -> (Sender<()>, std::thread::JoinHandle<()>) {
        let (release, released) = channel::<()>();
        let thread = std::thread::spawn(move || {
            let held = take();
            order.send(name).unwrap();
            let _ = released.recv();
            drop(held);
        });
        (release, thread)
    }

    /// What arrives within [`SETTLE`] (a check that nothing arrives).
    fn next(order: &Receiver<&'static str>) -> Option<&'static str> {
        order.recv_timeout(SETTLE).ok()
    }

    /// What arrives within a few seconds (a check that something arrives: the host may be loaded by timed calls).
    fn arrives(order: &Receiver<&'static str>) -> Option<&'static str> {
        order.recv_timeout(Duration::from_secs(10)).ok()
    }

    /// A timing lease counts its waits on the thread that takes it: none while the machine is free; while long work
    /// holds the long-work lock when its turn comes, it waits for that long work (counted apart from the wait for its
    /// turn, and not as held time of the slot); its held time is the thread's timed work.
    #[test]
    fn a_timing_lease_counts_its_waits_and_its_held_time_on_its_thread() {
        let (root, locks) = locks("host-locks-waits");
        let (lease, free) = measure(|| locks.timing().unwrap());
        drop(lease);
        assert_eq!(free.windows, 1);
        assert!(free.waited() < Duration::from_millis(200), "{free:?}");
        let (taken, held) = channel();
        let long_work = locks.clone();
        let holder = std::thread::spawn(move || {
            let shared = long_work.long_work().unwrap();
            taken.send(()).unwrap();
            std::thread::sleep(Duration::from_millis(400));
            drop(shared);
        });
        held.recv().unwrap();
        let ((), busy) = measure(|| {
            let lease = locks.timing().unwrap();
            std::thread::sleep(Duration::from_millis(50));
            drop(lease);
        });
        holder.join().unwrap();
        assert!(busy.windows == 1 && busy.waits[&HostWait::LongWorkBeforeWindow] >= Duration::from_millis(300), "{busy:?}");
        assert!(busy.waits.get(&HostWait::TimingWindow).copied().unwrap_or_default() < Duration::from_millis(200), "{busy:?}");
        assert!(busy.waits.get(&HostWait::Cell).copied().unwrap_or_default() < Duration::from_millis(200), "{busy:?}");
        assert!(busy.work[&Work::Timed] >= Duration::from_millis(50) && busy.slot_held < Duration::from_millis(300), "{busy:?}");
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// Lock protocol 7: a window keeps long work out from its turn to its end, and waits only
    /// for the long work that runs when its turn comes. Long work that runs when the window's turn comes ends first; long
    /// work that asks while the window waits for it, or while it is held, starts when the window ends (both together),
    /// never between its cells, and the window's cells never wait for long work; a window that waits in the queue for
    /// its turn holds nothing that long work needs (long work that asks then starts at once, and that window's turn
    /// waits for it).
    #[test]
    fn a_window_keeps_long_work_out_from_its_turn_to_its_end() {
        let (root, locks) = locks("host-locks-long-work");
        let (order, done) = channel();
        let running = locks.clone();
        let (end_running, running) = holder("running long work", order.clone(), move || running.long_work().unwrap());
        assert_eq!(arrives(&done), Some("running long work"));
        let (cells_go, go) = channel::<()>();
        let timing = locks.clone();
        let window_order = order.clone();
        let window = std::thread::spawn(move || {
            let ((), spent) = measure(|| {
                let window = timing.timing_window().unwrap();
                window_order.send("window").unwrap();
                go.recv().unwrap();
                for _ in 0..3 {
                    let ((), cell) = measure(|| drop(window.cell().unwrap()));
                    assert!(cell.waited() < Duration::from_millis(100), "a cell never waits for long work: {cell:?}");
                }
                window_order.send("cells done").unwrap();
                go.recv().unwrap();
            });
            spent
        });
        assert_eq!(next(&done), None, "the window's turn waits for the long work that runs");
        let during_turn = locks.clone();
        let (end_during_turn, during_turn) = holder("long work asked at the window's turn", order.clone(), move || during_turn.long_work().unwrap());
        assert_eq!(next(&done), None, "long work that asks while the window waits for its turn's long work waits for the window");
        drop(end_running);
        assert_eq!(arrives(&done), Some("window"));
        let during_window = locks.clone();
        let (end_during_window, during_window) = holder("long work asked in the window", order.clone(), move || during_window.long_work().unwrap());
        cells_go.send(()).unwrap();
        assert_eq!(arrives(&done), Some("cells done"), "no long work ran between the cells");
        assert_eq!(next(&done), None, "long work waits for the window's end");
        cells_go.send(()).unwrap();
        let mut after: Vec<_> = [arrives(&done), arrives(&done)].into_iter().flatten().collect();
        after.sort();
        assert_eq!(after, ["long work asked at the window's turn", "long work asked in the window"], "both start when the window ends");
        let spent = window.join().unwrap();
        assert!(spent.waits[&HostWait::LongWorkBeforeWindow] >= Duration::from_millis(250), "{spent:?}");
        // A window that waits in the queue holds nothing long work needs; its turn waits for the long work that asked
        // meanwhile.
        let held = locks.clone();
        let (end_held, held) = holder("held window", order.clone(), move || held.timing_window().unwrap());
        drop(end_during_turn);
        drop(end_during_window);
        assert_eq!(arrives(&done), Some("held window"));
        let queued = locks.clone();
        let (end_queued, queued) = holder("queued window", order.clone(), move || queued.timing_window().unwrap());
        assert_eq!(next(&done), None, "one timing at a time");
        let asked = locks.clone();
        let (end_asked, asked) = holder("long work asked while a window waits in the queue", order.clone(), move || asked.long_work().unwrap());
        assert_eq!(next(&done), None, "it waits for the held window");
        drop(end_held);
        assert_eq!(arrives(&done), Some("long work asked while a window waits in the queue"), "it goes before the queued window's turn");
        assert_eq!(next(&done), None, "the queued window's turn waits for it");
        drop(end_asked);
        assert_eq!(arrives(&done), Some("queued window"));
        drop(end_queued);
        for thread in [running, during_turn, during_window, held, queued, asked] {
            thread.join().unwrap();
        }
        assert!(std::fs::read_dir(queue(&locks.long_work_lock())).unwrap().next().is_none(), "every ticket left the queue");
        assert!(holders(&locks.long_work_lock()).is_empty() && holders(&locks.activity_lock).is_empty(), "every holder record is removed");
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// A thread that holds a timing window cannot take long work (it would wait for its own window), and a thread that
    /// holds long work cannot take a window (it would wait for itself): both are refused, never a wait.
    #[test]
    fn a_window_and_long_work_on_one_thread_are_refused() {
        let (root, locks) = locks("host-locks-one-thread");
        let window = locks.timing_window().unwrap();
        assert!(locks.long_work().is_err(), "long work under a window is refused");
        drop(window);
        let lease = locks.timing().unwrap();
        assert!(locks.long_work().is_err(), "long work under a timing lease is refused");
        drop(lease);
        let long_work = locks.long_work().unwrap();
        assert!(locks.timing_window().is_err(), "a window under long work is refused");
        drop(long_work);
        drop(locks.long_work().expect("long work once the window and the lease ended"));
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// Who holds and who waits (lock protocol 7): a job waiting for the timing slot shows in its status
    /// who holds the window (session, kind of work, job) and since when, and who asked before it; its line names another
    /// session's work by its kind and its own session's by its job; the records leave with the holder.
    #[test]
    fn a_waiting_job_names_who_holds_its_lock_and_since_when() {
        let (root, locks) = locks("host-locks-who");
        let job_dir = |session: &str, job: &str, action: &str| {
            let dir = root.join(session).join("calls/0001/local-jobs").join(job);
            std::fs::create_dir_all(&dir).unwrap();
            std::fs::write(dir.join("request.json"), serde_json::to_vec(&serde_json::json!({"action": action})).unwrap()).unwrap();
            dir
        };
        let (order, done) = channel();
        let other = job_dir("query-0001", "0003-t1", "trial");
        let held = locks.clone();
        let (end_held, held) = holder("held", order.clone(), move || job_status::attach(&other, || held.timing_window().unwrap()));
        assert_eq!(arrives(&done), Some("held"));
        let records = holders(&locks.activity_lock);
        assert_eq!(records.len(), 1);
        assert_eq!(records[0].holder, Holder { session: "query-0001".into(), what: "trial".into(), job: Some("0003-t1".into()) });
        let stage = locks.clone();
        let (end_stage, stage) = holder("stage", order.clone(), move || {
            acting_as(Holder { session: "query-0002".into(), what: "evaluation".into(), job: None }, || stage.timing_window().unwrap())
        });
        let mine = job_dir("query-0002", "0007-chk", "case_check");
        let waiting = locks.clone();
        let mine_job = mine.clone();
        let (end_waiting, waiting) = holder("waiting", order.clone(), move || job_status::attach(&mine_job, || waiting.timing_window().unwrap()));
        let status = || -> serde_json::Value { crate::controller::records::read_json(&mine.join(job_status::STATUS_FILE)).unwrap_or_default() };
        let started = Instant::now();
        while status()["waiting"]["before"].as_array().map_or(0, Vec::len) < 1 {
            assert!(started.elapsed() < Duration::from_secs(10), "{}", status());
            std::thread::sleep(Duration::from_millis(20));
        }
        let shown = status();
        assert_eq!(shown["waiting"]["holders"][0]["what"], "trial", "{shown}");
        assert_eq!(shown["waiting"]["before"][0]["what"], "evaluation", "{shown}");
        let now = shown["waiting"]["holders"][0]["since_unix_ms"].as_u64().unwrap() + 125_000;
        let line = job_status::line(&shown, now);
        assert!(line.contains("1 request before it (your evaluation), after the one that runs: held by another session's trial (for 2 min 5 s)"), "{line}");
        drop(end_held);
        assert_eq!(arrives(&done), Some("stage"));
        drop(end_stage);
        assert_eq!(arrives(&done), Some("waiting"));
        drop(end_waiting);
        for thread in [held, stage, waiting] {
            thread.join().unwrap();
        }
        assert!(holders(&locks.activity_lock).is_empty() && holders(&locks.long_work_lock()).is_empty(), "the records leave with their holders");
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// One pass of the gate per job: inside [`one_gate`] the first lease is kept until the
    /// gate ends, and a later lease on the same thread takes no ticket, so it does not wait for a cell that asked
    /// meanwhile (which waits for this thread); a timing on that thread is refused while it holds the lease; another
    /// thread's lease is its own.
    #[test]
    fn a_job_passes_the_gate_once() {
        let (root, locks) = locks("host-locks-one-gate");
        let (order, done) = channel();
        let (held_send, held) = channel::<()>();
        let (cell_asked, asked) = channel::<()>();
        let gate_locks = locks.clone();
        let job = std::thread::spawn(move || {
            one_gate(|| {
                drop(gate_locks.long_work().unwrap());
                assert!(holds_long_work(), "the gate keeps the first lease");
                held_send.send(()).unwrap();
                asked.recv().unwrap();
                let ((), again) = measure(|| drop(gate_locks.long_work().expect("a later phase passes at once")));
                assert!(again.waited() < Duration::from_millis(100), "{again:?}");
                assert!(gate_locks.timing().is_err(), "no timing while this thread holds the long-work lease");
            });
            assert!(!holds_long_work(), "the gate's end releases the lease");
        });
        held.recv().unwrap();
        let cell_locks = locks.clone();
        let (end_cell, cell) = holder("cell", order.clone(), move || cell_locks.timing().unwrap());
        // The cell's ticket stays in the long-work lock's queue while it waits for the job's lease.
        while std::fs::read_dir(queue(&locks.long_work_lock())).map(|d| d.count()).unwrap_or(0) == 0 {
            std::thread::sleep(Duration::from_millis(5));
        }
        assert_eq!(next(&done), None, "the cell waits for the job's lease");
        cell_asked.send(()).unwrap();
        job.join().expect("the job's later phase did not wait behind the cell");
        assert_eq!(arrives(&done), Some("cell"));
        drop(end_cell);
        cell.join().unwrap();
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// A shell command never waits for long work, also not behind a cell that waits for long work (the cell's window
    /// takes the long-work lock before the cell takes the shell lock); that cell then waits for the shell command too.
    #[test]
    fn a_shell_command_never_waits_for_long_work() {
        let (root, locks) = locks("host-locks-shell-long");
        let (order, done) = channel();
        let running = locks.clone();
        let (end_running, running) = holder("running long work", order.clone(), move || running.long_work().unwrap());
        assert_eq!(arrives(&done), Some("running long work"));
        let cell_locks = locks.clone();
        let (end_cell, cell) = holder("cell", order.clone(), move || cell_locks.timing().unwrap());
        assert_eq!(next(&done), None, "the cell waits for the long work");
        let ((), shell) = measure(|| drop(locks.shell().expect("a shell command runs beside long work")));
        assert!(shell.waited() < Duration::from_millis(200), "{shell:?}");
        let command = locks.clone();
        let (end_command, command) = holder("shell command", order.clone(), move || command.shell().unwrap());
        assert_eq!(arrives(&done), Some("shell command"));
        drop(end_running);
        assert_eq!(next(&done), None, "the cell waits for the shell command that runs");
        drop(end_command);
        assert_eq!(arrives(&done), Some("cell"));
        drop(end_cell);
        for thread in [running, cell, command] {
            thread.join().unwrap();
        }
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// A shell command never waits for a timing's window: while the window waits for an earlier timing, or while it is
    /// held between cells.
    #[test]
    fn shell_commands_never_wait_for_a_window() {
        let (root, locks) = locks("host-locks-shell");
        let (order, done) = channel();
        let first = locks.clone();
        let (end_first, first) = holder("window", order.clone(), move || first.timing_window().unwrap());
        assert_eq!(arrives(&done), Some("window"));
        let timing = locks.clone();
        let (end_window, window) = holder("second window", order.clone(), move || timing.timing_window().unwrap());
        assert_eq!(next(&done), None, "the second window waits for the first");
        drop(locks.shell().expect("a shell command runs while a timing waits for another"));
        drop(end_first);
        assert_eq!(arrives(&done), Some("second window"));
        drop(locks.shell().expect("a shell command runs in a window between cells"));
        drop(end_window);
        window.join().unwrap();
        first.join().unwrap();
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// A cell waits for the shell command that runs when it asks; a shell command that asks after the waiting cell
    /// starts after it (a stream of shell commands cannot starve a cell); no shell command runs beside the cell.
    #[test]
    fn a_cell_waits_for_running_shell_commands_and_excludes_later_ones() {
        let (root, locks) = locks("host-locks-shell-fifo");
        let (order, done) = channel();
        let first = locks.clone();
        let (end_first, first) = holder("first shell command", order.clone(), move || first.shell().unwrap());
        assert_eq!(arrives(&done), Some("first shell command"));
        let timing = locks.clone();
        let (end_cell, cell) = holder("cell", order.clone(), move || timing.timing().unwrap());
        assert_eq!(next(&done), None);
        let second = locks.clone();
        let (end_second, second) = holder("second shell command", order.clone(), move || second.shell().unwrap());
        assert_eq!(next(&done), None, "the second shell command waits behind the cell");
        drop(end_first);
        assert_eq!(arrives(&done), Some("cell"));
        assert_eq!(next(&done), None);
        drop(end_cell);
        assert_eq!(arrives(&done), Some("second shell command"));
        drop(end_second);
        for thread in [first, cell, second] {
            thread.join().unwrap();
        }
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// The race's pattern: a window takes cell after cell, each asked again at once after the last;
    /// a shell command that asks during a cell runs before the next cell, not after the window; and the cells go on
    /// after it (neither side starves the other).
    #[test]
    fn a_shell_command_runs_between_two_cells_that_are_taken_back_to_back() {
        let (root, locks) = locks("host-locks-back-to-back");
        let (order, done) = channel::<&'static str>();
        let timing = locks.clone();
        let (cells_asked, asked) = channel::<()>();
        let stop = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        let cells = {
            let (order, stopped) = (order.clone(), stop.clone());
            std::thread::spawn(move || {
                let window = timing.timing_window().unwrap();
                let mut taken = 0;
                while !stopped.load(std::sync::atomic::Ordering::Relaxed) && taken < 1000 {
                    let cell = window.cell().unwrap();
                    taken += 1;
                    if taken == 1 {
                        cells_asked.send(()).unwrap();
                    }
                    std::thread::sleep(Duration::from_millis(20));
                    drop(cell);
                }
                order.send("cells done").unwrap();
                taken
            })
        };
        asked.recv().unwrap();
        let shell = locks.clone();
        let started = Instant::now();
        let command = std::thread::spawn(move || {
            drop(shell.shell().unwrap());
            started.elapsed()
        });
        let waited = command.join().unwrap();
        assert!(waited < Duration::from_secs(2), "the shell command waited {waited:?}: it must run between two cells, not after the window (20 s)");
        stop.store(true, std::sync::atomic::Ordering::Relaxed);
        assert_eq!(done.recv_timeout(Duration::from_secs(5)), Ok("cells done"));
        assert!(cells.join().unwrap() >= 1);
        assert!(std::fs::read_dir(queue(&locks.shell_lock())).unwrap().next().is_none(), "every ticket left the queue");
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// The timing slot is first come, first served by window, across processes and while a request waits in `flock`:
    /// while a window is held, a baselines helper's window (another process, `baselines/duckdb_baselines.py`), then two
    /// windows of this process ask; the helper, first of the queue, waits in `flock`; when the held window ends, the
    /// windows go in the order they asked, and the last one's job status names the two requests before it.
    #[test]
    fn timing_windows_of_this_and_another_process_go_first_come_first_served() {
        let (root, locks) = locks("host-locks-window-order");
        let (order, done) = channel();
        let held = locks.clone();
        let (end_held, held) = holder("held window", order.clone(), move || held.timing_window().unwrap());
        assert_eq!(arrives(&done), Some("held window"));
        let activity_queue = || std::fs::read_dir(queue(&locks.activity_lock)).map(|d| d.count()).unwrap_or(0);
        let wait_until = |what: &str, ready: &dyn Fn() -> bool| {
            let started = Instant::now();
            while !ready() {
                assert!(started.elapsed() < Duration::from_secs(10), "{what}");
                std::thread::sleep(Duration::from_millis(5));
            }
        };
        // The helper writes when it holds its window, then holds it until the release file exists.
        let (marker, release) = (root.join("helper-held"), root.join("helper-release"));
        let barriers = serde_json::to_string(&locks).unwrap();
        let script = format!("import json, os, sys, time\nsys.dont_write_bytecode = True\nsys.path.insert(0, {:?})\nimport duckdb_baselines as h\n\
with h.TimingWindow(json.loads({barriers:?})) as window:\n    open({:?}, 'w').write('held')\n    while not os.path.exists({:?}):\n        time.sleep(0.01)\n",
            concat!(env!("CARGO_MANIFEST_DIR"), "/../baselines"), marker.display().to_string(), release.display().to_string());
        let mut helper = std::process::Command::new("python3").args(["-I", "-c", &script]).spawn().unwrap();
        wait_until("the helper's window queues", &|| activity_queue() == 1);
        let second = locks.clone();
        let (end_second, second) = holder("second window", order.clone(), move || second.timing_window().unwrap());
        wait_until("the second window queues", &|| activity_queue() == 2);
        let job = root.join("third-job");
        std::fs::create_dir_all(&job).unwrap();
        let (third, third_job) = (locks.clone(), job.clone());
        let (end_third, third) = holder("third window", order.clone(), move || job_status::attach(&third_job, || third.timing_window().unwrap()));
        wait_until("the third window queues", &|| activity_queue() == 3);
        let status = || -> serde_json::Value { crate::controller::records::read_json(&job.join(job_status::STATUS_FILE)).unwrap_or_default() };
        wait_until("the third job's status names the two requests before it", &|| status()["waiting"]["ahead"] == 2);
        drop(end_held);
        wait_until("the helper takes its window first", &|| marker.exists());
        assert_eq!(next(&done), None, "one timing at a time: the second window waits for the helper's");
        std::fs::write(&release, "").unwrap();
        assert!(helper.wait().unwrap().success());
        assert_eq!(arrives(&done), Some("second window"));
        assert_eq!(next(&done), None, "the third window waits for the second");
        drop(end_second);
        assert_eq!(arrives(&done), Some("third window"));
        drop(end_third);
        for thread in [held, second, third] {
            thread.join().unwrap();
        }
        assert_eq!(activity_queue(), 0, "every ticket left the queue");
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// Lock protocol 7 across processes: a baselines helper's window (`baselines/duckdb_baselines.py`, another process)
    /// waits at its turn for this process's running long work, and long work of this process that asks while the
    /// helper's window is held starts only when the helper's window ends.
    #[test]
    fn a_helpers_window_and_this_processs_long_work_exclude_each_other() {
        let (root, locks) = locks("host-locks-helper-long-work");
        let (order, done) = channel();
        let (marker, release) = (root.join("helper-held"), root.join("helper-release"));
        let barriers = serde_json::to_string(&locks).unwrap();
        let script = format!("import json, os, sys, time\nsys.dont_write_bytecode = True\nsys.path.insert(0, {:?})\nimport duckdb_baselines as h\n\
with h.TimingWindow(json.loads({barriers:?})) as window:\n    open({:?}, 'w').write('held')\n    while not os.path.exists({:?}):\n        time.sleep(0.01)\n",
            concat!(env!("CARGO_MANIFEST_DIR"), "/../baselines"), marker.display().to_string(), release.display().to_string());
        let running = locks.clone();
        let (end_running, running) = holder("running long work", order.clone(), move || running.long_work().unwrap());
        assert_eq!(arrives(&done), Some("running long work"));
        let mut helper = std::process::Command::new("python3").args(["-I", "-c", &script]).spawn().unwrap();
        let started = Instant::now();
        while holders(&locks.activity_lock).is_empty() {
            assert!(started.elapsed() < Duration::from_secs(10), "the helper's window never got its turn");
            std::thread::sleep(Duration::from_millis(5));
        }
        std::thread::sleep(SETTLE);
        assert!(!marker.exists(), "the helper's window waits at its turn for the long work that runs");
        drop(end_running);
        let started = Instant::now();
        while !marker.exists() {
            assert!(started.elapsed() < Duration::from_secs(10), "the helper's window never started");
            std::thread::sleep(Duration::from_millis(5));
        }
        let asked = locks.clone();
        let (end_asked, asked) = holder("long work asked in the helper's window", order.clone(), move || asked.long_work().unwrap());
        assert_eq!(next(&done), None, "long work waits for the helper's window");
        std::fs::write(&release, "").unwrap();
        assert!(helper.wait().unwrap().success());
        assert_eq!(arrives(&done), Some("long work asked in the helper's window"));
        drop(end_asked);
        for thread in [running, asked] {
            thread.join().unwrap();
        }
        assert!(holders(&locks.long_work_lock()).is_empty() && holders(&locks.activity_lock).is_empty(), "the helper's records left with it");
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// Small work (lock protocol 7: the source check): this thread and a process it starts run on
    /// the small-work CPU only, and the thread's CPU set is the one it had before afterwards.
    #[test]
    fn small_work_runs_on_the_small_work_cpu_and_restores_the_threads_cpus() {
        let cpu = small_work_cpu().expect("this host's CPU set is readable");
        let allowed = || -> String {
            let status = std::fs::read_to_string("/proc/thread-self/status").unwrap();
            status.lines().find_map(|l| l.strip_prefix("Cpus_allowed_list:")).unwrap().trim().to_string()
        };
        let before = allowed();
        let (thread, child) = as_small_work(|| {
            let child = std::process::Command::new("sh").args(["-c", "grep Cpus_allowed_list /proc/self/status"]).output().unwrap();
            (allowed(), String::from_utf8(child.stdout).unwrap())
        })
        .expect("the CPU set can be set");
        assert_eq!(thread, cpu.to_string());
        assert_eq!(child.trim().strip_prefix("Cpus_allowed_list:").map(str::trim), Some(cpu.to_string().as_str()), "{child}");
        assert_eq!(allowed(), before);
    }

    /// A timing counts the slot it held: its windows' whole held time, and of it the cells' held time (the timed calls).
    #[test]
    fn a_timing_counts_its_window_and_its_cells_held() {
        let (root, locks) = locks("host-locks-slot");
        let ((), spent) = measure(|| {
            let window = locks.timing_window().unwrap();
            std::thread::sleep(Duration::from_millis(30));
            let cell = window.cell().unwrap();
            std::thread::sleep(Duration::from_millis(50));
            drop(cell);
            std::thread::sleep(Duration::from_millis(30));
        });
        assert!(spent.slot_held >= Duration::from_millis(110) && spent.cells_held >= Duration::from_millis(50) && spent.cells_held < Duration::from_millis(100), "{spent:?}");
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// A ticket of a process that is gone is removed by the next request; a ticket of a live process holds its place.
    #[test]
    fn a_stale_ticket_does_not_hold_the_queue() {
        let (root, locks) = locks("host-locks-stale");
        let shell_queue = queue(&locks.shell_lock());
        std::fs::create_dir_all(&shell_queue).unwrap();
        // A process id that cannot be live (above the kernel's pid limit) asked first, exclusively.
        let stale = shell_queue.join(format!("{:020}-4294967294-7-0-x", 1));
        std::fs::write(&stale, "").unwrap();
        drop(locks.shell().expect("a stale ticket is removed, not waited for"));
        assert!(!stale.exists());
        assert_eq!(parse_ticket("00000000000000000005-12-34-0-s"), Some((12, 34, Mode::Shared)));
        assert_eq!(parse_ticket("foreign-file"), None);
        assert!(process_start(std::process::id()).is_some());
        std::fs::remove_dir_all(&root).unwrap();
    }
}
