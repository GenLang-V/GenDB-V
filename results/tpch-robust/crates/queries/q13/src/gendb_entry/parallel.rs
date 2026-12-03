// FRAMEWORK FILE: verified fork/join on the process's worker pool (pool runtime; source
// `verification/obligations/pool/parallel.rs`, assembled as `crate::gendb_entry::parallel` into every crate of the query
// entries v6 and v7).
//
// Copied unchanged into those crates. Authors cannot edit it. It is checked by Verus with `--no-cheating` together with
// the candidate and contains no `assume`, `admit` or `external_body`.
//
// Agent code cannot name threads or the runtime crate (refusal list rule `direct_thread`: `thread`, `gendb_rt`), so its
// tasks run only through `fork_join`. The author chooses the partition (the list of tasks and what each covers) and the
// merge (code over the returned outputs), and proves both; nothing here assumes coverage or merge. `fork_join` gives
// each task to the process's worker pool (`gendb_rt::spawn`: the task runs exactly once, on a pool thread or on the
// calling thread) and joins every handle it created before it returns, in task order; on return every task has
// finished and is dropped. The first join hands all the tasks to the pool at once; they start in task order. Any
// number of tasks per call: at most `workers` of them (the worker count of the call, which the shim gives the pool)
// run at one time: the calling thread, which runs waiting tasks while it joins, and up to `workers - 1` pool threads;
// a waiting task goes to the next free one, so many small tasks balance uneven work. At 1 worker the calling thread
// runs every task. The pool's threads start in the first call that needs them and stay for the later calls of the
// process; they hold no task between calls.
//
// The `workers` argument of a query is the maximum number of tasks running at one time, not a requirement: a call may
// use fewer tasks, or none (a serial path), whenever that is faster.
//
// A task may allocate, free and call any verified function: `WorkerTask::run` has no `no_unwind`. Allocate a task's
// buffers inside the task at the size it needs (`Vec::with_capacity` needs no start values). A failed allocation or
// any other unwind in a task aborts the process (the pool catches the unwind and aborts): no status, no rows, never a
// wrong answer (trusted assumption `call_progress`). The helpers of `work.rs` (shared with storage crates, whose text
// describes the one-thread-per-task runtime where a task could not allocate) stay usable and are no longer needed.
// `fork_join` always returns `Ok`: `WorkerFailure` and `QueryError::WorkerFailed` remain as types so that code written
// for the earlier runtime still verifies, but no code creates a `WorkerFailure`.
//
// A task cannot call `fork_join` itself: it would need a `Dispatch`, which only the entry creates and lends for the call
// (not `'static`), and calling the entry from code it reaches is a call-graph cycle that Verus refuses. A `join` on a
// pool thread would abort the process.
// Trusted: the runtime crate's `spawn`/`join` contracts (the contract text of vstd's spawn and join, without join's
// `Err`; claim assumptions `threads` and `fair_scheduling`).
use vstd::prelude::*;
use gendb_rt::{spawn, Handle};
use super::runtime::WorkerFailure;

verus! {

/// The largest worker count of one call (= the host's worker bound `gendb_runtime::abi::MAX_WORKERS`). It bounds the
/// tasks that run at one time, not the tasks of one `fork_join` call.
pub const MAX_WORKERS: usize = 64;

/// One unit of work that `fork_join` runs on a pool thread or on the calling thread. Implemented by the author.
pub trait WorkerTask: Sized + Send + 'static {
    type Output: Send + 'static;

    /// What `run` needs (for example: its row range is inside the input).
    spec fn pre(&self) -> bool;

    /// What `run` guarantees about its output (for example: the partial SUM of its row range).
    spec fn post(&self, out: Self::Output) -> bool;

    /// The row range `[lo, hi)` this task covers, reported as dispatch evidence only. No proof uses it; coverage is
    /// proved through `pre`/`post`.
    fn declared_rows(&self) -> (u64, u64)
        no_unwind;

    /// The task body. It may allocate and call any verified function; an unwind in it aborts the process.
    fn run(self) -> (out: Self::Output)
        requires self.pre(),
        ensures self.post(out);
}

/// Dispatch evidence of one entry call: tasks given to the pool and joined by `fork_join` calls that received this
/// value, and their declared row ranges. Fields are private and the constructor is visible only inside
/// `crate::gendb_entry`, so agent code cannot create or reset one. Descriptive evidence only; not a proof input.
pub struct Dispatch {
    spawned: u64,
    joined: u64,
    ranges: Vec<(u64, u64)>,
}

impl Dispatch {
    pub(super) fn new() -> Dispatch {
        Dispatch { spawned: 0, joined: 0, ranges: Vec::new() }
    }

    pub(super) fn into_parts(self) -> (u64, u64, Vec<(u64, u64)>) {
        (self.spawned, self.joined, self.ranges)
    }
}

fn saturating_add(a: u64, b: u64) -> (r: u64)
    ensures r == if a + b <= u64::MAX { (a + b) as u64 } else { u64::MAX },
{
    if a <= u64::MAX - b { a + b } else { u64::MAX }
}

/// Verified pass-through of the runtime crate's `spawn`: the task's postcondition reaches the joiner.
fn spawn_task<T: WorkerTask>(task: T) -> (h: Handle<T::Output>)
    requires task.pre(),
    ensures forall|ret: T::Output| #[trigger] h.predicate(ret) ==> task.post(ret),
{
    spawn(move || -> (out: T::Output)
        requires task.pre(),
        ensures task.post(out),
    { task.run() })
}

/// Run every task on the pool and join them all. Always `Ok`: each task's output in task order, with its `post`. The
/// `Result` type stays so that code written for the earlier runtime still verifies. `fork_join` itself may unwind (the
/// runtime's `spawn`, `Vec` growth have no `no_unwind` spec); an unwind on the calling thread aborts the process in the
/// shim and produces no status.
pub fn fork_join<T: WorkerTask>(dispatch: &mut Dispatch, tasks: Vec<T>) -> (r: Result<Vec<T::Output>, WorkerFailure>)
    requires
        forall|i: int| 0 <= i < tasks.len() ==> #[trigger] tasks@[i].pre(),
    ensures
        r is Ok,
        r matches Ok(outs) ==> outs.len() == tasks.len()
            && forall|i: int| 0 <= i < tasks.len() ==> #[trigger] tasks@[i].post(outs@[i]),
{
    let ghost orig = tasks@;
    let n = tasks.len();
    // Dispatch evidence in task order.
    let mut i: usize = 0;
    while i < n
        invariant n == tasks.len(), i <= n,
        decreases n - i,
    {
        let rows = tasks[i].declared_rows();
        dispatch.ranges.push(rows);
        i = i + 1;
    }
    let mut tasks = tasks;
    // Spawn from the back: handles[k] runs orig[n - 1 - k].
    let mut handles: Vec<Handle<T::Output>> = Vec::new();
    let mut spawned: usize = 0;
    while tasks.len() > 0
        invariant
            n == orig.len(),
            spawned == handles.len(),
            tasks@ == orig.subrange(0, tasks.len() as int),
            handles.len() + tasks.len() == n,
            forall|i: int| 0 <= i < orig.len() ==> #[trigger] orig[i].pre(),
            forall|k: int, ret: T::Output| 0 <= k < handles.len() && #[trigger] handles@[k].predicate(ret)
                ==> orig[n - 1 - k].post(ret),
        decreases tasks.len(),
    {
        let task = tasks.pop().unwrap();
        let h = spawn_task(task);
        handles.push(h);
        spawned = spawned + 1;
    }
    // Join from the back of `handles`, i.e. in task order; every handle is joined.
    let mut outs: Vec<T::Output> = Vec::new();
    let mut joined: usize = 0;
    while handles.len() > 0
        invariant
            n == orig.len(),
            spawned == n,
            handles.len() + joined == n,
            outs.len() == joined,
            forall|i: int| 0 <= i < outs.len() ==> #[trigger] orig[i].post(outs@[i]),
            forall|k: int, ret: T::Output| 0 <= k < handles.len() && #[trigger] handles@[k].predicate(ret)
                ==> orig[n - 1 - k].post(ret),
        decreases handles.len(),
    {
        let h = handles.pop().unwrap();
        let v = h.join();
        outs.push(v);
        joined = joined + 1;
    }
    assert(spawned == n && joined == n && handles.len() == 0);
    dispatch.spawned = saturating_add(dispatch.spawned, spawned as u64);
    dispatch.joined = saturating_add(dispatch.joined, joined as u64);
    Ok(outs)
}

} // verus!
