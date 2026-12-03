//! Running a list of worker tasks: one task runs on the calling thread, more go to `fork_join`.
use vstd::prelude::*;
use crate::gendb_entry::parallel::{Dispatch, WorkerTask, fork_join};

verus! {

/// Every task's output, in task order.
pub fn run_all<T: WorkerTask>(dispatch: &mut Dispatch, tasks: Vec<T>) -> (outs: Vec<T::Output>)
    requires forall|i: int| 0 <= i < tasks@.len() ==> #[trigger] tasks@[i].pre(),
    ensures outs@.len() == tasks@.len(), forall|i: int| 0 <= i < tasks@.len() ==> #[trigger] tasks@[i].post(outs@[i]),
{
    let ghost tv = tasks@;
    if tasks.len() == 1 {
        let mut tasks = tasks;
        let task = tasks.pop().unwrap();
        assert(task == tv[0]);
        let o = task.run();
        let mut v: Vec<T::Output> = Vec::new();
        v.push(o);
        return v;
    }
    let r = fork_join(dispatch, tasks);
    match r {
        Ok(o) => o,
        Err(_) => {
            proof { assert(false); }
            Vec::new()
        },
    }
}

} // verus!
