//! Running any number of worker tasks: with one worker, each task in turn on the calling thread; otherwise all of
//! them in one `fork_join` (the pool runs at most the call's `workers` of them at a time). Outputs come back in task
//! order.
use vstd::prelude::*;
use crate::gendb_entry::parallel::{Dispatch, fork_join, MAX_WORKERS, WorkerTask};
use crate::gendb_entry::runtime::WorkerFailure;

verus! {

/// The outputs of `tasks`, in order; `nt` is the call's worker count (one: serial on the calling thread).
pub fn run_rounds<T: WorkerTask>(tasks: Vec<T>, nt: usize, dispatch: &mut Dispatch) -> (r: Result<Vec<T::Output>, WorkerFailure>)
    requires
        1 <= nt <= MAX_WORKERS,
        forall|i: int| 0 <= i < tasks@.len() ==> #[trigger] tasks@[i].pre(),
    ensures
        r matches Ok(o) ==> o@.len() == tasks@.len() && forall|i: int| 0 <= i < tasks@.len() ==> #[trigger] tasks@[i].post(o@[i]),
{
    if nt > 1 {
        return fork_join(dispatch, tasks);
    }
    let ghost all = tasks@;
    let mut rest = tasks;
    let mut done: Vec<T::Output> = Vec::new();
    while rest.len() > 0
        invariant
            done@.len() + rest@.len() == all.len(),
            forall|i: int| 0 <= i < rest@.len() ==> #[trigger] rest@[i] == all[done@.len() + i],
            forall|i: int| 0 <= i < all.len() ==> #[trigger] all[i].pre(),
            forall|i: int| 0 <= i < done@.len() ==> #[trigger] all[i].post(done@[i]),
        decreases rest@.len(),
    {
        let ghost r0 = rest@;
        let ghost d0 = done@.len();
        let t = rest.remove(0);
        assert(t == all[d0 as int]);
        let o = t.run();
        done.push(o);
        proof {
            assert forall|i: int| 0 <= i < rest@.len() implies #[trigger] rest@[i] == all[done@.len() + i] by {
                assert(rest@[i] == r0[i + 1]);
            }
            assert forall|i: int| 0 <= i < done@.len() implies #[trigger] all[i].post(done@[i]) by {
                if i == d0 { assert(done@[i] == o); }
            }
        }
    }
    Ok(done)
}

} // verus!
