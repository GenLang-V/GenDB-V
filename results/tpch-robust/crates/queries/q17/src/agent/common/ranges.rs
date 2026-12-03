//! Row ranges for parallel tasks, as a list of boundaries `b[0] = 0 <= b[1] <= ... <= b[nt] = n` (`bnd_ok`); task
//! `t` takes the rows `b[t]..b[t + 1]`.
//!
//! `plan_ranges` sizes the ranges guided: each range takes `1 / (2 w)` of the rows still unassigned (at least
//! `min_rows`), so the first ranges are large (few tasks) and the last ones small. The pool hands the tasks out in
//! order, so a thread that reads slower (memory on the other NUMA node, a core shared with another worker) holds at
//! most about half a worker's share at once, and the small last ranges even out the end of the pass.
use vstd::prelude::*;

verus! {

/// `b` is a list of `b.len() - 1` ranges covering `0..n` in order.
pub open spec fn bnd_ok(b: Seq<usize>, n: int) -> bool {
    &&& b.len() >= 2
    &&& b[0] == 0
    &&& b[b.len() - 1] == n
    &&& forall|t: int| 0 <= t < b.len() - 1 ==> #[trigger] b[t] <= b[t + 1]
    &&& forall|t: int| 0 <= t < b.len() ==> #[trigger] b[t] <= n
}

/// The ranges of `n` rows for `w` workers: one range with one worker; else guided sizes (`1 / (2 w)` of the rest,
/// at least `min_rows`).
pub fn plan_ranges(n: usize, w: usize, min_rows: usize) -> (b: Vec<usize>)
    requires 1 <= w <= 1024, min_rows >= 1,
    ensures bnd_ok(b@, n as int),
{
    let mut b: Vec<usize> = Vec::new();
    b.push(0);
    if w == 1 || n == 0 {
        b.push(n);
        return b;
    }
    let div = 2 * w;
    let mut pos: usize = 0;
    while pos < n
        invariant
            div >= 1, min_rows >= 1, pos <= n, b@.len() >= 1, b@[0] == 0, b@[b@.len() - 1] == pos,
            pos > 0 ==> b@.len() >= 2,
            forall|t: int| 0 <= t < b@.len() - 1 ==> #[trigger] b@[t] <= b@[t + 1],
            forall|t: int| 0 <= t < b@.len() ==> #[trigger] b@[t] <= pos,
        decreases n - pos,
    {
        let rem = n - pos;
        let mut sz = rem / div;
        if sz < min_rows {
            sz = min_rows;
        }
        if sz > rem {
            sz = rem;
        }
        let ghost b0 = b@;
        pos = pos + sz;
        b.push(pos);
        proof {
            assert forall|t: int| 0 <= t < b@.len() - 1 implies #[trigger] b@[t] <= b@[t + 1] by {
                if t < b0.len() - 1 { assert(b@[t] == b0[t] && b@[t + 1] == b0[t + 1]); }
                else { assert(b@[t] == b0[t]); }
            }
            assert forall|t: int| 0 <= t < b@.len() implies #[trigger] b@[t] <= pos by {
                if t < b0.len() { assert(b@[t] == b0[t]); }
            }
        }
    }
    b
}

} // verus!
