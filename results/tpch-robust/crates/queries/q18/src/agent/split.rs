//! Splitting `0..n` rows into `nt` contiguous ranges of near-equal length (`split_ranges`), the task count for a
//! scan (`task_count`), and the owner of a row (`range_owner`: the range holding it).
use vstd::prelude::*;
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS, WorkerTask, fork_join};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::agent::aggjoin::{ranges_cover, lemma_ranges_order};

verus! {

/// Fewest rows per task of a scan worth a thread.
pub const MIN_SCAN_ROWS: usize = 262144;

/// The ranges as integer pairs.
pub open spec fn ranges_view(r: Seq<(usize, usize)>) -> Seq<(int, int)> {
    r.map_values(|p: (usize, usize)| (p.0 as int, p.1 as int))
}

/// `min(workers, max(1, n / min_rows))` tasks.
pub fn task_count(n: usize, workers: usize, min_rows: usize) -> (nt: usize)
    requires 1 <= workers <= MAX_WORKERS, min_rows >= 1,
    ensures 1 <= nt <= workers,
{
    let by_rows = n / min_rows;
    if by_rows < 1 { 1 } else if by_rows < workers { by_rows } else { workers }
}

/// `0..n` split into `nt` contiguous ranges: range `t` is `t * n / nt .. (t + 1) * n / nt`.
pub fn split_ranges(n: usize, nt: usize) -> (r: Vec<(usize, usize)>)
    requires 1 <= nt <= MAX_WORKERS,
    ensures r@.len() == nt, ranges_cover(ranges_view(r@), n as int),
{
    let mut r: Vec<(usize, usize)> = Vec::new();
    let q = n / nt;
    let rem = n % nt;
    // range t has q rows, plus one for the first rem ranges
    let mut start: usize = 0;
    let mut t: usize = 0;
    proof {
        assert(q * nt + rem == n) by (nonlinear_arith) requires q == n / nt, rem == n % nt, nt > 0;
    }
    while t < nt
        invariant
            t <= nt, nt <= MAX_WORKERS, q * nt + rem == n, rem < nt,
            start as int == q * t + (if t < rem { t as int } else { rem as int }),
            r@.len() == t,
            t > 0 ==> r@[0].0 == 0,
            t > 0 ==> r@[t - 1].1 == start,
            forall|u: int| 0 <= u < t ==> (#[trigger] r@[u]).0 <= r@[u].1,
            forall|u: int| 0 <= u < t - 1 ==> #[trigger] r@[u].1 == r@[u + 1].0,
        decreases nt - t,
    {
        proof {
            assert(q * t <= q * nt) by (nonlinear_arith) requires t <= nt, q >= 0;
            assert(q * (t + 1) <= q * nt) by (nonlinear_arith) requires t < nt, q >= 0;
            assert(q * (t + 1) == q * t + q) by (nonlinear_arith);
        }
        let len = if t < rem { q + 1 } else { q };
        let end = start + len;
        let ghost before = r@;
        r.push((start, end));
        proof {
            assert forall|u: int| 0 <= u < t + 1 implies (#[trigger] r@[u]).0 <= r@[u].1 by {
                if u < t { assert(r@[u] == before[u]); }
            }
            assert forall|u: int| 0 <= u < t implies #[trigger] r@[u].1 == r@[u + 1].0 by {
                if u + 1 < t { assert(r@[u] == before[u] && r@[u + 1] == before[u + 1]); } else { assert(r@[u] == before[u]); }
            }
        }
        start = end;
        t = t + 1;
    }
    proof {
        let v = ranges_view(r@);
        assert(start == n);
        assert forall|w: int| 0 <= w < v.len() implies (#[trigger] v[w]).0 <= v[w].1 by {}
        assert forall|w: int| 0 <= w < v.len() - 1 implies #[trigger] v[w].1 == v[w + 1].0 by {
            assert(r@[w].1 == r@[w + 1].0);
        }
    }
    r
}

/// A range of a cover lies inside `0..n`.
pub proof fn lemma_range_bounds(r: Seq<(int, int)>, n: int, w: int)
    requires ranges_cover(r, n), 0 <= w < r.len(),
    ensures 0 <= r[w].0 <= r[w].1 <= n,
{
    if w > 0 { lemma_ranges_order(r, n, 0, w); }
    if w < r.len() - 1 { lemma_ranges_order(r, n, w, r.len() - 1); }
}

/// The range holding row `j`, searching from range `w` (the last range when none does).
pub open spec fn owner_from(r: Seq<(int, int)>, j: int, w: int) -> int
    decreases r.len() - w,
{
    if w >= r.len() - 1 { w } else if j < r[w].1 { w } else { owner_from(r, j, w + 1) }
}

/// The range holding row `j`.
pub open spec fn range_owner(r: Seq<(int, int)>, j: int) -> int { owner_from(r, j, 0) }

/// A row of range `w` is owned by `w`; every row of `0..n` by some range.
pub proof fn lemma_range_owner(r: Seq<(int, int)>, n: int, j: int)
    requires ranges_cover(r, n), 0 <= j < n,
    ensures
        0 <= range_owner(r, j) < r.len(),
        forall|w: int| 0 <= w < r.len() ==> (range_owner(r, j) == w) == ((#[trigger] r[w]).0 <= j < r[w].1),
{
    lemma_owner_from(r, n, j, 0);
}

proof fn lemma_owner_from(r: Seq<(int, int)>, n: int, j: int, w0: int)
    requires ranges_cover(r, n), 0 <= w0 < r.len(), r[w0].0 <= j < n,
    ensures
        w0 <= owner_from(r, j, w0) < r.len(),
        forall|w: int| w0 <= w < r.len() ==> (owner_from(r, j, w0) == w) == ((#[trigger] r[w]).0 <= j < r[w].1),
{
    let o = lemma_owner_holds(r, n, j, w0);
    assert forall|w: int| w0 <= w < r.len() implies (o == w) == ((#[trigger] r[w]).0 <= j < r[w].1) by {
        if w != o && r[w].0 <= j < r[w].1 {
            if w < o { lemma_ranges_order(r, n, w, o); } else { lemma_ranges_order(r, n, o, w); }
        }
    }
}

/// `owner_from` finds a range holding `j`.
proof fn lemma_owner_holds(r: Seq<(int, int)>, n: int, j: int, w0: int) -> (o: int)
    requires ranges_cover(r, n), 0 <= w0 < r.len(), r[w0].0 <= j < n,
    ensures o == owner_from(r, j, w0), w0 <= o < r.len(), r[o].0 <= j < r[o].1,
    decreases r.len() - w0,
{
    if w0 >= r.len() - 1 {
        assert(r[w0].1 == n);
        w0
    } else if j < r[w0].1 {
        w0
    } else {
        assert(r[w0].1 == r[w0 + 1].0);
        lemma_owner_holds(r, n, j, w0 + 1)
    }
}

/// Run the tasks: on the calling thread when there is one, else one thread each.
pub fn run_tasks<T: WorkerTask>(tasks: Vec<T>, dispatch: &mut Dispatch) -> (r: Result<Vec<T::Output>, WorkerFailure>)
    requires 1 <= tasks@.len() <= MAX_WORKERS, forall|i: int| 0 <= i < tasks@.len() ==> #[trigger] tasks@[i].pre(),
    ensures r matches Ok(outs) ==> outs@.len() == tasks@.len() && forall|i: int| 0 <= i < tasks@.len() ==> #[trigger] tasks@[i].post(outs@[i]),
{
    if tasks.len() == 1 {
        let ghost specs = tasks@;
        let mut tasks = tasks;
        let task = tasks.pop().unwrap();
        assert(task == specs[0]);
        let out = task.run();
        let mut v: Vec<T::Output> = Vec::new();
        v.push(out);
        Ok(v)
    } else {
        fork_join(dispatch, tasks)
    }
}

} // verus!
