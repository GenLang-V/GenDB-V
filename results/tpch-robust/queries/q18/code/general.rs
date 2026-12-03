//! The order-independent second stage: hash-partition the lineitem `(l_orderkey, l_quantity)` rows and the orders
//! `(o_orderkey, row)` rows by key into `nt` groups of `nq` partitions (`common::scatter`: a counting pass, a layout,
//! a scatter pass, each over `nw` row ranges in parallel), then one aggregate-join task per group (`aggjoin`).
//! Every pass is linear in the rows; no row order, key range or key density is assumed. Memory: one key and one
//! value per lineitem row and one key and one row number per orders row (allocated zeroed, touched by the tasks).
use vstd::prelude::*;
use crate::spec::ast::Literal;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS, WorkerTask, fork_join};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::agent::tables::*;
use crate::agent::subquery::*;
use crate::agent::common::hashing::*;
use crate::agent::common::keysum::*;
use crate::agent::common::keydir::*;
use crate::agent::common::scatter::*;
use crate::agent::common::runscatter::*;
use crate::agent::topk::*;
use crate::agent::cands::*;
use crate::agent::probe::{ocols_ok, StageOut, stage_post, collect_tops};
use crate::agent::aggjoin::*;
use crate::agent::split::*;

verus! {

/// Orders rows per partition aimed at (the aggregate-join arrays of one partition then fit the L2 cache).
pub const PART_ROWS: usize = 8192;

/// Most partitions per group.
pub const MAX_SUB: u64 = 65536;

/// A table of `nt` rows of `nq` zeros.
fn zero_table(nt: u64, nq: u64) -> (c: Vec<Vec<usize>>)
    requires parts_ok(nt, nq),
    ensures table_shape(c@, nt, nq), forall|t: int, q: int| 0 <= t < nt && 0 <= q < nq ==> #[trigger] c@[t]@[q] == 0,
{
    let mut c: Vec<Vec<usize>> = Vec::new();
    let mut t: u64 = 0;
    while t < nt
        invariant
            t <= nt, parts_ok(nt, nq), c@.len() == t,
            forall|u: int| 0 <= u < t ==> (#[trigger] c@[u])@.len() == nq,
            forall|u: int, q: int| 0 <= u < t && 0 <= q < nq ==> #[trigger] c@[u]@[q] == 0,
        decreases nt - t,
    {
        let row = vec![0usize; nq as usize];
        let ghost before = c@;
        c.push(row);
        proof {
            assert forall|u: int| 0 <= u < t + 1 implies (#[trigger] c@[u])@.len() == nq by {
                if u < t { assert(c@[u] == before[u]); }
            }
            assert forall|u: int, q: int| 0 <= u < t + 1 && 0 <= q < nq implies #[trigger] c@[u]@[q] == 0 by {
                if u < t { assert(c@[u] == before[u]); }
            }
        }
        t = t + 1;
    }
    c
}

/// A copy of a table of vectors.
fn copy_table(c: &Vec<Vec<usize>>) -> (d: Vec<Vec<usize>>)
    ensures d@.len() == c@.len(), forall|t: int| 0 <= t < c@.len() ==> (#[trigger] d@[t])@ == c@[t]@,
{
    let n = c.len();
    let mut d: Vec<Vec<usize>> = Vec::with_capacity(n);
    let mut t: usize = 0;
    while t < n
        invariant n == c@.len(), t <= n, d@.len() == t, forall|u: int| 0 <= u < t ==> (#[trigger] d@[u])@ == c@[u]@,
        decreases n - t,
    {
        let row = copy_usizes(&c[t]);
        let ghost before = d@;
        d.push(row);
        proof {
            assert forall|u: int| 0 <= u < t + 1 implies (#[trigger] d@[u])@ == c@[u]@ by {
                if u < t { assert(d@[u] == before[u]); }
            }
        }
        t = t + 1;
    }
    d
}

/// Zeroed vectors of the given lengths (lazily zeroed memory where the allocator provides it).
fn zero_vecs_i64(lens: &Vec<usize>) -> (v: Vec<Vec<i64>>)
    ensures
        v@.len() == lens@.len(),
        forall|t: int| 0 <= t < lens@.len() ==> (#[trigger] v@[t])@.len() == lens@[t],
        forall|t: int, e: int| 0 <= t < lens@.len() && 0 <= e < v@[t]@.len() ==> #[trigger] v@[t]@[e] == 0,
{
    let n = lens.len();
    let mut v: Vec<Vec<i64>> = Vec::with_capacity(n);
    let mut t: usize = 0;
    while t < n
        invariant
            n == lens@.len(), t <= n, v@.len() == t,
            forall|u: int| 0 <= u < t ==> (#[trigger] v@[u])@.len() == lens@[u],
            forall|u: int, e: int| 0 <= u < t && 0 <= e < v@[u]@.len() ==> #[trigger] v@[u]@[e] == 0,
        decreases n - t,
    {
        let row: Vec<i64> = vec![0i64; lens[t]];
        let ghost before = v@;
        v.push(row);
        proof {
            assert forall|u: int| 0 <= u < t + 1 implies (#[trigger] v@[u])@.len() == lens@[u] by {
                if u < t { assert(v@[u] == before[u]); }
            }
            assert forall|u: int, e: int| 0 <= u < t + 1 && 0 <= e < v@[u]@.len() implies #[trigger] v@[u]@[e] == 0 by {
                if u < t { assert(v@[u] == before[u]); }
            }
        }
        t = t + 1;
    }
    v
}

fn zero_vecs_usize(lens: &Vec<usize>) -> (v: Vec<Vec<usize>>)
    ensures
        v@.len() == lens@.len(),
        forall|t: int| 0 <= t < lens@.len() ==> (#[trigger] v@[t])@.len() == lens@[t],
{
    let n = lens.len();
    let mut v: Vec<Vec<usize>> = Vec::with_capacity(n);
    let mut t: usize = 0;
    while t < n
        invariant n == lens@.len(), t <= n, v@.len() == t, forall|u: int| 0 <= u < t ==> (#[trigger] v@[u])@.len() == lens@[u],
        decreases n - t,
    {
        let row: Vec<usize> = vec![0usize; lens[t]];
        let ghost before = v@;
        v.push(row);
        proof {
            assert forall|u: int| 0 <= u < t + 1 implies (#[trigger] v@[u])@.len() == lens@[u] by {
                if u < t { assert(v@[u] == before[u]); }
            }
        }
        t = t + 1;
    }
    v
}

/// Room for a group's largest partition: at least the orders rows of every partition summed over the workers.
fn group_cap(ocnt: &Vec<Vec<usize>>, nq: u64, Ghost(or_): Ghost<Seq<(int, int)>>, Ghost(n): Ghost<int>) -> (cap: usize)
    requires
        parts_ok(1, nq), ranges_cover(or_, n), n <= usize::MAX, ocnt@.len() == or_.len(),
        forall|w: int| 0 <= w < or_.len() ==> (#[trigger] ocnt@[w])@.len() == nq,
        forall|w: int, q: int| 0 <= w < or_.len() && 0 <= q < nq ==> (#[trigger] ocnt@[w]@[q]) as int <= or_[w].1 - or_[w].0,
    ensures forall|q: int| 0 <= q < nq ==> #[trigger] wsum(tview(ocnt@), q, or_.len() as int) <= cap,
{
    let nw = ocnt.len();
    let nqu = nq as usize;
    proof { lemma_tview(ocnt@); }
    let mut cap: usize = 0;
    let mut q: usize = 0;
    while q < nqu
        invariant
            nqu as int == nq as int, q <= nqu, nw == or_.len(), ocnt@.len() == nw, ranges_cover(or_, n), n <= usize::MAX,
            tview(ocnt@).len() == nw, forall|i: int| 0 <= i < nw ==> #[trigger] tview(ocnt@)[i] == ocnt@[i]@,
            forall|w: int| 0 <= w < nw ==> (#[trigger] ocnt@[w])@.len() == nq,
            forall|w: int, q2: int| 0 <= w < nw && 0 <= q2 < nq ==> (#[trigger] ocnt@[w]@[q2]) as int <= or_[w].1 - or_[w].0,
            forall|q2: int| 0 <= q2 < q ==> #[trigger] wsum(tview(ocnt@), q2, nw as int) <= cap,
        decreases nqu - q,
    {
        let mut s: usize = 0;
        let mut w: usize = 0;
        proof {
            assert forall|u: int| 0 <= u < nw implies (#[trigger] tview(ocnt@)[u][q as int]) as int <= or_[u].1 - or_[u].0 by {
                assert(tview(ocnt@)[u] == ocnt@[u]@);
            }
        }
        while w < nw
            invariant
                w <= nw, q < nqu, nqu as int == nq as int, nw == or_.len(), ocnt@.len() == nw, ranges_cover(or_, n), n <= usize::MAX,
                forall|i: int| 0 <= i < nw ==> #[trigger] tview(ocnt@)[i] == ocnt@[i]@,
                forall|w2: int| 0 <= w2 < nw ==> (#[trigger] ocnt@[w2])@.len() == nq,
                forall|u: int| 0 <= u < nw ==> (#[trigger] tview(ocnt@)[u][q as int]) as int <= or_[u].1 - or_[u].0,
                s as int == wsum(tview(ocnt@), q as int, w as int),
            decreases nw - w,
        {
            proof {
                lemma_wsum_bound(tview(ocnt@), q as int, or_, n, w as int + 1);
                lemma_range_bounds(or_, n, w as int);
                assert(tview(ocnt@)[w as int] == ocnt@[w as int]@);
            }
            s = s + ocnt[w][q];
            w = w + 1;
        }
        if s > cap {
            cap = s;
        }
        q = q + 1;
    }
    cap
}

/// The counts of every worker range: `out[w][t][q]` rows of range `w` in partition `(t, q)`.
pub open spec fn counts_ok(keys: Seq<i64>, rs: Seq<(int, int)>, nt: u64, nq: u64, c: Seq<Vec<Vec<usize>>>) -> bool {
    &&& c.len() == rs.len()
    &&& forall|w: int| 0 <= w < rs.len() ==> table_shape((#[trigger] c[w])@, nt, nq)
    &&& forall|w: int, t: int, q: int| 0 <= w < rs.len() && 0 <= t < nt && 0 <= q < nq ==>
            #[trigger] c[w]@[t]@[q] as int == pcount(keys, nt, nq, t, q, rs[w].0, rs[w].1)
}

/// The run counts of every worker range: `out[w][t][q]` pairs of range `w` in partition `(t, q)`.
pub open spec fn rcounts_ok(keys: Seq<i64>, rs: Seq<(int, int)>, nt: u64, nq: u64, c: Seq<Vec<Vec<usize>>>) -> bool {
    &&& c.len() == rs.len()
    &&& forall|w: int| 0 <= w < rs.len() ==> table_shape((#[trigger] c[w])@, nt, nq)
    &&& forall|w: int, t: int, q: int| 0 <= w < rs.len() && 0 <= t < nt && 0 <= q < nq ==>
            #[trigger] c[w]@[t]@[q] as int == rcount(keys, rs[w].0, rs[w].1, nt, nq, t, q, rs[w].1)
}

/// Count the pairs (runs) of every partition in every range.
fn count_runs_all(keys: &'static [i64], ranges: &Vec<(usize, usize)>, nt: u64, nq: u64, dispatch: &mut Dispatch)
    -> (r: Result<Vec<Vec<Vec<usize>>>, WorkerFailure>)
    requires
        parts_ok(nt, nq), 1 <= ranges@.len() <= MAX_WORKERS, ranges_cover(ranges_view(ranges@), keys@.len() as int),
    ensures r matches Ok(c) ==> rcounts_ok(keys@, ranges_view(ranges@), nt, nq, c@),
{
    let nw = ranges.len();
    let ghost rs = ranges_view(ranges@);
    let mut tasks: Vec<RunCountTask> = Vec::new();
    let mut w: usize = 0;
    while w < nw
        invariant
            w <= nw, nw == ranges@.len(), nw <= MAX_WORKERS, rs == ranges_view(ranges@), ranges_cover(rs, keys@.len() as int),
            parts_ok(nt, nq), tasks@.len() == w,
            forall|u: int| 0 <= u < w ==> rcount_pre(#[trigger] tasks@[u]) && tasks@[u].keys == keys && tasks@[u].lo as int == rs[u].0
                && tasks@[u].hi as int == rs[u].1 && tasks@[u].nt == nt && tasks@[u].nq == nq,
        decreases nw - w,
    {
        let (lo, hi) = ranges[w];
        proof { lemma_range_bounds(rs, keys@.len() as int, w as int); }
        tasks.push(RunCountTask { keys, lo, hi, nt, nq, counts: zero_table(nt, nq) });
        w = w + 1;
    }
    let ghost specs = tasks@;
    let outs = run_tasks(tasks, dispatch)?;
    proof {
        assert forall|u: int| 0 <= u < rs.len() implies table_shape((#[trigger] outs@[u])@, nt, nq) by {
            assert(specs[u].post(outs@[u]));
        }
        assert forall|u: int, t: int, q: int| 0 <= u < rs.len() && 0 <= t < nt && 0 <= q < nq implies
            #[trigger] outs@[u]@[t]@[q] as int == rcount(keys@, rs[u].0, rs[u].1, nt, nq, t, q, rs[u].1) by {
            assert(specs[u].post(outs@[u]));
        }
    }
    Ok(outs)
}

/// Count the rows of every partition in every range.
fn count_all(keys: &'static [i64], ranges: &Vec<(usize, usize)>, nt: u64, nq: u64, dispatch: &mut Dispatch)
    -> (r: Result<Vec<Vec<Vec<usize>>>, WorkerFailure>)
    requires
        parts_ok(nt, nq), 1 <= ranges@.len() <= MAX_WORKERS, ranges_cover(ranges_view(ranges@), keys@.len() as int),
    ensures r matches Ok(c) ==> counts_ok(keys@, ranges_view(ranges@), nt, nq, c@),
{
    let nw = ranges.len();
    let ghost rs = ranges_view(ranges@);
    let mut tasks: Vec<CountTask> = Vec::new();
    let mut w: usize = 0;
    while w < nw
        invariant
            w <= nw, nw == ranges@.len(), nw <= MAX_WORKERS, rs == ranges_view(ranges@), ranges_cover(rs, keys@.len() as int),
            parts_ok(nt, nq), tasks@.len() == w,
            forall|u: int| 0 <= u < w ==> count_pre(#[trigger] tasks@[u]) && tasks@[u].keys == keys && tasks@[u].lo as int == rs[u].0
                && tasks@[u].hi as int == rs[u].1 && tasks@[u].nt == nt && tasks@[u].nq == nq,
        decreases nw - w,
    {
        let (lo, hi) = ranges[w];
        proof { lemma_range_bounds(rs, keys@.len() as int, w as int); }
        tasks.push(CountTask { keys, lo, hi, nt, nq, counts: zero_table(nt, nq) });
        w = w + 1;
    }
    let ghost specs = tasks@;
    let outs = run_tasks(tasks, dispatch)?;
    proof {
        assert forall|u: int| 0 <= u < rs.len() implies table_shape((#[trigger] outs@[u])@, nt, nq) by {
            assert(specs[u].post(outs@[u]));
        }
        assert forall|u: int, t: int, q: int| 0 <= u < rs.len() && 0 <= t < nt && 0 <= q < nq implies
            #[trigger] outs@[u]@[t]@[q] as int == pcount(keys@, nt, nq, t, q, rs[u].0, rs[u].1) by {
            assert(specs[u].post(outs@[u]));
        }
    }
    Ok(outs)
}

/// The lineitem pairs of every worker range, per group: keys `k[w][t]`, values `v[w][t]`, and partition starts
/// `st[w][t][q]`, with the counts `c`.
pub open spec fn pairs_all_ok(sv: StoresView, rs: Seq<(int, int)>, nt: u64, nq: u64, c: Seq<Vec<Vec<usize>>>,
    k: Seq<Vec<Vec<i64>>>, v: Seq<Vec<Vec<i64>>>, st: Seq<Vec<Vec<usize>>>) -> bool
{
    &&& k.len() == rs.len() && v.len() == rs.len() && st.len() == rs.len()
    &&& forall|w: int| 0 <= w < rs.len() ==> (#[trigger] k[w])@.len() == nt
    &&& forall|w: int| 0 <= w < rs.len() ==> (#[trigger] v[w])@.len() == nt
    &&& forall|w: int| 0 <= w < rs.len() ==> table_shape((#[trigger] st[w])@, nt, nq)
    &&& forall|w: int| 0 <= w < rs.len() ==> pairs_within((#[trigger] v[w])@)
    &&& forall|w: int, t: int| 0 <= w < rs.len() && 0 <= t < nt ==> (#[trigger] k[w]@[t])@.len() == v[w]@[t]@.len()
    &&& forall|w: int| 0 <= w < rs.len() ==> layout_ok(tview((#[trigger] st[w])@), tview(c[w]@), lens_of(k[w]@), nt, nq)
    &&& forall|w: int, t: int, q: int| 0 <= w < rs.len() && 0 <= t < nt && 0 <= q < nq ==>
            #[trigger] seg_sums(lk(sv), lq(sv), rs[w].0, rs[w].1, k[w]@[t]@, v[w]@[t]@, nt, nq, t, q,
                st[w]@[t]@[q] as int, st[w]@[t]@[q] + c[w]@[t]@[q])
}

/// Group `t`'s layout over worker `w`'s run counts is bounded by the range's rows.
proof fn lemma_group_bound_runs(keys: Seq<i64>, rs: Seq<(int, int)>, nt: u64, nq: u64, c: Seq<Vec<Vec<usize>>>, w: int)
    requires rcounts_ok(keys, rs, nt, nq, c), parts_ok(nt, nq), 0 <= w < rs.len(), rs[w].0 <= rs[w].1,
    ensures forall|t: int| 0 <= t < nt ==> #[trigger] sum_row(c[w]@[t]@, nq as int) <= rs[w].1 - rs[w].0,
{
    assert forall|t: int| 0 <= t < nt implies #[trigger] sum_row(c[w]@[t]@, nq as int) <= rs[w].1 - rs[w].0 by {
        assert(table_shape(c[w]@, nt, nq));
        lemma_sum_row_runs(c[w]@[t]@, keys, rs[w].0, rs[w].1, nt, nq, t, nq as int, rs[w].1);
        lemma_sumr_bound(keys, rs[w].0, rs[w].1, nt, nq, t, nq as int, rs[w].1);
    }
}

/// Group `t`'s layout over worker `w`'s counts is bounded by the range's rows.
proof fn lemma_group_bound(keys: Seq<i64>, rs: Seq<(int, int)>, nt: u64, nq: u64, c: Seq<Vec<Vec<usize>>>, w: int)
    requires counts_ok(keys, rs, nt, nq, c), parts_ok(nt, nq), 0 <= w < rs.len(), rs[w].0 <= rs[w].1,
    ensures forall|t: int| 0 <= t < nt ==> #[trigger] sum_row(c[w]@[t]@, nq as int) <= rs[w].1 - rs[w].0,
{
    assert forall|t: int| 0 <= t < nt implies #[trigger] sum_row(c[w]@[t]@, nq as int) <= rs[w].1 - rs[w].0 by {
        assert(table_shape(c[w]@, nt, nq));
        lemma_sum_row_counts(c[w]@[t]@, keys, nt, nq, t, nq as int, rs[w].0, rs[w].1);
        lemma_sumq_bound(keys, nt, nq, t, nq as int, rs[w].0, rs[w].1);
    }
}

/// Scatter the lineitem `(key, quantity)` rows of every range into their partitions.
fn scatter_pairs(lkey: &'static [i64], lqty: &'static [i128], ranges: &Vec<(usize, usize)>, counts: &Vec<Vec<Vec<usize>>>,
    nt: u64, nq: u64, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>)
    -> (r: Result<(Vec<Vec<Vec<i64>>>, Vec<Vec<Vec<i64>>>, Vec<Vec<Vec<usize>>>), WorkerFailure>)
    requires
        cols_facts(sv), lkey@ == lk(sv), lqty@ == lq(sv),
        parts_ok(nt, nq), 1 <= ranges@.len() <= MAX_WORKERS, ranges_cover(ranges_view(ranges@), n_l(sv)),
        rcounts_ok(lk(sv), ranges_view(ranges@), nt, nq, counts@),
    ensures r matches Ok(o) ==> pairs_all_ok(sv, ranges_view(ranges@), nt, nq, counts@, o.0@, o.1@, o.2@),
{
    let nw = ranges.len();
    let ghost rs = ranges_view(ranges@);
    let mut tasks: Vec<RunScatter> = Vec::new();
    let mut starts: Vec<Vec<Vec<usize>>> = Vec::new();
    let mut w: usize = 0;
    while w < nw
        invariant
            w <= nw, nw == ranges@.len(), nw <= MAX_WORKERS, rs == ranges_view(ranges@), ranges_cover(rs, n_l(sv)),
            cols_facts(sv), lkey@ == lk(sv), lqty@ == lq(sv), parts_ok(nt, nq),
            rcounts_ok(lk(sv), rs, nt, nq, counts@),
            tasks@.len() == w, starts@.len() == w,
            forall|u: int| 0 <= u < w ==> runs_pre(#[trigger] tasks@[u]) && tasks@[u].keys == lkey && tasks@[u].vals == lqty
                && tasks@[u].lo as int == rs[u].0 && tasks@[u].hi as int == rs[u].1 && tasks@[u].nt == nt && tasks@[u].nq == nq
                && tasks@[u].st@ == tview(starts@[u]@) && tasks@[u].cnt@ == tview(counts@[u]@)
                && table_shape(starts@[u]@, nt, nq),
        decreases nw - w,
    {
        let (lo, hi) = ranges[w];
        proof {
            lemma_range_bounds(rs, n_l(sv), w as int);
            lemma_group_bound_runs(lk(sv), rs, nt, nq, counts@, w as int);
        }
        let (st, lens) = lay_out(&counts[w], nt, nq, Ghost(hi - lo));
        let outk = zero_vecs_i64(&lens);
        let outv = zero_vecs_i64(&lens);
        let cursor = copy_table(&st);
        let ghost stv = tview(st@);
        proof {
            assert(tview(cursor@) =~= stv);
            assert(lens_of(outk@) =~= lens@.map_values(|x: usize| x as int));
            assert forall|t: int, e: int| 0 <= t < outv@.len() && 0 <= e < outv@[t]@.len() implies
                -run_limit() <= #[trigger] outv@[t]@[e] <= run_limit() by {}
            assert forall|j: int| lo <= j < hi implies -val_limit() <= #[trigger] lqty@[j] <= val_limit() by {
                assert(num15(lq(sv)[j]));
            }
            assert forall|t: int, q: int| 0 <= t < nt && 0 <= q < nq implies
                #[trigger] tview(counts@[w as int]@)[t][q] as int == rcount(lkey@, lo as int, hi as int, nt, nq, t, q, hi as int) by {
                assert(counts@[w as int]@[t]@[q] as int == rcount(lk(sv), rs[w as int].0, rs[w as int].1, nt, nq, t, q, rs[w as int].1));
            }
        }
        let task = RunScatter { keys: lkey, vals: lqty, lo, hi, nt, nq, cursor, outk, outv,
            st: Ghost(stv), cnt: Ghost(tview(counts@[w as int]@)) };
        let ghost before = tasks@;
        let ghost sbefore = starts@;
        tasks.push(task);
        starts.push(st);
        proof {
            assert forall|u: int| 0 <= u < w + 1 implies runs_pre(#[trigger] tasks@[u]) && tasks@[u].keys == lkey && tasks@[u].vals == lqty
                && tasks@[u].lo as int == rs[u].0 && tasks@[u].hi as int == rs[u].1 && tasks@[u].nt == nt && tasks@[u].nq == nq
                && tasks@[u].st@ == tview(starts@[u]@) && tasks@[u].cnt@ == tview(counts@[u]@)
                && table_shape(starts@[u]@, nt, nq) by {
                if u < w { assert(tasks@[u] == before[u] && starts@[u] == sbefore[u]); }
            }
        }
        w = w + 1;
    }
    let ghost specs = tasks@;
    let outs = run_tasks(tasks, dispatch)?;
    // the outputs in worker order
    let ghost outs0 = outs@;
    let mut outs = outs;
    let mut ks: Vec<Vec<Vec<i64>>> = Vec::new();
    let mut vs: Vec<Vec<Vec<i64>>> = Vec::new();
    while outs.len() > 0
        invariant
            outs@.len() + ks@.len() == nw, ks@.len() == vs@.len(), outs0.len() == nw,
            outs@ == outs0.subrange(0, outs@.len() as int),
            forall|j: int| 0 <= j < ks@.len() ==> #[trigger] ks@[j] == outs0[outs@.len() + j].outk
                && vs@[j] == outs0[outs@.len() + j].outv,
        decreases outs.len(),
    {
        let ghost kb = ks@;
        let ghost vb = vs@;
        let o = outs.pop().unwrap();
        ks.insert(0, o.outk);
        vs.insert(0, o.outv);
        proof {
            assert forall|j: int| 0 <= j < ks@.len() implies #[trigger] ks@[j] == outs0[outs@.len() + j].outk
                && vs@[j] == outs0[outs@.len() + j].outv by {
                if j > 0 { assert(ks@[j] == kb[j - 1] && vs@[j] == vb[j - 1]); }
            }
        }
    }
    proof {
        assert forall|w2: int| 0 <= w2 < rs.len() implies {
            &&& (#[trigger] ks@[w2])@.len() == nt && vs@[w2]@.len() == nt && table_shape(starts@[w2]@, nt, nq)
            &&& pairs_within(vs@[w2]@)
            &&& forall|t: int| 0 <= t < nt ==> (#[trigger] ks@[w2]@[t])@.len() == vs@[w2]@[t]@.len()
            &&& layout_ok(tview(starts@[w2]@), tview(counts@[w2]@), lens_of(ks@[w2]@), nt, nq)
        } by {
            let sp = specs[w2];
            let o = outs0[w2];
            assert(sp.post(o));
            assert(runs_post(sp, o));
            assert(runs_pre(sp));
            assert(ks@[w2] == o.outk && vs@[w2] == o.outv);
            assert(sp.st@ == tview(starts@[w2]@) && sp.cnt@ == tview(counts@[w2]@));
            assert(table_shape(starts@[w2]@, nt, nq));
            assert(lens_of(o.outk@) == lens_of(sp.outk@));
            assert(layout_ok(sp.st@, sp.cnt@, lens_of(sp.outk@), nt, nq));
        }
        {
            assert forall|w2: int| 0 <= w2 < rs.len() implies (#[trigger] vs@[w2])@.len() == nt by { assert(ks@[w2]@.len() == nt); }
            assert forall|w2: int| 0 <= w2 < rs.len() implies table_shape((#[trigger] starts@[w2])@, nt, nq) by { assert(ks@[w2]@.len() == nt); }
            assert forall|w2: int| 0 <= w2 < rs.len() implies pairs_within((#[trigger] vs@[w2])@) by { assert(ks@[w2]@.len() == nt); }
            assert forall|w2: int, t: int| 0 <= w2 < rs.len() && 0 <= t < nt implies (#[trigger] ks@[w2]@[t])@.len() == vs@[w2]@[t]@.len() by {
                assert(ks@[w2]@.len() == nt);
            }
            assert forall|w2: int| 0 <= w2 < rs.len() implies layout_ok(tview((#[trigger] starts@[w2])@), tview(counts@[w2]@), lens_of(ks@[w2]@), nt, nq) by {
                assert(ks@[w2]@.len() == nt);
            }
        }
        assert forall|w2: int, t: int, q: int| 0 <= w2 < rs.len() && 0 <= t < nt && 0 <= q < nq implies
            #[trigger] seg_sums(lk(sv), lq(sv), rs[w2].0, rs[w2].1, ks@[w2]@[t]@, vs@[w2]@[t]@, nt, nq, t, q,
                starts@[w2]@[t]@[q] as int, starts@[w2]@[t]@[q] + counts@[w2]@[t]@[q]) by {
            assert(specs[w2].post(outs0[w2]));
            assert(tview(starts@[w2]@)[t][q] == starts@[w2]@[t]@[q]);
            assert(tview(counts@[w2]@)[t][q] == counts@[w2]@[t]@[q]);
        }
    }
    Ok((ks, vs, starts))
}

/// The orders rows of every worker range, per group: keys `k[w][t]`, rows `r[w][t]`, starts `st[w][t][q]`.
pub open spec fn rows_all_ok(sv: StoresView, rs: Seq<(int, int)>, nt: u64, nq: u64, c: Seq<Vec<Vec<usize>>>,
    k: Seq<Vec<Vec<i64>>>, r: Seq<Vec<Vec<usize>>>, st: Seq<Vec<Vec<usize>>>) -> bool
{
    &&& k.len() == rs.len() && r.len() == rs.len() && st.len() == rs.len()
    &&& forall|w: int| 0 <= w < rs.len() ==> (#[trigger] k[w])@.len() == nt
    &&& forall|w: int| 0 <= w < rs.len() ==> (#[trigger] r[w])@.len() == nt
    &&& forall|w: int| 0 <= w < rs.len() ==> table_shape((#[trigger] st[w])@, nt, nq)
    &&& forall|w: int, t: int| 0 <= w < rs.len() && 0 <= t < nt ==> (#[trigger] k[w]@[t])@.len() == r[w]@[t]@.len()
    &&& forall|w: int| 0 <= w < rs.len() ==> layout_ok(tview((#[trigger] st[w])@), tview(c[w]@), lens_of(k[w]@), nt, nq)
    &&& forall|w: int, t: int, q: int| 0 <= w < rs.len() && 0 <= t < nt && 0 <= q < nq ==>
            #[trigger] seg_rows(ok(sv), rs[w].0, rs[w].1, k[w]@[t]@, r[w]@[t]@, nt, nq, t, q,
                st[w]@[t]@[q] as int, st[w]@[t]@[q] + c[w]@[t]@[q])
}

/// Scatter the orders `(key, row)` rows of every range into their partitions.
fn scatter_rows(okey: &'static [i64], ranges: &Vec<(usize, usize)>, counts: &Vec<Vec<Vec<usize>>>,
    nt: u64, nq: u64, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>)
    -> (r: Result<(Vec<Vec<Vec<i64>>>, Vec<Vec<Vec<usize>>>, Vec<Vec<Vec<usize>>>), WorkerFailure>)
    requires
        cols_facts(sv), okey@ == ok(sv),
        parts_ok(nt, nq), 1 <= ranges@.len() <= MAX_WORKERS, ranges_cover(ranges_view(ranges@), n_o(sv)),
        counts_ok(ok(sv), ranges_view(ranges@), nt, nq, counts@),
    ensures r matches Ok(o) ==> rows_all_ok(sv, ranges_view(ranges@), nt, nq, counts@, o.0@, o.1@, o.2@),
{
    let nw = ranges.len();
    let ghost rs = ranges_view(ranges@);
    let mut tasks: Vec<RowScatter> = Vec::new();
    let mut starts: Vec<Vec<Vec<usize>>> = Vec::new();
    let mut w: usize = 0;
    while w < nw
        invariant
            w <= nw, nw == ranges@.len(), nw <= MAX_WORKERS, rs == ranges_view(ranges@), ranges_cover(rs, n_o(sv)),
            cols_facts(sv), okey@ == ok(sv), parts_ok(nt, nq),
            counts_ok(ok(sv), rs, nt, nq, counts@),
            tasks@.len() == w, starts@.len() == w,
            forall|u: int| 0 <= u < w ==> rows_pre(#[trigger] tasks@[u]) && tasks@[u].keys == okey
                && tasks@[u].lo as int == rs[u].0 && tasks@[u].hi as int == rs[u].1 && tasks@[u].nt == nt && tasks@[u].nq == nq
                && tasks@[u].st@ == tview(starts@[u]@) && tasks@[u].cnt@ == tview(counts@[u]@)
                && table_shape(starts@[u]@, nt, nq),
        decreases nw - w,
    {
        let (lo, hi) = ranges[w];
        proof {
            lemma_range_bounds(rs, n_o(sv), w as int);
            lemma_group_bound(ok(sv), rs, nt, nq, counts@, w as int);
        }
        let (st, lens) = lay_out(&counts[w], nt, nq, Ghost(hi - lo));
        let outk = zero_vecs_i64(&lens);
        let outr = zero_vecs_usize(&lens);
        let cursor = copy_table(&st);
        let ghost stv = tview(st@);
        proof {
            assert(tview(cursor@) =~= stv);
            assert(lens_of(outk@) =~= lens@.map_values(|x: usize| x as int));
            assert forall|t: int, q: int| 0 <= t < nt && 0 <= q < nq implies
                #[trigger] tview(counts@[w as int]@)[t][q] as int == pcount(okey@, nt, nq, t, q, lo as int, hi as int) by {
                assert(counts@[w as int]@[t]@[q] as int == pcount(ok(sv), nt, nq, t, q, rs[w as int].0, rs[w as int].1));
            }
        }
        let task = RowScatter { keys: okey, lo, hi, nt, nq, cursor, outk, outr,
            st: Ghost(stv), cnt: Ghost(tview(counts@[w as int]@)) };
        let ghost before = tasks@;
        let ghost sbefore = starts@;
        tasks.push(task);
        starts.push(st);
        proof {
            assert forall|u: int| 0 <= u < w + 1 implies rows_pre(#[trigger] tasks@[u]) && tasks@[u].keys == okey
                && tasks@[u].lo as int == rs[u].0 && tasks@[u].hi as int == rs[u].1 && tasks@[u].nt == nt && tasks@[u].nq == nq
                && tasks@[u].st@ == tview(starts@[u]@) && tasks@[u].cnt@ == tview(counts@[u]@)
                && table_shape(starts@[u]@, nt, nq) by {
                if u < w { assert(tasks@[u] == before[u] && starts@[u] == sbefore[u]); }
            }
        }
        w = w + 1;
    }
    let ghost specs = tasks@;
    let outs = run_tasks(tasks, dispatch)?;
    let ghost outs0 = outs@;
    let mut outs = outs;
    let mut ks: Vec<Vec<Vec<i64>>> = Vec::new();
    let mut rws: Vec<Vec<Vec<usize>>> = Vec::new();
    while outs.len() > 0
        invariant
            outs@.len() + ks@.len() == nw, ks@.len() == rws@.len(), outs0.len() == nw,
            outs@ == outs0.subrange(0, outs@.len() as int),
            forall|j: int| 0 <= j < ks@.len() ==> #[trigger] ks@[j] == outs0[outs@.len() + j].outk
                && rws@[j] == outs0[outs@.len() + j].outr,
        decreases outs.len(),
    {
        let ghost kb = ks@;
        let ghost rb = rws@;
        let o = outs.pop().unwrap();
        ks.insert(0, o.outk);
        rws.insert(0, o.outr);
        proof {
            assert forall|j: int| 0 <= j < ks@.len() implies #[trigger] ks@[j] == outs0[outs@.len() + j].outk
                && rws@[j] == outs0[outs@.len() + j].outr by {
                if j > 0 { assert(ks@[j] == kb[j - 1] && rws@[j] == rb[j - 1]); }
            }
        }
    }
    proof {
        assert forall|w2: int| 0 <= w2 < rs.len() implies {
            &&& (#[trigger] ks@[w2])@.len() == nt && rws@[w2]@.len() == nt && table_shape(starts@[w2]@, nt, nq)
            &&& forall|t: int| 0 <= t < nt ==> (#[trigger] ks@[w2]@[t])@.len() == rws@[w2]@[t]@.len()
            &&& layout_ok(tview(starts@[w2]@), tview(counts@[w2]@), lens_of(ks@[w2]@), nt, nq)
        } by {
            let sp = specs[w2];
            let o = outs0[w2];
            assert(sp.post(o));
            assert(rows_post(sp, o));
            assert(rows_pre(sp));
            assert(ks@[w2] == o.outk && rws@[w2] == o.outr);
            assert(sp.st@ == tview(starts@[w2]@) && sp.cnt@ == tview(counts@[w2]@));
            assert(table_shape(starts@[w2]@, nt, nq));
            assert(lens_of(o.outk@) == lens_of(sp.outk@));
            assert(layout_ok(sp.st@, sp.cnt@, lens_of(sp.outk@), nt, nq));
        }
        {
            assert forall|w2: int| 0 <= w2 < rs.len() implies (#[trigger] rws@[w2])@.len() == nt by { assert(ks@[w2]@.len() == nt); }
            assert forall|w2: int| 0 <= w2 < rs.len() implies table_shape((#[trigger] starts@[w2])@, nt, nq) by { assert(ks@[w2]@.len() == nt); }
            assert forall|w2: int, t: int| 0 <= w2 < rs.len() && 0 <= t < nt implies (#[trigger] ks@[w2]@[t])@.len() == rws@[w2]@[t]@.len() by {
                assert(ks@[w2]@.len() == nt);
            }
            assert forall|w2: int| 0 <= w2 < rs.len() implies layout_ok(tview((#[trigger] starts@[w2])@), tview(counts@[w2]@), lens_of(ks@[w2]@), nt, nq) by {
                assert(ks@[w2]@.len() == nt);
            }
        }
        assert forall|w2: int, t: int, q: int| 0 <= w2 < rs.len() && 0 <= t < nt && 0 <= q < nq implies
            #[trigger] seg_rows(ok(sv), rs[w2].0, rs[w2].1, ks@[w2]@[t]@, rws@[w2]@[t]@, nt, nq, t, q,
                starts@[w2]@[t]@[q] as int, starts@[w2]@[t]@[q] + counts@[w2]@[t]@[q]) by {
            assert(specs[w2].post(outs0[w2]));
            assert(tview(starts@[w2]@)[t][q] == starts@[w2]@[t]@[q]);
            assert(tview(counts@[w2]@)[t][q] == counts@[w2]@[t]@[q]);
        }
    }
    Ok((ks, rws, starts))
}

/// `wsum` over a cover's ranges is bounded by the rows before the range it stops at.
proof fn lemma_wsum_bound(c: Seq<Seq<usize>>, q: int, rs: Seq<(int, int)>, n: int, w: int)
    requires
        ranges_cover(rs, n), 0 <= w <= rs.len(), c.len() == rs.len(),
        forall|u: int| 0 <= u < rs.len() ==> (#[trigger] c[u][q]) as int <= rs[u].1 - rs[u].0,
    ensures wsum(c, q, w) <= (if w < rs.len() { rs[w].0 } else { n }),
    decreases w,
{
    if w > 0 {
        lemma_wsum_bound(c, q, rs, n, w - 1);
        if w < rs.len() { assert(rs[w - 1].1 == rs[w].0); }
    }
}

/// Column `t` of a table of tables: `out[w] = c[w][t]` (copies).
fn column_of(c: &Vec<Vec<Vec<usize>>>, t: usize) -> (out: Vec<Vec<usize>>)
    requires forall|w: int| 0 <= w < c@.len() ==> t < (#[trigger] c@[w])@.len(),
    ensures out@.len() == c@.len(), forall|w: int| 0 <= w < c@.len() ==> (#[trigger] out@[w])@ == c@[w]@[t as int]@,
{
    let n = c.len();
    let mut out: Vec<Vec<usize>> = Vec::with_capacity(n);
    let mut w: usize = 0;
    while w < n
        invariant n == c@.len(), w <= n, out@.len() == w,
            forall|u: int| 0 <= u < c@.len() ==> t < (#[trigger] c@[u])@.len(),
            forall|u: int| 0 <= u < w ==> (#[trigger] out@[u])@ == c@[u]@[t as int]@,
        decreases n - w,
    {
        let row = copy_usizes(&c[w][t]);
        let ghost before = out@;
        out.push(row);
        proof {
            assert forall|u: int| 0 <= u < w + 1 implies (#[trigger] out@[u])@ == c@[u]@[t as int]@ by {
                if u < w { assert(out@[u] == before[u]); }
            }
        }
        w = w + 1;
    }
    out
}

/// Move column `t` out of a table of vectors: `out[w] = c[w][t]`, leaving the other columns.
fn take_column<T>(c: &mut Vec<Vec<Vec<T>>>, t: usize) -> (out: Vec<Vec<T>>)
    requires forall|w: int| 0 <= w < old(c)@.len() ==> t < (#[trigger] old(c)@[w])@.len(),
    ensures
        out@.len() == old(c)@.len(), final(c)@.len() == old(c)@.len(),
        forall|w: int| 0 <= w < old(c)@.len() ==> (#[trigger] out@[w]) == old(c)@[w]@[t as int],
        forall|w: int| 0 <= w < old(c)@.len() ==> (#[trigger] final(c)@[w])@.len() == old(c)@[w]@.len(),
        forall|w: int, u: int| 0 <= w < old(c)@.len() && 0 <= u < old(c)@[w]@.len() && u != t ==>
            #[trigger] final(c)@[w]@[u] == old(c)@[w]@[u],
{
    let n = c.len();
    let mut out: Vec<Vec<T>> = Vec::with_capacity(n);
    let mut w: usize = 0;
    while w < n
        invariant
            n == c@.len(), n == old(c)@.len(), w <= n, out@.len() == w,
            forall|u: int| 0 <= u < old(c)@.len() ==> t < (#[trigger] old(c)@[u])@.len(),
            forall|u: int| 0 <= u < w ==> (#[trigger] out@[u]) == old(c)@[u]@[t as int],
            forall|u: int| 0 <= u < n ==> (#[trigger] c@[u])@.len() == old(c)@[u]@.len(),
            forall|u: int| w <= u < n ==> #[trigger] c@[u] == old(c)@[u],
            forall|u: int, x: int| 0 <= u < n && 0 <= x < old(c)@[u]@.len() && x != t ==> #[trigger] c@[u]@[x] == old(c)@[u]@[x],
        decreases n - w,
    {
        let ghost c0 = c@;
        let v = take_at(&mut c[w], t);
        let ghost before = out@;
        out.push(v);
        proof {
            assert forall|u: int| 0 <= u < w + 1 implies (#[trigger] out@[u]) == old(c)@[u]@[t as int] by {
                if u < w { assert(out@[u] == before[u]); }
            }
            assert forall|u: int| 0 <= u < n implies (#[trigger] c@[u])@.len() == old(c)@[u]@.len() by {
                if u != w { assert(c@[u] == c0[u]); }
            }
            assert forall|u: int| w + 1 <= u < n implies #[trigger] c@[u] == old(c)@[u] by {
                assert(c@[u] == c0[u]);
            }
            assert forall|u: int, x: int| 0 <= u < n && 0 <= x < old(c)@[u]@.len() && x != t implies #[trigger] c@[u]@[x] == old(c)@[u]@[x] by {
                if u != w { assert(c@[u] == c0[u]); }
            }
        }
        w = w + 1;
    }
    out
}

/// Most partition hashes `general_stage` tries (each group count `nw, nw - 1, ..` has its own, `part_mul`).
pub const GROUP_TRIES: usize = 4;

/// The rows of each group in a count table `c[w][t][q]` (saturating sums over `w` and `q`).
fn group_loads(c: &Vec<Vec<Vec<usize>>>, nt: usize, loads: &mut Vec<usize>)
    requires old(loads)@.len() == nt,
    ensures final(loads)@.len() == nt,
{
    let mut w: usize = 0;
    while w < c.len()
        invariant loads@.len() == nt,
        decreases c.len() - w,
    {
        let mut t: usize = 0;
        while t < nt && t < c[w].len()
            invariant loads@.len() == nt, w < c@.len(),
            decreases nt - t,
        {
            let mut q: usize = 0;
            let row = &c[w][t];
            while q < row.len()
                invariant loads@.len() == nt, t < nt,
                decreases row@.len() - q,
            {
                let x = row[q];
                if loads[t] <= usize::MAX - x {
                    loads[t] = loads[t] + x;
                } else {
                    loads[t] = usize::MAX;
                }
                q = q + 1;
            }
            t = t + 1;
        }
        w = w + 1;
    }
}

/// Whether the groups are balanced: no group holds more than twice its share of the counted rows (plus 65536).
fn groups_balanced(lc: &Vec<Vec<Vec<usize>>>, oc: &Vec<Vec<Vec<usize>>>, nt: usize) -> (b: bool)
    requires 1 <= nt <= MAX_WORKERS,
{
    let mut loads: Vec<usize> = vec![0usize; nt];
    group_loads(lc, nt, &mut loads);
    group_loads(oc, nt, &mut loads);
    let mut total: usize = 0;
    let mut most: usize = 0;
    let mut t: usize = 0;
    while t < nt
        invariant loads@.len() == nt, t <= nt,
        decreases nt - t,
    {
        let x = loads[t];
        total = if total <= usize::MAX - x { total + x } else { usize::MAX };
        if x > most {
            most = x;
        }
        t = t + 1;
    }
    let share = total / nt;
    let bound = if share <= (usize::MAX - 65536) / 2 { 2 * share + 65536 } else { usize::MAX };
    most <= bound
}

/// Whether the partitions are balanced: no partition `(t, q)` holds more than four times the average count of orders
/// rows plus 16384, so that every partition's directory stays about cache-sized (counts `c[w][t][q]`).
fn parts_balanced(c: &Vec<Vec<Vec<usize>>>, nt: usize, nq: usize) -> (b: bool)
{
    if nt == 0 || nq == 0 || nt >= 0x1_0000 || nq >= 0x1_0000 {
        return true;
    }
    assert(1 <= nt * nq <= 0xFFFF * 0xFFFF) by (nonlinear_arith) requires 1 <= nt <= 0xFFFF, 1 <= nq <= 0xFFFF;
    let cells = nt * nq;
    let mut sums: Vec<usize> = vec![0usize; cells];
    let mut total: usize = 0;
    let mut w: usize = 0;
    while w < c.len()
        invariant sums@.len() == cells, cells == nt * nq, nt <= 0x1_0000, nq <= 0x1_0000, cells >= 1,
        decreases c.len() - w,
    {
        let mut t: usize = 0;
        while t < nt && t < c[w].len()
            invariant sums@.len() == cells, cells == nt * nq, w < c@.len(), nt <= 0x1_0000, nq <= 0x1_0000,
            decreases nt - t,
        {
            let row = &c[w][t];
            let mut q: usize = 0;
            while q < nq && q < row.len()
                invariant sums@.len() == cells, cells == nt * nq, t < nt, nt <= 0x1_0000, nq <= 0x1_0000,
                decreases nq - q,
            {
                assert(t * nq + q < nt * nq) by (nonlinear_arith) requires t < nt, q < nq;
                let i = t * nq + q;
                let x = row[q];
                sums[i] = if sums[i] <= usize::MAX - x { sums[i] + x } else { usize::MAX };
                total = if total <= usize::MAX - x { total + x } else { usize::MAX };
                q = q + 1;
            }
            t = t + 1;
        }
        w = w + 1;
    }
    let avg = total / cells;
    let bound = if avg <= (usize::MAX - 16384) / 4 { 4 * avg + 16384 } else { usize::MAX };
    let mut i: usize = 0;
    while i < cells
        invariant sums@.len() == cells,
        decreases cells - i,
    {
        if sums[i] > bound {
            return false;
        }
        i = i + 1;
    }
    true
}

/// The order-independent second stage (see the module header). The rows are partitioned into `nw` groups (one task
/// each) of `nq` partitions; when a key set crowds one group under this group count's hash (`part_mul`), or one
/// partition under this partition count's hash (`sub_mul`), the stage starts again with one group fewer and one
/// partition more per group, so under other hashes, up to `GROUP_TRIES` attempts.
pub fn general_stage(lkey: &'static [i64], lqty: &'static [i128], okey: &'static [i64], oprice: &'static [i128],
    odate: &'static [i32], thr: i128, workers: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (r: Result<StageRes, WorkerFailure>)
    requires
        lkey@ == lk(sv), lqty@ == lq(sv), ocols_ok(okey, oprice, odate, sv), thr as int == thr_of(ps),
        n_l(sv) <= usize::MAX, 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(s) ==> stage_res_ok(s, sv, ps),
{
    let nl = lkey.len();
    let no = okey.len();
    let mut nw = task_count(if nl > no { nl } else { no }, workers, MIN_SCAN_ROWS);
    let mut tries: usize = 1;
    loop
        invariant 1 <= nw <= MAX_WORKERS, 1 <= tries <= GROUP_TRIES,
            lkey@ == lk(sv), lqty@ == lq(sv), ocols_ok(okey, oprice, odate, sv), thr as int == thr_of(ps),
            n_l(sv) <= usize::MAX,
        decreases GROUP_TRIES - tries,
    {
        let last = tries >= GROUP_TRIES || nw == 1;
        match stage_with(lkey, lqty, okey, oprice, odate, thr, nw, tries - 1, !last, dispatch, Ghost(sv), Ghost(ps)) {
            Ok(Some(s)) => { return Ok(s); },
            Ok(None) => {},
            Err(e) => { return Err(e); },
        }
        nw = nw - 1;
        tries = tries + 1;
    }
}

/// The stage over `nw` groups; `None` (only when `check`) when the groups are not balanced.
fn stage_with(lkey: &'static [i64], lqty: &'static [i128], okey: &'static [i64], oprice: &'static [i128],
    odate: &'static [i32], thr: i128, nw: usize, attempt: usize, check: bool, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>,
    Ghost(ps): Ghost<Seq<Literal>>) -> (r: Result<Option<StageRes>, WorkerFailure>)
    requires
        lkey@ == lk(sv), lqty@ == lq(sv), ocols_ok(okey, oprice, odate, sv), thr as int == thr_of(ps),
        n_l(sv) <= usize::MAX, 1 <= nw <= MAX_WORKERS, attempt < GROUP_TRIES,
    ensures
        r matches Ok(Some(s)) ==> stage_res_ok(s, sv, ps),
        r matches Ok(None) ==> check,
{
    let nl = lkey.len();
    let no = okey.len();
    let lranges = split_ranges(nl, nw);
    let oranges = split_ranges(no, nw);
    let ghost lr = ranges_view(lranges@);
    let ghost or_ = ranges_view(oranges@);
    let nt = nw as u64;
    // partitions per group: about PART_ROWS orders rows each
    let per = no / (nw * PART_ROWS);
    let nq0: u64 = if per < 1 { 1 } else if (per as u64) < MAX_SUB { per as u64 + 1 } else { MAX_SUB };
    // each attempt another partition count, so another partition-in-group hash (`sub_mul`)
    let nq: u64 = if nq0 <= MAX_SUB - GROUP_TRIES as u64 { nq0 + attempt as u64 } else { nq0 - attempt as u64 };
    let lcounts = count_runs_all(lkey, &lranges, nt, nq, dispatch)?;
    let ocounts = count_all(okey, &oranges, nt, nq, dispatch)?;
    if check && !(groups_balanced(&lcounts, &ocounts, nw) && parts_balanced(&ocounts, nw, nq as usize)) {
        return Ok(None);
    }
    let (mut lks, mut lvs, lsts) = scatter_pairs(lkey, lqty, &lranges, &lcounts, nt, nq, dispatch, Ghost(sv))?;
    let (mut oks, mut ors, osts) = scatter_rows(okey, &oranges, &ocounts, nt, nq, dispatch, Ghost(sv))?;
    let ghost (lks0, lvs0, oks0, ors0) = (lks@, lvs@, oks@, ors@);
    let ghost owner = |j: int| grp_of(ok(sv)[j], nt);
    proof { assert forall|j: int| #[trigger] owner(j) == grp_of(ok(sv)[j], nt) by {} }
    let mut tasks: Vec<AggTask> = Vec::new();
    let mut t: usize = 0;
    while t < nw
        invariant
            t <= nw, nw <= MAX_WORKERS, nt == nw as u64, parts_ok(nt, nq),
            ocols_ok(okey, oprice, odate, sv), thr as int == thr_of(ps), n_l(sv) <= usize::MAX,
            lr == ranges_view(lranges@), or_ == ranges_view(oranges@), lranges@.len() == nw, oranges@.len() == nw,
            ranges_cover(lr, n_l(sv)), ranges_cover(or_, n_o(sv)),
            rcounts_ok(lk(sv), lr, nt, nq, lcounts@), counts_ok(ok(sv), or_, nt, nq, ocounts@),
            pairs_all_ok(sv, lr, nt, nq, lcounts@, lks0, lvs0, lsts@),
            rows_all_ok(sv, or_, nt, nq, ocounts@, oks0, ors0, osts@),
            lks@.len() == nw, lvs@.len() == nw, oks@.len() == nw, ors@.len() == nw,
            forall|w: int| 0 <= w < nw ==> (#[trigger] lks@[w])@.len() == nt,
            forall|w: int| 0 <= w < nw ==> (#[trigger] lvs@[w])@.len() == nt,
            forall|w: int| 0 <= w < nw ==> (#[trigger] oks@[w])@.len() == nt,
            forall|w: int| 0 <= w < nw ==> (#[trigger] ors@[w])@.len() == nt,
            forall|w: int, u: int| 0 <= w < nw && t <= u < nt ==> #[trigger] lks@[w]@[u] == lks0[w]@[u],
            forall|w: int, u: int| 0 <= w < nw && t <= u < nt ==> #[trigger] lvs@[w]@[u] == lvs0[w]@[u],
            forall|w: int, u: int| 0 <= w < nw && t <= u < nt ==> #[trigger] oks@[w]@[u] == oks0[w]@[u],
            forall|w: int, u: int| 0 <= w < nw && t <= u < nt ==> #[trigger] ors@[w]@[u] == ors0[w]@[u],
            no as int == n_o(sv),
            forall|j: int| #[trigger] owner(j) == grp_of(ok(sv)[j], nt),
            tasks@.len() == t,
            forall|u: int| 0 <= u < t ==> agg_pre(#[trigger] tasks@[u]) && tasks@[u].t == u && tasks@[u].sv@ == sv
                && tasks@[u].ps@ == ps && tasks@[u].owner@ == owner,
        decreases nw - t,
    {
        let lkk = take_column(&mut lks, t);
        let lvv = take_column(&mut lvs, t);
        let okk = take_column(&mut oks, t);
        let orr = take_column(&mut ors, t);
        let lst = column_of(&lsts, t);
        let lcnt = column_of(&lcounts, t);
        let ost = column_of(&osts, t);
        let ocnt = column_of(&ocounts, t);
        // room for the group's largest partition
        proof {
            assert forall|w: int| 0 <= w < nw implies (#[trigger] ocnt@[w])@.len() == nq by {
                assert(ocnt@[w]@ == ocounts@[w]@[t as int]@);
                assert(table_shape(ocounts@[w]@, nt, nq));
            }
            assert forall|w: int, q: int| 0 <= w < nw && 0 <= q < nq implies (#[trigger] ocnt@[w]@[q]) as int <= or_[w].1 - or_[w].0 by {
                assert(ocnt@[w]@ == ocounts@[w]@[t as int]@);
                lemma_range_bounds(or_, n_o(sv), w);
                lemma_pcount(ok(sv), nt, nq, t as int, q, or_[w].0, or_[w].1, or_[w].1);
            }
        }
        let cap = group_cap(&ocnt, nq, Ghost(or_), Ghost(n_o(sv)));
        let dk = vec![0i64; cap];
        let dr = vec![0usize; cap];
        let sums = vec![0i128; cap];
        let hit = vec![false; cap];
        let dir = KeyDir::new(cap);
        let task = AggTask { oprice, odate, thr, nt, nq, t, lkk, lvv, okk, orr, lst, lcnt, ost, ocnt, dk, dr, sums, hit, dir,
            top: TopBuf::new(), sv: Ghost(sv), ps: Ghost(ps), owner: Ghost(owner), lr: Ghost(lr), or_: Ghost(or_) };
        proof {
            lemma_agg_pre(task, sv, ps, lr, or_, nt, nq, lcounts@, ocounts@, lks0, lvs0, lsts@, oks0, ors0, osts@, owner);
        }
        let ghost before = tasks@;
        tasks.push(task);
        proof {
            assert forall|u: int| 0 <= u < t + 1 implies agg_pre(#[trigger] tasks@[u]) && tasks@[u].t == u && tasks@[u].sv@ == sv
                && tasks@[u].ps@ == ps && tasks@[u].owner@ == owner by {
                if u < t { assert(tasks@[u] == before[u]); }
            }
        }
        t = t + 1;
    }
    let ghost specs = tasks@;
    let outs = run_tasks(tasks, dispatch)?;
    proof {
        assert forall|u: int| 0 <= u < nw implies stage_post(#[trigger] outs@[u], sv, ps, owner, u) by {
            assert(specs[u].post(outs@[u]));
            assert(specs[u].t == u);
        }
        assert forall|j: int| 0 <= j < n_o(sv) implies 0 <= #[trigger] owner(j) < nw by {
            lemma_part_range(ok(sv)[j], nt);
        }
    }
    let res = collect_tops(outs, Ghost(sv), Ghost(ps), Ghost(owner));
    Ok(Some(res))
}

/// The aggregate-join task of group `t` gets every worker's segments of the group.
proof fn lemma_agg_pre(a: AggTask, sv: StoresView, ps: Seq<Literal>, lr: Seq<(int, int)>, or_: Seq<(int, int)>, nt: u64, nq: u64,
    lc: Seq<Vec<Vec<usize>>>, oc_: Seq<Vec<Vec<usize>>>, lks: Seq<Vec<Vec<i64>>>, lvs: Seq<Vec<Vec<i64>>>, lsts: Seq<Vec<Vec<usize>>>,
    oks: Seq<Vec<Vec<i64>>>, ors: Seq<Vec<Vec<usize>>>, osts: Seq<Vec<Vec<usize>>>, owner: spec_fn(int) -> int)
    requires
        a.sv@ == sv, a.ps@ == ps, a.lr@ == lr, a.or_@ == or_, a.nt == nt, a.nq == nq, a.owner@ == owner,
        forall|j: int| #[trigger] owner(j) == grp_of(ok(sv)[j], nt),
        cols_facts(sv), n_l(sv) <= usize::MAX, a.oprice@ == otp(sv), a.odate@ == od(sv), a.thr as int == thr_of(ps),
        parts_ok(nt, nq), (a.t as int) < nt,
        ranges_cover(lr, n_l(sv)), ranges_cover(or_, n_o(sv)),
        rcounts_ok(lk(sv), lr, nt, nq, lc), counts_ok(ok(sv), or_, nt, nq, oc_),
        pairs_all_ok(sv, lr, nt, nq, lc, lks, lvs, lsts),
        rows_all_ok(sv, or_, nt, nq, oc_, oks, ors, osts),
        a.lkk@.len() == lr.len(), a.lvv@.len() == lr.len(), a.okk@.len() == or_.len(), a.orr@.len() == or_.len(),
        a.lst@.len() == lr.len(), a.lcnt@.len() == lr.len(), a.ost@.len() == or_.len(), a.ocnt@.len() == or_.len(),
        forall|w: int| 0 <= w < lr.len() ==> #[trigger] a.lkk@[w] == lks[w]@[a.t as int],
        forall|w: int| 0 <= w < lr.len() ==> #[trigger] a.lvv@[w] == lvs[w]@[a.t as int],
        forall|w: int| 0 <= w < lr.len() ==> (#[trigger] a.lst@[w])@ == lsts[w]@[a.t as int]@,
        forall|w: int| 0 <= w < lr.len() ==> (#[trigger] a.lcnt@[w])@ == lc[w]@[a.t as int]@,
        forall|w: int| 0 <= w < or_.len() ==> #[trigger] a.okk@[w] == oks[w]@[a.t as int],
        forall|w: int| 0 <= w < or_.len() ==> #[trigger] a.orr@[w] == ors[w]@[a.t as int],
        forall|w: int| 0 <= w < or_.len() ==> (#[trigger] a.ost@[w])@ == osts[w]@[a.t as int]@,
        forall|w: int| 0 <= w < or_.len() ==> (#[trigger] a.ocnt@[w])@ == oc_[w]@[a.t as int]@,
        forall|q: int| 0 <= q < nq ==> #[trigger] wsum(tview(a.ocnt@), q, or_.len() as int) <= a.dk@.len(),
        a.dr@.len() == a.dk@.len() && a.sums@.len() == a.dk@.len() && a.hit@.len() == a.dk@.len(),
        dir_shape(a.dir, a.dk@.len() as int),
        tb_wf(a.top) && tb_view(a.top) == Seq::<Cand>::empty(),
    ensures agg_pre(a),
{
    let t = a.t as int;
    lemma_tview(a.lst@);
    lemma_tview(a.lcnt@);
    lemma_tview(a.ost@);
    lemma_tview(a.ocnt@);
    // the lineitem segments of group t
    assert forall|w: int| 0 <= w < lr.len() implies (#[trigger] a.lkk@[w])@.len() == a.lvv@[w]@.len() by {
        assert(a.lkk@[w] == lks[w]@[t] && a.lvv@[w] == lvs[w]@[t]);
        assert(lks[w]@[t]@.len() == lvs[w]@[t]@.len());
    }
    assert forall|w: int| 0 <= w < lr.len() implies (#[trigger] tview(a.lst@)[w]).len() == nq by {
        assert(a.lst@[w]@ == lsts[w]@[t]@);
        assert(table_shape(lsts[w]@, nt, nq));
    }
    assert forall|w: int| 0 <= w < lr.len() implies (#[trigger] tview(a.lcnt@)[w]).len() == nq by {
        assert(a.lcnt@[w]@ == lc[w]@[t]@);
        assert(table_shape(lc[w]@, nt, nq));
    }
    assert forall|w: int, e: int| 0 <= w < a.lvv@.len() && 0 <= e < a.lvv@[w]@.len() implies
        -run_limit() <= #[trigger] a.lvv@[w]@[e] <= run_limit() by {
        assert(a.lkk@[w] == lks[w]@[t] && a.lvv@[w] == lvs[w]@[t]);
        assert(pairs_within(lvs[w]@));
    }
    assert forall|w: int, q: int| 0 <= w < lr.len() && 0 <= q < nq implies {
        &&& #[trigger] tview(a.lst@)[w][q] + tview(a.lcnt@)[w][q] <= a.lkk@[w]@.len()
        &&& tview(a.lcnt@)[w][q] <= lr[w].1 - lr[w].0
        &&& seg_sums(lk(sv), lq(sv), lr[w].0, lr[w].1, a.lkk@[w]@, a.lvv@[w]@, nt, nq, t, q,
                tview(a.lst@)[w][q] as int, tview(a.lst@)[w][q] + tview(a.lcnt@)[w][q])
    } by {
        assert(a.lkk@[w] == lks[w]@[t] && a.lvv@[w] == lvs[w]@[t]);
        assert(a.lst@[w]@ == lsts[w]@[t]@ && a.lcnt@[w]@ == lc[w]@[t]@);
        assert(tview(a.lst@)[w] == lsts[w]@[t]@ && tview(a.lcnt@)[w] == lc[w]@[t]@);
        assert(layout_ok(tview(lsts[w]@), tview(lc[w]@), lens_of(lks[w]@), nt, nq));
        lemma_tview(lsts[w]@);
        lemma_tview(lc[w]@);
        assert(tview(lsts[w]@)[t] == lsts[w]@[t]@ && tview(lc[w]@)[t] == lc[w]@[t]@);
        assert(lens_of(lks[w]@)[t] == lks[w]@[t]@.len());
        assert(tview(lsts[w]@)[t][q] + tview(lc[w]@)[t][q] <= lens_of(lks[w]@)[t]);
        lemma_range_bounds(lr, n_l(sv), w);
        assert(lc[w]@[t]@[q] as int == rcount(lk(sv), lr[w].0, lr[w].1, nt, nq, t, q, lr[w].1));
        lemma_rcount(lk(sv), lr[w].0, lr[w].1, nt, nq, t, q, lr[w].1, lr[w].1);
        assert(seg_sums(lk(sv), lq(sv), lr[w].0, lr[w].1, lks[w]@[t]@, lvs[w]@[t]@, nt, nq, t, q,
            lsts[w]@[t]@[q] as int, lsts[w]@[t]@[q] + lc[w]@[t]@[q]));
    }
    // the orders segments of group t
    assert forall|w: int| 0 <= w < or_.len() implies (#[trigger] a.okk@[w])@.len() == a.orr@[w]@.len() by {
        assert(a.okk@[w] == oks[w]@[t] && a.orr@[w] == ors[w]@[t]);
        assert(oks[w]@[t]@.len() == ors[w]@[t]@.len());
    }
    assert forall|w: int| 0 <= w < or_.len() implies (#[trigger] tview(a.ost@)[w]).len() == nq by {
        assert(a.ost@[w]@ == osts[w]@[t]@);
        assert(table_shape(osts[w]@, nt, nq));
    }
    assert forall|w: int| 0 <= w < or_.len() implies (#[trigger] tview(a.ocnt@)[w]).len() == nq by {
        assert(a.ocnt@[w]@ == oc_[w]@[t]@);
        assert(table_shape(oc_[w]@, nt, nq));
    }
    assert forall|w: int, q: int| 0 <= w < or_.len() && 0 <= q < nq implies {
        &&& #[trigger] tview(a.ost@)[w][q] + tview(a.ocnt@)[w][q] <= a.okk@[w]@.len()
        &&& seg_rows(ok(sv), or_[w].0, or_[w].1, a.okk@[w]@, a.orr@[w]@, nt, nq, t, q,
                tview(a.ost@)[w][q] as int, tview(a.ost@)[w][q] + tview(a.ocnt@)[w][q])
    } by {
        assert(a.okk@[w] == oks[w]@[t] && a.orr@[w] == ors[w]@[t]);
        assert(a.ost@[w]@ == osts[w]@[t]@ && a.ocnt@[w]@ == oc_[w]@[t]@);
        assert(tview(a.ost@)[w] == osts[w]@[t]@ && tview(a.ocnt@)[w] == oc_[w]@[t]@);
        assert(layout_ok(tview(osts[w]@), tview(oc_[w]@), lens_of(oks[w]@), nt, nq));
        lemma_tview(osts[w]@);
        lemma_tview(oc_[w]@);
        assert(tview(osts[w]@)[t] == osts[w]@[t]@ && tview(oc_[w]@)[t] == oc_[w]@[t]@);
        assert(lens_of(oks[w]@)[t] == oks[w]@[t]@.len());
        assert(tview(osts[w]@)[t][q] + tview(oc_[w]@)[t][q] <= lens_of(oks[w]@)[t]);
        assert(seg_rows(ok(sv), or_[w].0, or_[w].1, oks[w]@[t]@, ors[w]@[t]@, nt, nq, t, q,
            osts[w]@[t]@[q] as int, osts[w]@[t]@[q] + oc_[w]@[t]@[q]));
    }
    assert(lsegs_ok(sv, a.lkk@, a.lvv@, tview(a.lst@), tview(a.lcnt@), lr, nt, nq, t));
    assert(osegs_ok(sv, a.okk@, a.orr@, tview(a.ost@), tview(a.ocnt@), or_, nt, nq, t));
    assert forall|j: int| 0 <= j < n_o(sv) implies (#[trigger] (a.owner@)(j) == t) == (grp_of(ok(sv)[j], a.nt) == t) by {}
}

} // verus!
