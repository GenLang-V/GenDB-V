//! The order-independent second stage: one task per group `t` of the hash partitioning (`common::scatter`). For
//! each partition `(t, q)` of the group the task
//! 1. gathers the partition's orders rows from every worker's segment, in row order (`gather`);
//! 2. indexes their keys in a key directory (`common::keydir`, keys unique by the primary key);
//! 3. adds every lineitem value of the partition to its order's sum and marks the order as having rows
//!    (`accumulate`): the scatter put every lineitem row of a key of the partition in the partition's segments,
//!    so the sums are the keys' sums over all lineitem rows;
//! 4. offers the orders whose sum exceeds the threshold to its top-100 selection (`emit`).
//! No row order is assumed anywhere; the work per partition is linear in its rows, and its arrays (sized for the
//! group's largest partition) stay cache-resident when the partitions are small.
use vstd::prelude::*;
use crate::spec::ast::Literal;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::WorkerTask;
use crate::agent::tables::*;
use crate::agent::subquery::*;
use crate::agent::groups::*;
use crate::agent::common::hashing::*;
use crate::agent::common::keysum::*;
use crate::agent::common::keydir::*;
use crate::agent::common::scatter::*;
use crate::agent::common::runscatter::*;
use crate::agent::topk::*;
use crate::agent::cands::*;
use crate::agent::probe::{StageOut, stage_post};

verus! {

/// Row ranges `r[0], r[1], ..` cover `0..n` one after the other.
pub open spec fn ranges_cover(r: Seq<(int, int)>, n: int) -> bool {
    &&& r.len() >= 1
    &&& r[0].0 == 0 && r[r.len() - 1].1 == n
    &&& forall|w: int| 0 <= w < r.len() ==> (#[trigger] r[w]).0 <= r[w].1
    &&& forall|w: int| 0 <= w < r.len() - 1 ==> #[trigger] r[w].1 == r[w + 1].0
}

/// Range `w` starts at or after the end of every earlier range.
pub proof fn lemma_ranges_order(r: Seq<(int, int)>, n: int, a: int, b: int)
    requires ranges_cover(r, n), 0 <= a < b < r.len(),
    ensures r[a].1 <= r[b].0,
    decreases b - a,
{
    if b > a + 1 {
        lemma_ranges_order(r, n, a, b - 1);
        assert(r[b - 1].1 == r[b].0);
    } else {
        assert(r[a].1 == r[a + 1].0);
    }
}

/// Every row of `0..n` lies in some range.
pub proof fn lemma_ranges_find(r: Seq<(int, int)>, n: int, j: int) -> (w: int)
    requires ranges_cover(r, n), 0 <= j < n,
    ensures 0 <= w < r.len(), r[w].0 <= j < r[w].1,
{
    lemma_ranges_find_from(r, n, j, 0)
}

proof fn lemma_ranges_find_from(r: Seq<(int, int)>, n: int, j: int, w0: int) -> (w: int)
    requires ranges_cover(r, n), 0 <= w0 < r.len(), r[w0].0 <= j < n,
    ensures w0 <= w < r.len(), r[w].0 <= j < r[w].1,
    decreases r.len() - w0,
{
    if j < r[w0].1 {
        w0
    } else {
        assert(w0 < r.len() - 1);
        assert(r[w0].1 == r[w0 + 1].0);
        lemma_ranges_find_from(r, n, j, w0 + 1)
    }
}

/// The first row of range `w`, or `n` past the last range.
pub open spec fn start_of(r: Seq<(int, int)>, w: int, n: int) -> int { if w < r.len() { r[w].0 } else { n } }

/// `c[0][q] + .. + c[w - 1][q]`.
pub open spec fn wsum(c: Seq<Seq<usize>>, q: int, w: int) -> int
    decreases w,
{
    if w <= 0 { 0 } else { wsum(c, q, w - 1) + c[w - 1][q] as int }
}

/// The lineitem segments of partition `(t, q)` from every worker: worker `w`'s segment has, for every key of the
/// partition, its sum and count over the worker's rows `lr[w]`, and holds at most that many values.
pub open spec fn lsegs_ok(sv: StoresView, lk_: Seq<Vec<i64>>, lv: Seq<Vec<i64>>, lst: Seq<Seq<usize>>, lcnt: Seq<Seq<usize>>,
    lr: Seq<(int, int)>, nt: u64, nq: u64, t: int) -> bool
{
    let nw = lr.len();
    &&& lk_.len() == nw && lv.len() == nw && lst.len() == nw && lcnt.len() == nw
    &&& pairs_within(lv)
    &&& forall|w: int| 0 <= w < nw ==> (#[trigger] lk_[w])@.len() == lv[w]@.len()
    &&& forall|w: int| 0 <= w < nw ==> (#[trigger] lst[w]).len() == nq
    &&& forall|w: int| 0 <= w < nw ==> (#[trigger] lcnt[w]).len() == nq
    &&& forall|w: int, q: int| 0 <= w < nw && 0 <= q < nq ==> {
            &&& #[trigger] lst[w][q] + lcnt[w][q] <= lk_[w]@.len()
            &&& lcnt[w][q] <= lr[w].1 - lr[w].0
            &&& seg_sums(lk(sv), lq(sv), lr[w].0, lr[w].1, lk_[w]@, lv[w]@, nt, nq, t, q, lst[w][q] as int, lst[w][q] + lcnt[w][q])
        }
}

/// The orders segments of partition `(t, q)` from every worker: worker `w`'s segment lists, ascending, exactly its
/// rows `or[w]` in the partition, with their keys.
pub open spec fn osegs_ok(sv: StoresView, ok_: Seq<Vec<i64>>, orow: Seq<Vec<usize>>, ost: Seq<Seq<usize>>, ocnt: Seq<Seq<usize>>,
    or_: Seq<(int, int)>, nt: u64, nq: u64, t: int) -> bool
{
    let nw = or_.len();
    &&& ok_.len() == nw && orow.len() == nw && ost.len() == nw && ocnt.len() == nw
    &&& forall|w: int| 0 <= w < nw ==> (#[trigger] ok_[w])@.len() == orow[w]@.len()
    &&& forall|w: int| 0 <= w < nw ==> (#[trigger] ost[w]).len() == nq
    &&& forall|w: int| 0 <= w < nw ==> (#[trigger] ocnt[w]).len() == nq
    &&& forall|w: int, q: int| 0 <= w < nw && 0 <= q < nq ==> {
            &&& #[trigger] ost[w][q] + ocnt[w][q] <= ok_[w]@.len()
            &&& seg_rows(ok(sv), or_[w].0, or_[w].1, ok_[w]@, orow[w]@, nt, nq, t, q, ost[w][q] as int, ost[w][q] + ocnt[w][q])
        }
}

/// The candidates of the partitions `(t, 0) .. (t, q - 1)`.
pub open spec fn parts_block(seen: Seq<Cand>, sv: StoresView, ps: Seq<Literal>, nt: u64, nq: u64, t: int, q: int) -> bool {
    &&& forall|u: int| 0 <= u < seen.len() ==> cand_ok(#[trigger] seen[u], sv, ps)
            && grp_of(ok(sv)[seen[u].o as int], nt) == t && sub_of(ok(sv)[seen[u].o as int], nq) < q
    &&& forall|u: int, w: int| 0 <= u < w < seen.len() ==> #[trigger] seen[u].o != #[trigger] seen[w].o
    &&& forall|j: int| 0 <= j < n_o(sv) && #[trigger] ord_ok(sv, ps, j) && grp_of(ok(sv)[j], nt) == t
            && sub_of(ok(sv)[j], nq) < q ==> exists|u: int| 0 <= u < seen.len() && seen[u].o == j
}

/// The gathered orders rows `dr[0..n]` of partition `(t, q)`: ascending, with their keys, all of them.
pub open spec fn gathered(sv: StoresView, dk: Seq<i64>, dr: Seq<usize>, n: int, nt: u64, nq: u64, t: int, q: int) -> bool {
    &&& 0 <= n <= dk.len() && n <= dr.len()
    &&& forall|f: int| 0 <= f < n ==> (#[trigger] dr[f] as int) < n_o(sv) && dk[f] == ok(sv)[dr[f] as int]
            && in_part(ok(sv)[dr[f] as int], nt, nq, t, q)
    &&& forall|f1: int, f2: int| 0 <= f1 < f2 < n ==> #[trigger] dr[f1] < #[trigger] dr[f2]
    &&& forall|j: int| 0 <= j < n_o(sv) && #[trigger] in_part(ok(sv)[j], nt, nq, t, q) ==> exists|f: int| 0 <= f < n && dr[f] == j
}

/// Gather the orders rows of partition `(t, q)` into `dk` (keys) and `dr` (rows); returns their number.
#[verifier::loop_isolation(false)]
pub fn gather(okk: &Vec<Vec<i64>>, orr: &Vec<Vec<usize>>, ost: &Vec<Vec<usize>>, ocnt: &Vec<Vec<usize>>, q: usize,
    dk: &mut Vec<i64>, dr: &mut Vec<usize>,
    Ghost(sv): Ghost<StoresView>, Ghost(or_): Ghost<Seq<(int, int)>>, Ghost(nt): Ghost<u64>, Ghost(nq): Ghost<u64>, Ghost(t): Ghost<int>)
    -> (n: usize)
    requires
        cols_facts(sv), ranges_cover(or_, n_o(sv)), 0 <= q < nq,
        osegs_ok(sv, okk@, orr@, tview(ost@), tview(ocnt@), or_, nt, nq, t),
        old(dk)@.len() == old(dr)@.len(),
        wsum(tview(ocnt@), q as int, or_.len() as int) <= old(dk)@.len(),
    ensures
        final(dk)@.len() == old(dk)@.len(), final(dr)@.len() == old(dr)@.len(),
        gathered(sv, final(dk)@, final(dr)@, n as int, nt, nq, t, q as int),
    no_unwind
{
    let ghost ostv = tview(ost@);
    let ghost ocv = tview(ocnt@);
    let ghost nw = or_.len() as int;
    proof { lemma_tview(ost@); lemma_tview(ocnt@); }
    let nwx = okk.len();
    let capx = dk.len();
    let mut n: usize = 0;
    let mut w: usize = 0;
    proof { lemma_wsum_mono(ocv, q as int, 0, nw); }
    while w < nwx
        invariant
            nwx as int == nw, w <= nwx, cols_facts(sv), ranges_cover(or_, n_o(sv)), 0 <= q < nq,
            osegs_ok(sv, okk@, orr@, ostv, ocv, or_, nt, nq, t),
            ostv == tview(ost@), ocv == tview(ocnt@),
            dk@.len() == old(dk)@.len(), dr@.len() == old(dr)@.len(), dk@.len() == dr@.len(),
            wsum(ocv, q as int, nw) <= dk@.len(),
            n as int == wsum(ocv, q as int, w as int),
            forall|f: int| 0 <= f < n ==> (#[trigger] dr@[f] as int) < n_o(sv) && dk@[f] == ok(sv)[dr@[f] as int]
                && in_part(ok(sv)[dr@[f] as int], nt, nq, t, q as int),
            forall|f1: int, f2: int| 0 <= f1 < f2 < n ==> #[trigger] dr@[f1] < #[trigger] dr@[f2],
            w < nw ==> forall|f: int| 0 <= f < n ==> (#[trigger] dr@[f] as int) < or_[w as int].0,
            forall|j: int| 0 <= j < (if w < nw { or_[w as int].0 } else { n_o(sv) }) && #[trigger] in_part(ok(sv)[j], nt, nq, t, q as int)
                ==> exists|f: int| 0 <= f < n && dr@[f] == j,
        decreases nwx - w,
    {
        proof {
            assert(ostv[w as int] == ost@[w as int]@ && ocv[w as int] == ocnt@[w as int]@);
            assert(ostv[w as int].len() == nq && ocv[w as int].len() == nq);
        }
        let s = ost[w][q];
        let c = ocnt[w][q];
        let lenw = okk[w].len();
        let ghost base = n as int;
        let ghost (lo_w, hi_w) = or_[w as int];
        proof {
            assert(ostv[w as int][q as int] == s && ocv[w as int][q as int] == c);
            assert(seg_rows(ok(sv), lo_w, hi_w, okk@[w as int]@, orr@[w as int]@, nt, nq, t, q as int, s as int, s + c));
            assert(hi_w <= n_o(sv)) by {
                if w as int + 1 < nw { lemma_ranges_order(or_, n_o(sv), w as int, nw - 1); }
            }
            assert(w as int + 1 == nw ==> hi_w == n_o(sv));
            assert(s + c <= okk@[w as int]@.len());
            lemma_wsum_mono(ocv, q as int, w as int + 1, nw);
        }
        let ghost dr_in = dr@;
        let mut e = s;
        while e < s + c
            invariant
                forall|f: int| 0 <= f < base ==> #[trigger] dr@[f] == dr_in[f],
                s <= e <= s + c, s + c <= okk@[w as int]@.len(), okk@[w as int]@.len() == orr@[w as int]@.len(),
                w < nwx, nwx as int == nw, cols_facts(sv), ranges_cover(or_, n_o(sv)),
                (lo_w, hi_w) == or_[w as int],
                seg_rows(ok(sv), lo_w, hi_w, okk@[w as int]@, orr@[w as int]@, nt, nq, t, q as int, s as int, s + c),
                dk@.len() == old(dk)@.len(), dr@.len() == old(dr)@.len(), dk@.len() == dr@.len(),
                base + c <= dk@.len(),
                n as int == base + (e - s),
                forall|f: int| 0 <= f < n ==> (#[trigger] dr@[f] as int) < n_o(sv) && dk@[f] == ok(sv)[dr@[f] as int]
                    && in_part(ok(sv)[dr@[f] as int], nt, nq, t, q as int),
                forall|f1: int, f2: int| 0 <= f1 < f2 < n ==> #[trigger] dr@[f1] < #[trigger] dr@[f2],
                forall|f: int| 0 <= f < base ==> (#[trigger] dr@[f] as int) < lo_w,
                forall|f: int| base <= f < n ==> #[trigger] dr@[f] == orr@[w as int]@[s + f - base],
            decreases s + c - e,
        {
            let r = orr[w][e];
            let k = okk[w][e];
            proof {
                assert(lo_w <= r < hi_w);
                assert(hi_w <= n_o(sv)) by {
                    if w as int + 1 < nw { lemma_ranges_order(or_, n_o(sv), w as int, nw - 1); }
                }
                // r is above every gathered row: earlier workers' rows lie below lo_w, this segment ascends
                assert forall|f: int| 0 <= f < n implies (#[trigger] dr@[f]) < r by {
                    if f >= base {
                        assert(dr@[f] == orr@[w as int]@[s + f - base]);
                    }
                }
            }
            let ghost dr0 = dr@;
            let ghost dk0 = dk@;
            assert(n < capx);
            dk[n] = k;
            dr[n] = r;
            proof {
                assert forall|f1: int, f2: int| 0 <= f1 < f2 < n + 1 implies #[trigger] dr@[f1] < #[trigger] dr@[f2] by {
                    if f2 < n { assert(dr@[f1] == dr0[f1] && dr@[f2] == dr0[f2]); } else { assert(dr@[f1] == dr0[f1]); }
                }
                assert forall|f: int| 0 <= f < n + 1 implies (#[trigger] dr@[f] as int) < n_o(sv) && dk@[f] == ok(sv)[dr@[f] as int]
                    && in_part(ok(sv)[dr@[f] as int], nt, nq, t, q as int) by {
                    if f < n { assert(dr@[f] == dr0[f] && dk@[f] == dk0[f]); }
                }
                assert forall|f: int| base <= f < n + 1 implies #[trigger] dr@[f] == orr@[w as int]@[s + f - base] by {
                    if f < n { assert(dr@[f] == dr0[f]); }
                }
                assert forall|f: int| 0 <= f < base implies (#[trigger] dr@[f] as int) < lo_w by {
                    assert(dr@[f] == dr0[f]);
                }
            }
            n = n + 1;
            e = e + 1;
        }
        proof {
            // this worker's rows of the partition are gathered; every gathered row lies below its range's end
            assert forall|j: int| 0 <= j < (if w + 1 < nw { or_[w + 1].0 } else { n_o(sv) }) && #[trigger] in_part(ok(sv)[j], nt, nq, t, q as int)
                implies exists|f: int| 0 <= f < n && dr@[f] == j by {
                if w + 1 < nw { assert(or_[w as int].1 == or_[w + 1].0); }
                if j >= lo_w {
                    assert(lo_w <= j < hi_w);
                    assert(exists|e2: int| s <= e2 < s + c && orr@[w as int]@[e2] == j);
                    let e2 = choose|e2: int| s <= e2 < s + c && orr@[w as int]@[e2] == j;
                    let f = base + e2 - s;
                    assert(base <= f < n);
                    assert(dr@[f] == orr@[w as int]@[s + f - base]);
                    assert(dr@[f] == j);
                } else {
                    assert(j < or_[w as int].0);
                    let f = choose|f: int| 0 <= f < base && dr_in[f] == j;
                    assert(dr@[f] == dr_in[f]);
                }
            }
            if w + 1 < nw {
                assert(or_[w as int].1 == or_[w + 1].0);
                assert forall|f: int| 0 <= f < n implies (#[trigger] dr@[f] as int) < or_[w + 1].0 by {
                    if f >= base {
                        assert(dr@[f] == orr@[w as int]@[s + f - base]);
                    } else {
                        assert(lo_w <= hi_w);
                    }
                }
            }
        }
        w = w + 1;
    }
    n
}

/// `wsum` grows with the number of workers.
pub proof fn lemma_wsum_mono(c: Seq<Seq<usize>>, q: int, a: int, b: int)
    requires 0 <= a <= b,
    ensures wsum(c, q, a) <= wsum(c, q, b),
    decreases b - a,
{
    if b > a {
        lemma_wsum_mono(c, q, a, b - 1);
    }
}

/// The partition's keys are pairwise different (distinct rows, unique order keys).
pub open spec fn keys_distinct(dk: Seq<i64>, n: int) -> bool {
    forall|a: int, b: int| 0 <= a < n && 0 <= b < n && a != b ==> dk[a] != dk[b]
}

/// The sums and marks of the gathered orders after the lineitem values of workers `0..w` (rows `0..lr[w].0`) and
/// segment entries `s..e` of worker `w`.
pub open spec fn sums_at(sv: StoresView, dk: Seq<i64>, n: int, sums: Seq<i128>, hit: Seq<bool>, upto: int,
    sk: Seq<i64>, sval: Seq<i64>, s: int, e: int) -> bool
{
    forall|f: int| 0 <= f < n ==>
        #[trigger] sums[f] as int == ksum(lk(sv), lq(sv), dk[f], 0, upto) + ksum(sk, widen(sval), dk[f], s, e)
        && hit[f] == (kcount(lk(sv), dk[f], 0, upto) + kcount(sk, dk[f], s, e) > 0)
}

/// Add the lineitem values of partition `(t, q)` to the gathered orders' sums.
#[verifier::loop_isolation(false)]
pub fn accumulate(lkk: &Vec<Vec<i64>>, lvv: &Vec<Vec<i64>>, lst: &Vec<Vec<usize>>, lcnt: &Vec<Vec<usize>>, q: usize,
    dir: &KeyDir, dk: &Vec<i64>, n: usize, sums: &mut Vec<i128>, hit: &mut Vec<bool>,
    Ghost(sv): Ghost<StoresView>, Ghost(lr): Ghost<Seq<(int, int)>>, Ghost(nt): Ghost<u64>, Ghost(nq): Ghost<u64>, Ghost(t): Ghost<int>)
    requires
        cols_facts(sv), n_l(sv) <= usize::MAX, ranges_cover(lr, n_l(sv)), 0 <= q < nq,
        lsegs_ok(sv, lkk@, lvv@, tview(lst@), tview(lcnt@), lr, nt, nq, t),
        dir_ok(*dir, dk@, n as int), keys_distinct(dk@, n as int),
        forall|f: int| 0 <= f < n ==> #[trigger] in_part(dk@[f], nt, nq, t, q as int),
        n <= old(sums)@.len(), n <= old(hit)@.len(),
        forall|f: int| 0 <= f < n ==> #[trigger] old(sums)@[f] == 0,
        forall|f: int| 0 <= f < n ==> #[trigger] old(hit)@[f] == false,
    ensures
        final(sums)@.len() == old(sums)@.len(), final(hit)@.len() == old(hit)@.len(),
        forall|f: int| 0 <= f < n ==> #[trigger] final(sums)@[f] as int == ksum(lk(sv), lq(sv), dk@[f], 0, n_l(sv)),
        forall|f: int| 0 <= f < n ==> #[trigger] final(hit)@[f] == (kcount(lk(sv), dk@[f], 0, n_l(sv)) > 0),
    no_unwind
{
    let ghost lstv = tview(lst@);
    let ghost lcv = tview(lcnt@);
    let ghost nw = lr.len() as int;
    proof { lemma_tview(lst@); lemma_tview(lcnt@); }
    let nwx = lkk.len();
    let mut w: usize = 0;
    proof {
        assert forall|f: int| 0 <= f < n implies #[trigger] sums@[f] as int == ksum(lk(sv), lq(sv), dk@[f], 0, 0)
            && hit@[f] == (kcount(lk(sv), dk@[f], 0, 0) > 0) by {
            assert(old(sums)@[f] == 0 && old(hit)@[f] == false);
            lemma_k_empty(lk(sv), lq(sv), dk@[f], 0);
        }
    }
    while w < nwx
        invariant
            nwx as int == nw, w <= nwx, cols_facts(sv), n_l(sv) <= usize::MAX, ranges_cover(lr, n_l(sv)), 0 <= q < nq,
            lsegs_ok(sv, lkk@, lvv@, lstv, lcv, lr, nt, nq, t), lstv == tview(lst@), lcv == tview(lcnt@),
            dir_ok(*dir, dk@, n as int), keys_distinct(dk@, n as int),
            forall|f: int| 0 <= f < n ==> #[trigger] in_part(dk@[f], nt, nq, t, q as int),
            sums@.len() == old(sums)@.len(), hit@.len() == old(hit)@.len(), n <= sums@.len(), n <= hit@.len(),
            forall|f: int| 0 <= f < n ==>
                #[trigger] sums@[f] as int == ksum(lk(sv), lq(sv), dk@[f], 0, start_of(lr, w as int, n_l(sv)))
                && hit@[f] == (kcount(lk(sv), dk@[f], 0, start_of(lr, w as int, n_l(sv))) > 0),
        decreases nwx - w,
    {
        proof {
            assert(lstv[w as int] == lst@[w as int]@ && lcv[w as int] == lcnt@[w as int]@);
            assert(lstv[w as int].len() == nq && lcv[w as int].len() == nq);
        }
        let s = lst[w][q];
        let c = lcnt[w][q];
        let lenw = lkk[w].len();
        let ghost (lo_w, hi_w) = lr[w as int];
        let ghost sk = lkk@[w as int]@;
        let ghost sval = lvv@[w as int]@;
        proof {
            assert(lstv[w as int][q as int] == s && lcv[w as int][q as int] == c);
            assert(s + c <= sk.len());
            assert(c <= hi_w - lo_w);
            assert(seg_sums(lk(sv), lq(sv), lo_w, hi_w, sk, sval, nt, nq, t, q as int, s as int, s + c));
            assert(hi_w <= n_l(sv)) by {
                if w as int + 1 < nw { lemma_ranges_order(lr, n_l(sv), w as int, nw - 1); }
            }
            assert(0 <= lo_w) by {
                if w > 0 { lemma_ranges_order(lr, n_l(sv), 0, w as int); }
            }
            assert(lo_w == lr[w as int].0);
            assert forall|f: int| 0 <= f < n implies #[trigger] sums@[f] as int == ksum(lk(sv), lq(sv), dk@[f], 0, lo_w)
                && hit@[f] == (kcount(lk(sv), dk@[f], 0, lo_w) > 0) by {
                assert(sums@[f] as int == ksum(lk(sv), lq(sv), dk@[f], 0, start_of(lr, w as int, n_l(sv))));
                assert(hit@[f] == (kcount(lk(sv), dk@[f], 0, start_of(lr, w as int, n_l(sv))) > 0));
            }
            lemma_acc_start(sv, dk@, n as int, sums@, hit@, lo_w, sk, sval, s as int);
        }
        let mut e = s;
        while e < s + c
            invariant
                s <= e <= s + c, s + c <= sk.len(), sk == lkk@[w as int]@, sval == lvv@[w as int]@, sk.len() == sval.len(),
                w < nwx, nwx as int == nw, c <= hi_w - lo_w, 0 <= lo_w <= hi_w <= n_l(sv), n_l(sv) <= usize::MAX,
                cols_facts(sv), pairs_within(lvv@),
                dir_ok(*dir, dk@, n as int), keys_distinct(dk@, n as int),
                sums@.len() == old(sums)@.len(), hit@.len() == old(hit)@.len(), n <= sums@.len(), n <= hit@.len(),
                sums_at(sv, dk@, n as int, sums@, hit@, lo_w, sk, sval, s as int, e as int),
            decreases s + c - e,
        {
            let k = lkk[w][e];
            let x = lvv[w][e];
            let f = dir.lookup(dk, n, k);
            proof {
                lemma_last_key(dk@, k, n as int);
                assert(-run_limit() <= sval[e as int] <= run_limit());
                assert(widen(sval)[e as int] == x as i128);
                assert forall|g: int| 0 <= g < n && g != f implies #[trigger] dk@[g] != k by {
                    if dk@[g] == k {
                        lemma_last_key_unique(dk@, g, n as int);
                    }
                }
            }
            if f < n {
                let ghost s0 = sums@;
                let ghost h0 = hit@;
                proof {
                    lemma_acc_bound(sv, sk, sval, dk@[f as int], lo_w, s as int, e as int, c as int);
                }
                let v = sums[f] + x as i128;
                sums[f] = v;
                hit[f] = true;
                proof {
                    assert(sk[e as int] == k && dk@[f as int] == k);
                    lemma_acc_hit(sv, dk@, n as int, s0, h0, sums@, hit@, lo_w, sk, sval, s as int, e as int, f as int);
                }
            } else {
                proof {
                    assert(sk[e as int] == k);
                    lemma_acc_miss(sv, dk@, n as int, sums@, hit@, lo_w, sk, sval, s as int, e as int);
                }
            }
            e = e + 1;
        }
        proof {
            // the whole segment holds the keys' sums over the worker's rows
            assert forall|f: int| 0 <= f < n implies
                #[trigger] sums@[f] as int == ksum(lk(sv), lq(sv), dk@[f], 0, start_of(lr, w + 1, n_l(sv)))
                && hit@[f] == (kcount(lk(sv), dk@[f], 0, start_of(lr, w + 1, n_l(sv))) > 0) by {
                assert(in_part(dk@[f], nt, nq, t, q as int));
                lemma_k_split(lk(sv), lq(sv), dk@[f], 0, lo_w, hi_w);
                if w + 1 < nw { assert(lr[w as int].1 == lr[w + 1].0); } else { assert(hi_w == n_l(sv)); }
                assert(sums@[f] as int == ksum(lk(sv), lq(sv), dk@[f], 0, lo_w) + ksum(sk, widen(sval), dk@[f], s as int, s + c));
                assert(hit@[f] == (kcount(lk(sv), dk@[f], 0, lo_w) + kcount(sk, dk@[f], s as int, s + c) > 0));
                assert(ksum(sk, widen(sval), dk@[f], s as int, s + c) == ksum(lk(sv), lq(sv), dk@[f], lo_w, hi_w));
                assert((kcount(sk, dk@[f], s as int, s + c) > 0) == (kcount(lk(sv), dk@[f], lo_w, hi_w) > 0));
            }
        }
        w = w + 1;
    }
    proof {
        assert forall|f: int| 0 <= f < n implies #[trigger] hit@[f] == (kcount(lk(sv), dk@[f], 0, n_l(sv)) > 0) by {
            assert(sums@[f] as int == ksum(lk(sv), lq(sv), dk@[f], 0, n_l(sv)));
        }
    }
}

/// Before a segment: the sums of the rows before the worker.
proof fn lemma_acc_start(sv: StoresView, dk: Seq<i64>, n: int, sums: Seq<i128>, hit: Seq<bool>, lo_w: int, sk: Seq<i64>, sval: Seq<i64>, s: int)
    requires
        forall|f: int| 0 <= f < n ==> #[trigger] sums[f] as int == ksum(lk(sv), lq(sv), dk[f], 0, lo_w)
            && hit[f] == (kcount(lk(sv), dk[f], 0, lo_w) > 0),
    ensures sums_at(sv, dk, n, sums, hit, lo_w, sk, sval, s, s),
{
    assert forall|f: int| 0 <= f < n implies
        #[trigger] sums[f] as int == ksum(lk(sv), lq(sv), dk[f], 0, lo_w) + ksum(sk, widen(sval), dk[f], s, s)
        && hit[f] == (kcount(lk(sv), dk[f], 0, lo_w) + kcount(sk, dk[f], s, s) > 0) by {
        lemma_k_empty(sk, widen(sval), dk[f], s);
        assert(sums[f] as int == ksum(lk(sv), lq(sv), dk[f], 0, lo_w));
        assert(ksum(sk, widen(sval), dk[f], s, s) == 0);
        assert(kcount(sk, dk[f], s, s) == 0);
        assert(hit[f] == (kcount(lk(sv), dk[f], 0, lo_w) > 0));
    }
}

/// A segment value of key `dk[f]` added to entry `f`.
proof fn lemma_acc_hit(sv: StoresView, dk: Seq<i64>, n: int, s0: Seq<i128>, h0: Seq<bool>, s1: Seq<i128>, h1: Seq<bool>,
    lo_w: int, sk: Seq<i64>, sval: Seq<i64>, s: int, e: int, f: int)
    requires
        sums_at(sv, dk, n, s0, h0, lo_w, sk, sval, s, e), 0 <= s <= e < sk.len(), sk.len() == sval.len(),
        0 <= f < n, n <= s0.len(), n <= h0.len(), sk[e] == dk[f],
        forall|g: int| 0 <= g < n && g != f ==> #[trigger] dk[g] != dk[f],
        i128::MIN <= s0[f] + sval[e] <= i128::MAX,
        s1 == s0.update(f, (s0[f] + sval[e]) as i128), h1 == h0.update(f, true),
    ensures sums_at(sv, dk, n, s1, h1, lo_w, sk, sval, s, e + 1),
{
    assert forall|g: int| 0 <= g < n implies
        #[trigger] s1[g] as int == ksum(lk(sv), lq(sv), dk[g], 0, lo_w) + ksum(sk, widen(sval), dk[g], s, e + 1)
        && h1[g] == (kcount(lk(sv), dk[g], 0, lo_w) + kcount(sk, dk[g], s, e + 1) > 0) by {
        lemma_k_step(sk, widen(sval), dk[g], s, e);
        assert(s0[g] as int == ksum(lk(sv), lq(sv), dk[g], 0, lo_w) + ksum(sk, widen(sval), dk[g], s, e));
        assert(h0[g] == (kcount(lk(sv), dk[g], 0, lo_w) + kcount(sk, dk[g], s, e) > 0));
        assert(widen(sval)[e] == sval[e] as i128);
        if g != f {
            assert(s1[g] == s0[g] && h1[g] == h0[g]);
            assert(sk[e] != dk[g]);
            assert(ksum(sk, widen(sval), dk[g], s, e + 1) == ksum(sk, widen(sval), dk[g], s, e));
            assert(kcount(sk, dk[g], s, e + 1) == kcount(sk, dk[g], s, e));
        } else {
            assert(ksum(sk, widen(sval), dk[g], s, e + 1) == ksum(sk, widen(sval), dk[g], s, e) + sval[e]);
            assert(kcount(sk, dk[g], s, e + 1) == kcount(sk, dk[g], s, e) + 1);
            assert(s1[g] == (s0[g] + sval[e]) as i128);
        }
    }
}

/// A segment value of a key no entry holds.
proof fn lemma_acc_miss(sv: StoresView, dk: Seq<i64>, n: int, sums: Seq<i128>, hit: Seq<bool>,
    lo_w: int, sk: Seq<i64>, sval: Seq<i64>, s: int, e: int)
    requires
        sums_at(sv, dk, n, sums, hit, lo_w, sk, sval, s, e), 0 <= s <= e < sk.len(), sk.len() == sval.len(),
        forall|g: int| 0 <= g < n ==> #[trigger] dk[g] != sk[e],
    ensures sums_at(sv, dk, n, sums, hit, lo_w, sk, sval, s, e + 1),
{
    assert forall|g: int| 0 <= g < n implies
        #[trigger] sums[g] as int == ksum(lk(sv), lq(sv), dk[g], 0, lo_w) + ksum(sk, widen(sval), dk[g], s, e + 1)
        && hit[g] == (kcount(lk(sv), dk[g], 0, lo_w) + kcount(sk, dk[g], s, e + 1) > 0) by {
        lemma_k_step(sk, widen(sval), dk[g], s, e);
        assert(sums[g] as int == ksum(lk(sv), lq(sv), dk[g], 0, lo_w) + ksum(sk, widen(sval), dk[g], s, e));
        assert(hit[g] == (kcount(lk(sv), dk[g], 0, lo_w) + kcount(sk, dk[g], s, e) > 0));
        assert(ksum(sk, widen(sval), dk[g], s, e + 1) == ksum(sk, widen(sval), dk[g], s, e));
        assert(kcount(sk, dk[g], s, e + 1) == kcount(sk, dk[g], s, e));
    }
}

/// The running sum stays inside `i128`: at most `lo_w` rows before the worker, each within the value bound, and
/// `e - s <= c <= hi - lo` pairs of its segment, each within the pair bound.
proof fn lemma_acc_bound(sv: StoresView, sk: Seq<i64>, sval: Seq<i64>, v: i64, lo_w: int, s: int, e: int, c: int)
    requires
        cols_facts(sv), 0 <= lo_w, lo_w + c <= n_l(sv), n_l(sv) <= usize::MAX, 0 <= s <= e < s + c, s + c <= sval.len(),
        sk.len() == sval.len(),
        forall|j: int| 0 <= j < sval.len() ==> -run_limit() <= #[trigger] sval[j] <= run_limit(),
    ensures ({
        let a = ksum(lk(sv), lq(sv), v, 0, lo_w) + ksum(sk, widen(sval), v, s, e + 1);
        i128::MIN <= a <= i128::MAX
    }),
{
    let b = run_limit();
    assert forall|j: int| 0 <= j < lo_w implies -b <= #[trigger] lq(sv)[j] <= b by {
        assert(num15(lq(sv)[j]));
    }
    lemma_k_bound(lk(sv), lq(sv), v, 0, lo_w, b);
    assert forall|j: int| s <= j < e + 1 implies -b <= #[trigger] widen(sval)[j] <= b by {
        assert(widen(sval)[j] == sval[j] as i128);
    }
    lemma_k_bound(sk, widen(sval), v, s, e + 1, b);
    let c1 = kcount(lk(sv), v, 0, lo_w) as int;
    let c2 = kcount(sk, v, s, e + 1) as int;
    assert(c1 + c2 <= usize::MAX);
    assert((c1 + c2) * b <= 0x7fff_ffff_ffff_ffff_ffff_ffff_ffff_ffff) by (nonlinear_arith)
        requires 0 <= c1 + c2 <= usize::MAX, b == 4096 * 1_000_000_000_000_000int;
    assert(c1 * b + c2 * b == (c1 + c2) * b) by (nonlinear_arith);
    assert(-(c1 * b) - c2 * b == -((c1 + c2) * b)) by (nonlinear_arith);
    assert(-c1 * b == -(c1 * b)) by (nonlinear_arith);
    assert(-c2 * b == -(c2 * b)) by (nonlinear_arith);
}

/// The candidates `added` offered from the gathered rows `0..f` of partition `(t, q)`: qualifying, of the partition,
/// ascending below the next row, every qualifying row among them.
pub open spec fn added_ok(added: Seq<Cand>, sv: StoresView, ps: Seq<Literal>, dr: Seq<usize>, n: int, f: int,
    nt: u64, nq: u64, t: int, q: int) -> bool
{
    &&& forall|u: int| 0 <= u < added.len() ==> cand_ok(#[trigger] added[u], sv, ps)
            && in_part(ok(sv)[added[u].o as int], nt, nq, t, q)
    &&& forall|u: int, w: int| 0 <= u < w < added.len() ==> #[trigger] added[u].o < #[trigger] added[w].o
    &&& forall|u: int| 0 <= u < added.len() ==> (#[trigger] added[u].o) < (if f < n { dr[f] as int } else { n_o(sv) })
    &&& forall|g: int| 0 <= g < f && #[trigger] ord_ok(sv, ps, dr[g] as int) ==> exists|u: int| 0 <= u < added.len() && added[u].o == dr[g]
}

/// The blocks of partitions `0..q` and of partition `q` are the block of partitions `0..q + 1`.
proof fn lemma_parts_step(seen: Seq<Cand>, added: Seq<Cand>, sv: StoresView, ps: Seq<Literal>, dk: Seq<i64>, dr: Seq<usize>, n: int,
    nt: u64, nq: u64, t: int, q: int)
    requires
        parts_block(seen, sv, ps, nt, nq, t, q), added_ok(added, sv, ps, dr, n, n, nt, nq, t, q),
        gathered(sv, dk, dr, n, nt, nq, t, q),
    ensures parts_block(seen + added, sv, ps, nt, nq, t, q + 1),
{
    let cur = seen + added;
    assert forall|u: int| 0 <= u < cur.len() implies cand_ok(#[trigger] cur[u], sv, ps)
        && grp_of(ok(sv)[cur[u].o as int], nt) == t && sub_of(ok(sv)[cur[u].o as int], nq) < q + 1 by {
        if u < seen.len() { assert(cur[u] == seen[u]); } else { assert(cur[u] == added[u - seen.len()]); }
    }
    assert forall|u: int, w: int| 0 <= u < w < cur.len() implies #[trigger] cur[u].o != #[trigger] cur[w].o by {
        if w < seen.len() {
            assert(cur[u] == seen[u] && cur[w] == seen[w]);
        } else if u < seen.len() {
            assert(cur[u] == seen[u] && cur[w] == added[w - seen.len()]);
            assert(sub_of(ok(sv)[seen[u].o as int], nq) < q);
        } else {
            assert(cur[u] == added[u - seen.len()] && cur[w] == added[w - seen.len()]);
        }
    }
    assert forall|j: int| 0 <= j < n_o(sv) && #[trigger] ord_ok(sv, ps, j) && grp_of(ok(sv)[j], nt) == t
        && sub_of(ok(sv)[j], nq) < q + 1 implies exists|u: int| 0 <= u < cur.len() && cur[u].o == j by {
        if sub_of(ok(sv)[j], nq) < q {
            let u = choose|u: int| 0 <= u < seen.len() && seen[u].o == j;
            assert(cur[u] == seen[u]);
        } else {
            assert(in_part(ok(sv)[j], nt, nq, t, q));
            let g = choose|g: int| 0 <= g < n && dr[g] == j;
            assert(ord_ok(sv, ps, dr[g] as int));
            let u = choose|u: int| 0 <= u < added.len() && added[u].o == dr[g];
            assert(cur[seen.len() + u] == added[u]);
        }
    }
}

/// One gathered row `f` offered: the candidates stay `added_ok` up to `f + 1`.
proof fn lemma_added_step(added: Seq<Cand>, x: Cand, offered: bool, sv: StoresView, ps: Seq<Literal>, dk: Seq<i64>, dr: Seq<usize>,
    n: int, f: int, nt: u64, nq: u64, t: int, q: int)
    requires
        gathered(sv, dk, dr, n, nt, nq, t, q), 0 <= f < n,
        added_ok(added, sv, ps, dr, n, f, nt, nq, t, q),
        offered ==> cand_ok(x, sv, ps) && x.o == dr[f],
        !offered ==> !ord_ok(sv, ps, dr[f] as int),
    ensures added_ok(if offered { added.push(x) } else { added }, sv, ps, dr, n, f + 1, nt, nq, t, q),
{
    let a2 = if offered { added.push(x) } else { added };
    let bound = if f + 1 < n { dr[f + 1] as int } else { n_o(sv) };
    if f + 1 < n { assert(dr[f] < dr[f + 1]); }
    assert((dr[f] as int) < bound);
    assert forall|u: int| 0 <= u < a2.len() implies cand_ok(#[trigger] a2[u], sv, ps) && in_part(ok(sv)[a2[u].o as int], nt, nq, t, q) by {
        if u < added.len() { assert(a2[u] == added[u]); }
    }
    assert forall|u: int, w: int| 0 <= u < w < a2.len() implies #[trigger] a2[u].o < #[trigger] a2[w].o by {
        if w < added.len() { assert(a2[u] == added[u] && a2[w] == added[w]); } else { assert(a2[u] == added[u]); }
    }
    assert forall|u: int| 0 <= u < a2.len() implies (#[trigger] a2[u].o) < bound by {
        if u < added.len() { assert(a2[u] == added[u]); }
    }
    assert forall|g: int| 0 <= g < f + 1 && #[trigger] ord_ok(sv, ps, dr[g] as int) implies
        exists|u: int| 0 <= u < a2.len() && a2[u].o == dr[g] by {
        if g < f {
            let u = choose|u: int| 0 <= u < added.len() && added[u].o == dr[g];
            assert(a2[u] == added[u]);
        } else {
            assert(a2[added.len() as int].o == dr[g]);
        }
    }
}

/// Offer the gathered orders of partition `(t, q)` whose sum exceeds the threshold to the selection.
#[verifier::loop_isolation(false)]
pub fn emit(dk: &Vec<i64>, dr: &Vec<usize>, sums: &Vec<i128>, hit: &Vec<bool>, n: usize, thr: i128,
    oprice: &'static [i128], odate: &'static [i32], top: &mut TopBuf,
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>, Ghost(nt): Ghost<u64>, Ghost(nq): Ghost<u64>, Ghost(t): Ghost<int>,
    Ghost(q): Ghost<int>, Ghost(seen): Ghost<Seq<Cand>>) -> (seen2: Ghost<Seq<Cand>>)
    requires
        cols_facts(sv), oprice@ == otp(sv), odate@ == od(sv), thr as int == thr_of(ps), 0 <= q < nq,
        gathered(sv, dk@, dr@, n as int, nt, nq, t, q),
        n <= sums@.len(), n <= hit@.len(),
        forall|f: int| 0 <= f < n ==> #[trigger] sums@[f] as int == ksum(lk(sv), lq(sv), dk@[f], 0, n_l(sv)),
        forall|f: int| 0 <= f < n ==> #[trigger] hit@[f] == (kcount(lk(sv), dk@[f], 0, n_l(sv)) > 0),
        tb_wf(*old(top)), topk_of(seen, tb_view(*old(top))),
        parts_block(seen, sv, ps, nt, nq, t, q),
    ensures
        tb_wf(*final(top)), topk_of(seen2@, tb_view(*final(top))),
        parts_block(seen2@, sv, ps, nt, nq, t, q + 1),
    no_unwind
{
    let ghost mut added: Seq<Cand> = Seq::empty();
    let mut f: usize = 0;
    while f < n
        invariant
            f <= n, tb_wf(*top), topk_of(seen + added, tb_view(*top)),
            added_ok(added, sv, ps, dr@, n as int, f as int, nt, nq, t, q),
        decreases n - f,
    {
        let o = dr[f];
        proof {
            assert(dk@[f as int] == ok(sv)[o as int]);
            assert(sums@[f as int] as int == ksum(lk(sv), lq(sv), dk@[f as int], 0, n_l(sv)));
            assert(hit@[f as int] == (kcount(lk(sv), dk@[f as int], 0, n_l(sv)) > 0));
        }
        let offered = hit[f] && sums[f] > thr;
        let x = Cand { o, sum: sums[f], price: oprice[o], date: odate[o] };
        proof {
            if offered {
                assert(in_sub(sv, ps, ok(sv)[o as int] as int));
                assert(has_key(ck(sv), oc(sv)[o as int]));
                assert(cand_ok(x, sv, ps));
            } else {
                assert(!in_sub(sv, ps, ok(sv)[o as int] as int));
            }
        }
        if offered {
            proof {
                let cur = seen + added;
                assert(!cur.contains(x)) by {
                    if cur.contains(x) {
                        let u = choose|u: int| 0 <= u < cur.len() && cur[u] == x;
                        if u < seen.len() {
                            assert(cur[u] == seen[u]);
                            assert(sub_of(ok(sv)[seen[u].o as int], nq) < q);
                            assert(in_part(ok(sv)[o as int], nt, nq, t, q));
                        } else {
                            assert(cur[u] == added[u - seen.len()]);
                        }
                    }
                }
            }
            top.insert(x, Ghost(seen + added));
            proof { assert((seen + added).push(x) =~= seen + added.push(x)); }
        }
        proof {
            lemma_added_step(added, x, offered, sv, ps, dk@, dr@, n as int, f as int, nt, nq, t, q);
            if offered { added = added.push(x); }
        }
        f = f + 1;
    }
    proof { lemma_parts_step(seen, added, sv, ps, dk@, dr@, n as int, nt, nq, t, q); }
    Ghost(seen + added)
}

/// The aggregate-join task of group `t`.
pub struct AggTask {
    pub oprice: &'static [i128],
    pub odate: &'static [i32],
    pub thr: i128,
    pub nt: u64,
    pub nq: u64,
    pub t: usize,
    pub lkk: Vec<Vec<i64>>,
    pub lvv: Vec<Vec<i64>>,
    pub okk: Vec<Vec<i64>>,
    pub orr: Vec<Vec<usize>>,
    pub lst: Vec<Vec<usize>>,
    pub lcnt: Vec<Vec<usize>>,
    pub ost: Vec<Vec<usize>>,
    pub ocnt: Vec<Vec<usize>>,
    pub dk: Vec<i64>,
    pub dr: Vec<usize>,
    pub sums: Vec<i128>,
    pub hit: Vec<bool>,
    pub dir: KeyDir,
    pub top: TopBuf,
    pub sv: Ghost<StoresView>,
    pub ps: Ghost<Seq<Literal>>,
    pub owner: Ghost<spec_fn(int) -> int>,
    pub lr: Ghost<Seq<(int, int)>>,
    pub or_: Ghost<Seq<(int, int)>>,
}

pub open spec fn agg_pre(a: AggTask) -> bool {
    let (sv, ps) = (a.sv@, a.ps@);
    let cap = a.dk@.len();
    &&& cols_facts(sv) && n_l(sv) <= usize::MAX
    &&& a.oprice@ == otp(sv) && a.odate@ == od(sv) && a.thr as int == thr_of(ps)
    &&& parts_ok(a.nt, a.nq) && a.t < a.nt
    &&& ranges_cover(a.lr@, n_l(sv)) && ranges_cover(a.or_@, n_o(sv))
    &&& lsegs_ok(sv, a.lkk@, a.lvv@, tview(a.lst@), tview(a.lcnt@), a.lr@, a.nt, a.nq, a.t as int)
    &&& osegs_ok(sv, a.okk@, a.orr@, tview(a.ost@), tview(a.ocnt@), a.or_@, a.nt, a.nq, a.t as int)
    &&& forall|q: int| 0 <= q < a.nq ==> #[trigger] wsum(tview(a.ocnt@), q, a.or_@.len() as int) <= cap
    &&& a.dr@.len() == cap && a.sums@.len() == cap && a.hit@.len() == cap
    &&& dir_shape(a.dir, cap as int)
    &&& tb_wf(a.top) && tb_view(a.top) == Seq::<Cand>::empty()
    &&& forall|j: int| 0 <= j < n_o(sv) ==> (#[trigger] (a.owner@)(j) == a.t as int) == (grp_of(ok(sv)[j], a.nt) == a.t as int)
}

impl WorkerTask for AggTask {
    type Output = StageOut;

    open spec fn pre(&self) -> bool { agg_pre(*self) }

    open spec fn post(&self, o: StageOut) -> bool { stage_post(o, self.sv@, self.ps@, self.owner@, self.t as int) }

    fn declared_rows(&self) -> (u64, u64) {
        let t = self.t as u64;
        (t, if t < u64::MAX { t + 1 } else { t })
    }

    fn run(self) -> (o: StageOut) {
        let ghost (sv, ps) = (self.sv@, self.ps@);
        let ghost (lr, or_) = (self.lr@, self.or_@);
        let (oprice, odate, thr, nt, nq) = (self.oprice, self.odate, self.thr, self.nt, self.nq);
        let ghost t = self.t as int;
        let lkk = self.lkk;
        let lvv = self.lvv;
        let okk = self.okk;
        let orr = self.orr;
        let lst = self.lst;
        let lcnt = self.lcnt;
        let ost = self.ost;
        let ocnt = self.ocnt;
        let mut dk = self.dk;
        let mut dr = self.dr;
        let mut sums = self.sums;
        let mut hit = self.hit;
        let mut dir = self.dir;
        let mut top = self.top;
        let ghost cap = dk@.len();
        let ghost mut seen: Seq<Cand> = Seq::empty();
        proof {
            lemma_topk_empty();
            assert forall|j: int| 0 <= j < n_o(sv) implies sub_of(#[trigger] ok(sv)[j], nq) >= 0 by {
                lemma_sub_range(ok(sv)[j], nq);
            }
        }
        let mut q: u64 = 0;
        while q < nq
            invariant
                q <= nq, nt == self.nt, nq == self.nq, t == self.t as int, sv == self.sv@, ps == self.ps@,
                lr == self.lr@, or_ == self.or_@,
                cols_facts(sv), n_l(sv) <= usize::MAX,
                oprice@ == otp(sv), odate@ == od(sv), thr as int == thr_of(ps),
                parts_ok(nt, nq), 0 <= t < nt,
                ranges_cover(lr, n_l(sv)), ranges_cover(or_, n_o(sv)),
                lsegs_ok(sv, lkk@, lvv@, tview(lst@), tview(lcnt@), lr, nt, nq, t),
                osegs_ok(sv, okk@, orr@, tview(ost@), tview(ocnt@), or_, nt, nq, t),
                forall|q2: int| 0 <= q2 < nq ==> #[trigger] wsum(tview(ocnt@), q2, or_.len() as int) <= cap,
                dk@.len() == cap, dr@.len() == cap, sums@.len() == cap, hit@.len() == cap,
                dir_shape(dir, cap as int),
                tb_wf(top), topk_of(seen, tb_view(top)),
                parts_block(seen, sv, ps, nt, nq, t, q as int),
            decreases nq - q,
        {
            let qq = q as usize;
            let n = gather(&okk, &orr, &ost, &ocnt, qq, &mut dk, &mut dr, Ghost(sv), Ghost(or_), Ghost(nt), Ghost(nq), Ghost(t));
            dir.build(&dk, n);
            // zero the partition's sums and marks
            let mut f: usize = 0;
            while f < n
                invariant
                    f <= n, n <= cap, sums@.len() == cap, hit@.len() == cap,
                    forall|g: int| 0 <= g < f ==> #[trigger] sums@[g] == 0,
                    forall|g: int| 0 <= g < f ==> #[trigger] hit@[g] == false,
                decreases n - f,
            {
                sums[f] = 0;
                hit[f] = false;
                f = f + 1;
            }
            proof {
                // distinct rows have distinct keys (primary key)
                assert forall|a: int, b: int| 0 <= a < n && 0 <= b < n && a != b implies dk@[a] != dk@[b] by {
                    if a < b { assert(dr@[a] < dr@[b]); } else { assert(dr@[b] < dr@[a]); }
                    if dk@[a] == dk@[b] {
                        assert(ok(sv)[dr@[a] as int] == ok(sv)[dr@[b] as int]);
                    }
                }
                assert forall|g: int| 0 <= g < n implies #[trigger] in_part(dk@[g], nt, nq, t, qq as int) by {
                    assert(dk@[g] == ok(sv)[dr@[g] as int]);
                }
            }
            accumulate(&lkk, &lvv, &lst, &lcnt, qq, &dir, &dk, n, &mut sums, &mut hit, Ghost(sv), Ghost(lr), Ghost(nt), Ghost(nq), Ghost(t));
            let s2 = emit(&dk, &dr, &sums, &hit, n, thr, oprice, odate, &mut top, Ghost(sv), Ghost(ps), Ghost(nt), Ghost(nq), Ghost(t),
                Ghost(qq as int), Ghost(seen));
            proof { seen = s2@; }
            q = q + 1;
        }
        proof {
            let owner = self.owner@;
            assert forall|u: int| 0 <= u < seen.len() implies cand_ok(#[trigger] seen[u], sv, ps) && owner(seen[u].o as int) == t by {}
            assert forall|j: int| 0 <= j < n_o(sv) && #[trigger] ord_ok(sv, ps, j) && owner(j) == t implies
                exists|u: int| 0 <= u < seen.len() && seen[u].o == j by {
                lemma_sub_range(ok(sv)[j], nq);
            }
        }
        StageOut { top, seen: Ghost(seen) }
    }
}

} // verus!
