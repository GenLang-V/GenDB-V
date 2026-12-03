//! Columnar accumulation of `dense_group_by`: tuples are accumulated block by block into arrays of entries, entry `o` holding
//! the cells (row count, accumulators, non-NULL counts) of dense group `gm[o]` (`est`). A block first gets every
//! tuple's entry ("slot": the group minus the window base for a window of dense groups, `win_gm`, or the last /
//! a new entry of a run list whose groups increase, `pgm`), then the counts are added in one pass and every
//! aggregate's argument is evaluated for the whole block (`i64` column-wise, else per tuple in `i128`) and added to
//! its cells in one pass per aggregate (`pass_*`). Each pass changes only the cells of one aggregate, so the passes
//! compose: after a block the cells are those of the rows up to the block's end (`acc_block`).
//!
//! A run list (`acc_rows_run`) needs no window: tuples whose group is the last entry's continue it, a larger group
//! appends an entry, a smaller one stops the run (`false`); its entries are the compact list of its rows directly.
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::WorkerTask;
use crate::spec::int::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::expressions::compiled_expressions::{nx_spec, NExpr, nx_wf};
use crate::agent::aggregation::dense::dense_group_by::{
    Shape, nnlen, gidx, rtup, rgood, cells_at, ing, anull, cix, lemma_row_base, gcount, gacc, lemma_cix, gnn, shape_wf,
    ids_ok, idv, gather_vals, span_of, SPAN_CAP, blk_eval, fill_tup, fx_eval, rfull, lemma_gacc_none, arr_ok, inwin,
    blk_full, blk_groups, cmp_ok, lemma_gcount_nonneg, lemma_gcount_witness, lemma_gzero, lemma_merge, lemma_gcount_pos,
    listed
};
use crate::agent::support::zeroed_buffers::{zeros_i128, zeros_i64};
use crate::agent::expressions::bounded_block_evaluation::{BLK, lemma_span_ge};

verus! {

// =========================================================================================== entry states

/// The cells of the entries from `mz` on are zero (arrays reused from an earlier run list of `mz` entries).
pub open spec fn tail_zero(sh: Shape, cnt: Seq<i64>, acc: Seq<i128>, nn: Seq<i64>, mz: int) -> bool {
    &&& forall|x: int| mz <= x < cnt.len() ==> #[trigger] cnt[x] == 0
    &&& forall|x: int| mz * sh.na <= x < acc.len() ==> #[trigger] acc[x] == 0
    &&& forall|x: int| nnlen(sh, mz) <= x < nn.len() ==> #[trigger] nn[x] == 0
}

pub open spec fn gm_inj(gm: Seq<int>) -> bool {
    forall|o1: int, o2: int| 0 <= o1 < gm.len() && 0 <= o2 < gm.len() && o1 != o2 ==> #[trigger] gm[o1] != #[trigger] gm[o2]
}

pub open spec fn gin(gm: Seq<int>, g: int) -> bool {
    exists|o: int| 0 <= o < gm.len() && #[trigger] gm[o] == g
}

pub open spec fn rgin(sh: Shape, ids: Seq<Seq<u32>>, gm: Seq<int>, r: int) -> bool {
    gin(gm, gidx(sh, rtup(ids, r))->Some_0)
}

/// Entry `o` of the arrays holds dense group `gm[o]` over rows `lo .. hi` (distinct groups); every row of
/// `lo .. hi` is accumulated and its group is an entry's.
pub open spec fn est(sh: Shape, ids: Seq<Seq<u32>>, lo: int, hi: int, gm: Seq<int>, cnt: Seq<i64>, acc: Seq<i128>,
    nn: Seq<i64>) -> bool {
    &&& gm.len() <= cnt.len()
    &&& gm.len() * sh.na <= acc.len()
    &&& nnlen(sh, gm.len() as int) <= nn.len()
    &&& gm_inj(gm)
    &&& forall|r: int| lo <= r < hi ==> #[trigger] rgood(sh, ids, r)
    &&& forall|r: int| lo <= r < hi ==> #[trigger] rgin(sh, ids, gm, r)
    &&& forall|o: int| 0 <= o < gm.len() ==> #[trigger] cells_at(sh, ids, lo, hi, cnt, acc, nn, o, gm[o])
}

/// The slot of a tuple that is not accumulated (its group is no entry's).
pub const SKIP: usize = usize::MAX;

/// The slot `st[t]` of tuple `b + t`: an entry holding the tuple's group, or `SKIP` for a tuple with a group that
/// is no entry's.
pub open spec fn slot_ok(sh: Shape, ids: Seq<Seq<u32>>, b: int, st: Seq<usize>, gm: Seq<int>, t: int) -> bool {
    if st[t] == SKIP {
        gidx(sh, rtup(ids, b + t)) is Some && !gin(gm, gidx(sh, rtup(ids, b + t))->Some_0)
    } else {
        (st[t] as int) < gm.len() && gidx(sh, rtup(ids, b + t)) == Some(gm[st[t] as int])
    }
}

pub open spec fn slots_in(sh: Shape, ids: Seq<Seq<u32>>, b: int, len: int, st: Seq<usize>, gm: Seq<int>) -> bool {
    &&& len <= st.len()
    &&& forall|t: int| 0 <= t < len ==> #[trigger] slot_ok(sh, ids, b, st, gm, t)
}

proof fn lemma_skip(sh: Shape, ids: Seq<Seq<u32>>, b: int, st: Seq<usize>, gm: Seq<int>, t: int)
    requires slot_ok(sh, ids, b, st, gm, t), st[t] == SKIP,
    ensures forall|o: int| 0 <= o < gm.len() ==> !#[trigger] ing(sh, ids, gm[o], b + t),
{
    let g = gidx(sh, rtup(ids, b + t))->Some_0;
    assert forall|o: int| 0 <= o < gm.len() implies !#[trigger] ing(sh, ids, gm[o], b + t) by {
        if ing(sh, ids, gm[o], b + t) {
            assert(gm[o] == g);
            assert(gin(gm, g));
        }
    }
}

/// Row `r` has a group index and, when that group is an entry's, is accumulated.
pub open spec fn rsel(sh: Shape, ids: Seq<Seq<u32>>, gm: Seq<int>, r: int) -> bool {
    &&& gidx(sh, rtup(ids, r)) is Some
    &&& rgin(sh, ids, gm, r) ==> rgood(sh, ids, r)
}

/// `est` for the rows whose group is an entry's (the others are skipped).
pub open spec fn ests(sh: Shape, ids: Seq<Seq<u32>>, lo: int, hi: int, gm: Seq<int>, cnt: Seq<i64>, acc: Seq<i128>,
    nn: Seq<i64>) -> bool {
    &&& gm.len() <= cnt.len()
    &&& gm.len() * sh.na <= acc.len()
    &&& nnlen(sh, gm.len() as int) <= nn.len()
    &&& gm_inj(gm)
    &&& forall|r: int| lo <= r < hi ==> #[trigger] rsel(sh, ids, gm, r)
    &&& forall|o: int| 0 <= o < gm.len() ==> #[trigger] cells_at(sh, ids, lo, hi, cnt, acc, nn, o, gm[o])
}

proof fn lemma_est_ests(sh: Shape, ids: Seq<Seq<u32>>, lo: int, hi: int, gm: Seq<int>, cnt: Seq<i64>, acc: Seq<i128>, nn: Seq<i64>)
    requires est(sh, ids, lo, hi, gm, cnt, acc, nn),
    ensures ests(sh, ids, lo, hi, gm, cnt, acc, nn), forall|r: int| lo <= r < hi ==> #[trigger] rgin(sh, ids, gm, r),
{
    assert forall|r: int| lo <= r < hi implies #[trigger] rsel(sh, ids, gm, r) by {
        assert(rgood(sh, ids, r));
    }
}

proof fn lemma_ests_est(sh: Shape, ids: Seq<Seq<u32>>, lo: int, hi: int, gm: Seq<int>, cnt: Seq<i64>, acc: Seq<i128>, nn: Seq<i64>)
    requires ests(sh, ids, lo, hi, gm, cnt, acc, nn), forall|r: int| lo <= r < hi ==> #[trigger] rgin(sh, ids, gm, r),
    ensures est(sh, ids, lo, hi, gm, cnt, acc, nn),
{
    assert forall|r: int| lo <= r < hi implies #[trigger] rgood(sh, ids, r) by {
        assert(rsel(sh, ids, gm, r));
        assert(rgin(sh, ids, gm, r));
    }
}

/// The argument value `v` of aggregate `j` on tuple `b + t`: zero where the argument is NULL.
pub open spec fn val_at(sh: Shape, ids: Seq<Seq<u32>>, j: int, b: int, t: int, v: int) -> bool {
    if anull(sh, j, rtup(ids, b + t)) { v == 0 } else { nx_spec(sh.exprs@[j], rtup(ids, b + t)) == Some(v) }
}

/// The window of dense groups `gb .. gb + w` as entries.
pub open spec fn win_gm(gb: int, w: int) -> Seq<int> {
    Seq::new(w as nat, |o: int| gb + o)
}

/// The first `m` groups of a run list as entries.
pub open spec fn pgm(pos: Seq<usize>, m: int) -> Seq<int> {
    Seq::new(m as nat, |o: int| pos[o] as int)
}

proof fn lemma_cell_ne(o1: int, q1: int, o2: int, q2: int, na: int)
    requires 0 <= o1, 0 <= o2, 0 <= q1 < na, 0 <= q2 < na, o1 != o2 || q1 != q2,
    ensures cix(o1, q1, na) != cix(o2, q2, na),
{
    if cix(o1, q1, na) == cix(o2, q2, na) {
        crate::agent::aggregation::general_group_by::lemma_grid_inj(o1, q1, o2, q2, na);
    }
}

proof fn lemma_cell_in(o: int, j: int, na: int, m: int)
    requires 0 <= o < m, 0 <= j < na,
    ensures 0 <= cix(o, j, na), cix(o, j, na) < m * na, cix(o, j, na) == o * na + j, o * na + na <= m * na,
{
    lemma_row_base(o, m, na);
}

// =========================================================================================== passes

/// Counts: every tuple of the block adds one row to its entry (`false`: a count overflow).
pub fn pass_count(st: &Vec<usize>, len: usize, cnt: &mut Vec<i64>, Ghost(sh): Ghost<Shape>, Ghost(ids): Ghost<Seq<Seq<u32>>>,
    Ghost(lo): Ghost<int>, Ghost(b): Ghost<int>, Ghost(gm): Ghost<Seq<int>>) -> (ok: bool)
    requires
        slots_in(sh, ids, b, len as int, st@, gm),
        gm_inj(gm),
        gm.len() <= old(cnt)@.len(),
        lo <= b,
        forall|o: int| 0 <= o < gm.len() ==> #[trigger] old(cnt)@[o] as int == gcount(sh, ids, gm[o], lo, b),
    ensures
        final(cnt)@.len() == old(cnt)@.len(),
        forall|x: int| gm.len() <= x < old(cnt)@.len() ==> #[trigger] final(cnt)@[x] == old(cnt)@[x],
        ok ==> forall|o: int| 0 <= o < gm.len() ==> #[trigger] final(cnt)@[o] as int == gcount(sh, ids, gm[o], lo, b + len),
    no_unwind
{
    let ghost c0 = cnt@;
    let cl = cnt.len();
    let mut t: usize = 0;
    while t < len
        invariant
            slots_in(sh, ids, b, len as int, st@, gm),
            gm_inj(gm),
            gm.len() <= c0.len(),
            lo <= b,
            t <= len,
            c0 == old(cnt)@,
            cl == c0.len(),
            cnt@.len() == c0.len(),
            forall|x: int| gm.len() <= x < c0.len() ==> #[trigger] cnt@[x] == c0[x],
            forall|o: int| 0 <= o < gm.len() ==> #[trigger] cnt@[o] as int == gcount(sh, ids, gm[o], lo, b + t),
        decreases len - t,
    {
        let s = st[t];
        proof {
            assert(slot_ok(sh, ids, b, st@, gm, t as int));
        }
        if s != SKIP {
            proof {
                assert((st@[t as int] as int) < gm.len());
            }
            let c = cnt[s];
            if c == i64::MAX {
                return false;
            }
            cnt[s] = c + 1;
            proof {
                let r = b + t;
                let g = gm[s as int];
                assert(gidx(sh, rtup(ids, r)) == Some(g));
                assert forall|o: int| 0 <= o < gm.len() implies #[trigger] cnt@[o] as int == gcount(sh, ids, gm[o], lo, b + (t + 1)) by {
                    assert(gcount(sh, ids, gm[o], lo, r + 1) == gcount(sh, ids, gm[o], lo, r)
                        + if ing(sh, ids, gm[o], r) { 1int } else { 0int });
                    if o != s as int {
                        assert(gm[o] != g);
                    }
                }
            }
        } else {
            proof {
                lemma_skip(sh, ids, b, st@, gm, t as int);
                assert forall|o: int| 0 <= o < gm.len() implies #[trigger] cnt@[o] as int == gcount(sh, ids, gm[o], lo, b + (t + 1)) by {
                    assert(!ing(sh, ids, gm[o], b + t));
                }
            }
        }
        t = t + 1;
    }
    true
}

/// SUM cells of aggregate `j`: every tuple adds its argument (`v`, zero where NULL) to its entry's accumulator
/// (`false`: an `i128` overflow).
pub fn pass_sum64(st: &Vec<usize>, len: usize, v: &Vec<i64>, acc: &mut Vec<i128>, na: usize, j: usize,
    Ghost(sh): Ghost<Shape>, Ghost(ids): Ghost<Seq<Seq<u32>>>, Ghost(lo): Ghost<int>, Ghost(b): Ghost<int>,
    Ghost(gm): Ghost<Seq<int>>) -> (ok: bool)
    requires
        slots_in(sh, ids, b, len as int, st@, gm),
        gm_inj(gm),
        lo <= b,
        na == sh.na,
        j < na,
        sh.ops@.len() == na,
        sh.ops@[j as int] == 1,
        gm.len() * na <= old(acc)@.len(),
        len <= v@.len(),
        forall|t: int| 0 <= t < len && st@[t] != SKIP ==> #[trigger] val_at(sh, ids, j as int, b, t, v@[t] as int),
        forall|o: int| 0 <= o < gm.len() ==> #[trigger] old(acc)@[cix(o, j as int, na as int)] as int == gacc(sh, ids, j as int, gm[o], lo, b),
    ensures
        final(acc)@.len() == old(acc)@.len(),
        forall|o: int, q: int| 0 <= o < gm.len() && 0 <= q < na && q != j ==>
            #[trigger] final(acc)@[cix(o, q, na as int)] == old(acc)@[cix(o, q, na as int)],
        forall|x: int| gm.len() * na <= x < old(acc)@.len() ==> #[trigger] final(acc)@[x] == old(acc)@[x],
        ok ==> forall|o: int| 0 <= o < gm.len() ==>
            #[trigger] final(acc)@[cix(o, j as int, na as int)] as int == gacc(sh, ids, j as int, gm[o], lo, b + len),
    no_unwind
{
    let ghost a0 = acc@;
    let ghost nai = na as int;
    let ghost ji = j as int;
    let al = acc.len();
    let mut t: usize = 0;
    proof {
        lemma_cix(gm.len() as int, nai);
    }
    while t < len
        invariant
            slots_in(sh, ids, b, len as int, st@, gm),
            gm_inj(gm),
            lo <= b,
            na == sh.na,
            nai == na as int,
            ji == j as int,
            j < na,
            sh.ops@.len() == na,
            sh.ops@[ji] == 1,
            gm.len() * na <= a0.len(),
            len <= v@.len(),
            forall|t2: int| 0 <= t2 < len && st@[t2] != SKIP ==> #[trigger] val_at(sh, ids, ji, b, t2, v@[t2] as int),
            t <= len,
            a0 == old(acc)@,
            al == a0.len(),
            acc@.len() == a0.len(),
            forall|o: int, q: int| 0 <= o < gm.len() && 0 <= q < na && q != j ==> #[trigger] acc@[cix(o, q, nai)] == a0[cix(o, q, nai)],
            forall|x: int| gm.len() * na <= x < a0.len() ==> #[trigger] acc@[x] == a0[x],
            forall|o: int| 0 <= o < gm.len() ==> #[trigger] acc@[cix(o, ji, nai)] as int == gacc(sh, ids, ji, gm[o], lo, b + t),
        decreases len - t,
    {
        let s = st[t];
        proof {
            assert(slot_ok(sh, ids, b, st@, gm, t as int));
        }
        if s != SKIP {
            proof {
                assert((st@[t as int] as int) < gm.len());
                lemma_cell_in(s as int, ji, nai, gm.len() as int);
            }
            let c = s * na + j;
            let x = v[t] as i128;
            let y = match acc[c].checked_add(x) {
                Some(y) => y,
                None => {
                    return false;
                },
            };
            let ghost a1 = acc@;
            acc[c] = y;
            proof {
                let r = b + t;
                let g = gm[s as int];
                assert(gidx(sh, rtup(ids, r)) == Some(g));
                assert(val_at(sh, ids, ji, b, t as int, v@[t as int] as int));
                assert forall|o: int| 0 <= o < gm.len() implies #[trigger] acc@[cix(o, ji, nai)] as int == gacc(sh, ids, ji, gm[o], lo, b + (t + 1)) by {
                    lemma_cell_in(o, ji, nai, gm.len() as int);
                    if o != s as int {
                        assert(gm[o] != g);
                        lemma_cell_ne(o, ji, s as int, ji, nai);
                        assert(!ing(sh, ids, gm[o], r));
                    } else {
                        assert(ing(sh, ids, g, r));
                    }
                }
                assert forall|o: int, q: int| 0 <= o < gm.len() && 0 <= q < na && q != j implies #[trigger] acc@[cix(o, q, nai)] == a0[cix(o, q, nai)] by {
                    lemma_cell_in(o, q, nai, gm.len() as int);
                    lemma_cell_ne(o, q, s as int, ji, nai);
                }
            }
        } else {
            proof {
                lemma_skip(sh, ids, b, st@, gm, t as int);
                assert forall|o: int| 0 <= o < gm.len() implies #[trigger] acc@[cix(o, ji, nai)] as int == gacc(sh, ids, ji, gm[o], lo, b + (t + 1)) by {
                    assert(!ing(sh, ids, gm[o], b + t));
                }
            }
        }
        t = t + 1;
    }
    true
}

/// `pass_sum64` over `i128` argument values.
pub fn pass_sum128(st: &Vec<usize>, len: usize, v: &Vec<i128>, acc: &mut Vec<i128>, na: usize, j: usize,
    Ghost(sh): Ghost<Shape>, Ghost(ids): Ghost<Seq<Seq<u32>>>, Ghost(lo): Ghost<int>, Ghost(b): Ghost<int>,
    Ghost(gm): Ghost<Seq<int>>) -> (ok: bool)
    requires
        slots_in(sh, ids, b, len as int, st@, gm),
        gm_inj(gm),
        lo <= b,
        na == sh.na,
        j < na,
        sh.ops@.len() == na,
        sh.ops@[j as int] == 1,
        gm.len() * na <= old(acc)@.len(),
        len <= v@.len(),
        forall|t: int| 0 <= t < len && st@[t] != SKIP ==> #[trigger] val_at(sh, ids, j as int, b, t, v@[t] as int),
        forall|o: int| 0 <= o < gm.len() ==> #[trigger] old(acc)@[cix(o, j as int, na as int)] as int == gacc(sh, ids, j as int, gm[o], lo, b),
    ensures
        final(acc)@.len() == old(acc)@.len(),
        forall|o: int, q: int| 0 <= o < gm.len() && 0 <= q < na && q != j ==>
            #[trigger] final(acc)@[cix(o, q, na as int)] == old(acc)@[cix(o, q, na as int)],
        forall|x: int| gm.len() * na <= x < old(acc)@.len() ==> #[trigger] final(acc)@[x] == old(acc)@[x],
        ok ==> forall|o: int| 0 <= o < gm.len() ==>
            #[trigger] final(acc)@[cix(o, j as int, na as int)] as int == gacc(sh, ids, j as int, gm[o], lo, b + len),
    no_unwind
{
    let ghost a0 = acc@;
    let ghost nai = na as int;
    let ghost ji = j as int;
    let al = acc.len();
    let mut t: usize = 0;
    proof {
        lemma_cix(gm.len() as int, nai);
    }
    while t < len
        invariant
            slots_in(sh, ids, b, len as int, st@, gm),
            gm_inj(gm),
            lo <= b,
            na == sh.na,
            nai == na as int,
            ji == j as int,
            j < na,
            sh.ops@.len() == na,
            sh.ops@[ji] == 1,
            gm.len() * na <= a0.len(),
            len <= v@.len(),
            forall|t2: int| 0 <= t2 < len && st@[t2] != SKIP ==> #[trigger] val_at(sh, ids, ji, b, t2, v@[t2] as int),
            t <= len,
            a0 == old(acc)@,
            al == a0.len(),
            acc@.len() == a0.len(),
            forall|o: int, q: int| 0 <= o < gm.len() && 0 <= q < na && q != j ==> #[trigger] acc@[cix(o, q, nai)] == a0[cix(o, q, nai)],
            forall|x: int| gm.len() * na <= x < a0.len() ==> #[trigger] acc@[x] == a0[x],
            forall|o: int| 0 <= o < gm.len() ==> #[trigger] acc@[cix(o, ji, nai)] as int == gacc(sh, ids, ji, gm[o], lo, b + t),
        decreases len - t,
    {
        let s = st[t];
        proof {
            assert(slot_ok(sh, ids, b, st@, gm, t as int));
        }
        if s != SKIP {
            proof {
                assert((st@[t as int] as int) < gm.len());
                lemma_cell_in(s as int, ji, nai, gm.len() as int);
            }
            let c = s * na + j;
            let x = v[t];
            let y = match acc[c].checked_add(x) {
                Some(y) => y,
                None => {
                    return false;
                },
            };
            acc[c] = y;
            proof {
                let r = b + t;
                let g = gm[s as int];
                assert(gidx(sh, rtup(ids, r)) == Some(g));
                assert(val_at(sh, ids, ji, b, t as int, v@[t as int] as int));
                assert forall|o: int| 0 <= o < gm.len() implies #[trigger] acc@[cix(o, ji, nai)] as int == gacc(sh, ids, ji, gm[o], lo, b + (t + 1)) by {
                    lemma_cell_in(o, ji, nai, gm.len() as int);
                    if o != s as int {
                        assert(gm[o] != g);
                        lemma_cell_ne(o, ji, s as int, ji, nai);
                        assert(!ing(sh, ids, gm[o], r));
                    } else {
                        assert(ing(sh, ids, g, r));
                    }
                }
                assert forall|o: int, q: int| 0 <= o < gm.len() && 0 <= q < na && q != j implies #[trigger] acc@[cix(o, q, nai)] == a0[cix(o, q, nai)] by {
                    lemma_cell_in(o, q, nai, gm.len() as int);
                    lemma_cell_ne(o, q, s as int, ji, nai);
                }
            }
        } else {
            proof {
                lemma_skip(sh, ids, b, st@, gm, t as int);
                assert forall|o: int| 0 <= o < gm.len() implies #[trigger] acc@[cix(o, ji, nai)] as int == gacc(sh, ids, ji, gm[o], lo, b + (t + 1)) by {
                    assert(!ing(sh, ids, gm[o], b + t));
                }
            }
        }
        t = t + 1;
    }
    true
}

/// Whether aggregate `j`'s argument is NULL on tuple `b + t`, read from the id list `nl` of its column's input
/// (`un`: the argument can be NULL and its input is in the tuple).
pub open spec fn null_src(sh: Shape, ids: Seq<Seq<u32>>, j: int, un: bool, nl: Seq<u32>) -> bool {
    match sh.exprs@[j] {
        NExpr::Col { k, col, len } => (un == (sh.anul@[j] && k < ids.len())) && (un ==> nl == ids[k as int]),
        _ => !un && !sh.anul@[j],
    }
}

proof fn lemma_null_src(sh: Shape, ids: Seq<Seq<u32>>, j: int, un: bool, nl: Seq<u32>, r: int)
    requires null_src(sh, ids, j, un, nl), 0 <= r, un ==> r < nl.len(),
    ensures anull(sh, j, rtup(ids, r)) == (un && nl[r] == NULL_ID),
{
}

/// Non-NULL counts of aggregate `j`: every tuple with a non-NULL argument adds one to its entry (`false`: an
/// overflow).
pub fn pass_nn(st: &Vec<usize>, len: usize, nl: &Vec<u32>, un: bool, nn: &mut Vec<i64>, na: usize, j: usize,
    Ghost(sh): Ghost<Shape>, Ghost(ids): Ghost<Seq<Seq<u32>>>, Ghost(lo): Ghost<int>, Ghost(b): Ghost<int>,
    bx: usize, Ghost(gm): Ghost<Seq<int>>) -> (ok: bool)
    requires
        slots_in(sh, ids, b, len as int, st@, gm),
        gm_inj(gm),
        0 <= lo <= b,
        na == sh.na,
        j < na,
        null_src(sh, ids, j as int, un, nl@),
        bx as int == b,
        un ==> b + len <= nl@.len(),
        gm.len() * na <= old(nn)@.len(),
        forall|o: int| 0 <= o < gm.len() ==> #[trigger] old(nn)@[cix(o, j as int, na as int)] as int == gnn(sh, ids, j as int, gm[o], lo, b),
    ensures
        final(nn)@.len() == old(nn)@.len(),
        forall|o: int, q: int| 0 <= o < gm.len() && 0 <= q < na && q != j ==>
            #[trigger] final(nn)@[cix(o, q, na as int)] == old(nn)@[cix(o, q, na as int)],
        forall|x: int| gm.len() * na <= x < old(nn)@.len() ==> #[trigger] final(nn)@[x] == old(nn)@[x],
        ok ==> forall|o: int| 0 <= o < gm.len() ==>
            #[trigger] final(nn)@[cix(o, j as int, na as int)] as int == gnn(sh, ids, j as int, gm[o], lo, b + len),
    no_unwind
{
    let ghost a0 = nn@;
    let ghost nai = na as int;
    let ghost ji = j as int;
    let al = nn.len();
    let ll = nl.len();
    let mut t: usize = 0;
    proof {
        lemma_cix(gm.len() as int, nai);
    }
    while t < len
        invariant
            slots_in(sh, ids, b, len as int, st@, gm),
            gm_inj(gm),
            0 <= lo <= b,
            na == sh.na,
            nai == na as int,
            ji == j as int,
            j < na,
            null_src(sh, ids, ji, un, nl@),
            bx as int == b,
            un ==> b + len <= nl@.len(),
            gm.len() * na <= a0.len(),
            t <= len,
            a0 == old(nn)@,
            al == a0.len(),
            ll == nl@.len(),
            nn@.len() == a0.len(),
            forall|o: int, q: int| 0 <= o < gm.len() && 0 <= q < na && q != j ==> #[trigger] nn@[cix(o, q, nai)] == a0[cix(o, q, nai)],
            forall|x: int| gm.len() * na <= x < a0.len() ==> #[trigger] nn@[x] == a0[x],
            forall|o: int| 0 <= o < gm.len() ==> #[trigger] nn@[cix(o, ji, nai)] as int == gnn(sh, ids, ji, gm[o], lo, b + t),
        decreases len - t,
    {
        let s = st[t];
        proof {
            assert(slot_ok(sh, ids, b, st@, gm, t as int));
        }
        if s != SKIP {
            proof {
                assert((st@[t as int] as int) < gm.len());
                lemma_cell_in(s as int, ji, nai, gm.len() as int);
                lemma_null_src(sh, ids, ji, un, nl@, b + t);
            }
            let isnull = un && nl[bx + t] == NULL_ID;
            if !isnull {
                let c = s * na + j;
                let y = nn[c];
                if y == i64::MAX {
                    return false;
                }
                nn[c] = y + 1;
            }
            proof {
                let r = b + t;
                let g = gm[s as int];
                assert(gidx(sh, rtup(ids, r)) == Some(g));
                assert(isnull == anull(sh, ji, rtup(ids, r)));
                assert forall|o: int| 0 <= o < gm.len() implies #[trigger] nn@[cix(o, ji, nai)] as int == gnn(sh, ids, ji, gm[o], lo, b + (t + 1)) by {
                    lemma_cell_in(o, ji, nai, gm.len() as int);
                    if o != s as int {
                        assert(gm[o] != g);
                        lemma_cell_ne(o, ji, s as int, ji, nai);
                        assert(!ing(sh, ids, gm[o], r));
                    } else {
                        assert(ing(sh, ids, g, r));
                    }
                }
                assert forall|o: int, q: int| 0 <= o < gm.len() && 0 <= q < na && q != j implies #[trigger] nn@[cix(o, q, nai)] == a0[cix(o, q, nai)] by {
                    lemma_cell_in(o, q, nai, gm.len() as int);
                    lemma_cell_ne(o, q, s as int, ji, nai);
                }
            }
        } else {
            proof {
                lemma_skip(sh, ids, b, st@, gm, t as int);
                assert forall|o: int| 0 <= o < gm.len() implies #[trigger] nn@[cix(o, ji, nai)] as int == gnn(sh, ids, ji, gm[o], lo, b + (t + 1)) by {
                    assert(!ing(sh, ids, gm[o], b + t));
                }
            }
        }
        t = t + 1;
    }
    true
}

/// MIN / MAX cells of aggregate `j` (`op` 2 / 3) with their non-NULL counts: every tuple with a non-NULL argument
/// updates its entry's extremum and count (`false`: an overflow).
pub fn pass_ext(st: &Vec<usize>, len: usize, v: &Vec<i128>, nl: &Vec<u32>, un: bool, acc: &mut Vec<i128>, nn: &mut Vec<i64>,
    na: usize, j: usize, op: u8, Ghost(sh): Ghost<Shape>, Ghost(ids): Ghost<Seq<Seq<u32>>>, Ghost(lo): Ghost<int>,
    Ghost(b): Ghost<int>, bx: usize, Ghost(gm): Ghost<Seq<int>>) -> (ok: bool)
    requires
        slots_in(sh, ids, b, len as int, st@, gm),
        gm_inj(gm),
        0 <= lo <= b,
        na == sh.na,
        j < na,
        sh.ops@.len() == na,
        sh.ops@[j as int] == op,
        op == 2 || op == 3,
        null_src(sh, ids, j as int, un, nl@),
        bx as int == b,
        un ==> b + len <= nl@.len(),
        gm.len() * na <= old(acc)@.len(),
        gm.len() * na <= old(nn)@.len(),
        len <= v@.len(),
        forall|t: int| 0 <= t < len && st@[t] != SKIP ==> #[trigger] val_at(sh, ids, j as int, b, t, v@[t] as int),
        forall|o: int| 0 <= o < gm.len() ==> #[trigger] old(acc)@[cix(o, j as int, na as int)] as int == gacc(sh, ids, j as int, gm[o], lo, b),
        forall|o: int| 0 <= o < gm.len() ==> #[trigger] old(nn)@[cix(o, j as int, na as int)] as int == gnn(sh, ids, j as int, gm[o], lo, b),
    ensures
        final(acc)@.len() == old(acc)@.len(),
        final(nn)@.len() == old(nn)@.len(),
        forall|o: int, q: int| 0 <= o < gm.len() && 0 <= q < na && q != j ==>
            #[trigger] final(acc)@[cix(o, q, na as int)] == old(acc)@[cix(o, q, na as int)],
        forall|o: int, q: int| 0 <= o < gm.len() && 0 <= q < na && q != j ==>
            #[trigger] final(nn)@[cix(o, q, na as int)] == old(nn)@[cix(o, q, na as int)],
        forall|x: int| gm.len() * na <= x < old(acc)@.len() ==> #[trigger] final(acc)@[x] == old(acc)@[x],
        forall|x: int| gm.len() * na <= x < old(nn)@.len() ==> #[trigger] final(nn)@[x] == old(nn)@[x],
        ok ==> forall|o: int| 0 <= o < gm.len() ==>
            #[trigger] final(acc)@[cix(o, j as int, na as int)] as int == gacc(sh, ids, j as int, gm[o], lo, b + len),
        ok ==> forall|o: int| 0 <= o < gm.len() ==>
            #[trigger] final(nn)@[cix(o, j as int, na as int)] as int == gnn(sh, ids, j as int, gm[o], lo, b + len),
    no_unwind
{
    let ghost a0 = acc@;
    let ghost n0 = nn@;
    let ghost nai = na as int;
    let ghost ji = j as int;
    let al = acc.len();
    let nnl = nn.len();
    let ll = nl.len();
    let mut t: usize = 0;
    proof {
        lemma_cix(gm.len() as int, nai);
    }
    while t < len
        invariant
            slots_in(sh, ids, b, len as int, st@, gm),
            gm_inj(gm),
            0 <= lo <= b,
            na == sh.na,
            nai == na as int,
            ji == j as int,
            j < na,
            sh.ops@.len() == na,
            sh.ops@[ji] == op,
            op == 2 || op == 3,
            null_src(sh, ids, ji, un, nl@),
            bx as int == b,
            un ==> b + len <= nl@.len(),
            gm.len() * na <= a0.len(),
            gm.len() * na <= n0.len(),
            len <= v@.len(),
            forall|t2: int| 0 <= t2 < len && st@[t2] != SKIP ==> #[trigger] val_at(sh, ids, ji, b, t2, v@[t2] as int),
            t <= len,
            a0 == old(acc)@,
            n0 == old(nn)@,
            al == a0.len(),
            nnl == n0.len(),
            ll == nl@.len(),
            acc@.len() == a0.len(),
            nn@.len() == n0.len(),
            forall|o: int, q: int| 0 <= o < gm.len() && 0 <= q < na && q != j ==> #[trigger] acc@[cix(o, q, nai)] == a0[cix(o, q, nai)],
            forall|o: int, q: int| 0 <= o < gm.len() && 0 <= q < na && q != j ==> #[trigger] nn@[cix(o, q, nai)] == n0[cix(o, q, nai)],
            forall|x: int| gm.len() * na <= x < a0.len() ==> #[trigger] acc@[x] == a0[x],
            forall|x: int| gm.len() * na <= x < n0.len() ==> #[trigger] nn@[x] == n0[x],
            forall|o: int| 0 <= o < gm.len() ==> #[trigger] acc@[cix(o, ji, nai)] as int == gacc(sh, ids, ji, gm[o], lo, b + t),
            forall|o: int| 0 <= o < gm.len() ==> #[trigger] nn@[cix(o, ji, nai)] as int == gnn(sh, ids, ji, gm[o], lo, b + t),
        decreases len - t,
    {
        let s = st[t];
        proof {
            assert(slot_ok(sh, ids, b, st@, gm, t as int));
        }
        if s != SKIP {
            proof {
                assert((st@[t as int] as int) < gm.len());
                lemma_cell_in(s as int, ji, nai, gm.len() as int);
                lemma_null_src(sh, ids, ji, un, nl@, b + t);
            }
            let isnull = un && nl[bx + t] == NULL_ID;
            if !isnull {
                let c = s * na + j;
                let y = nn[c];
                if y == i64::MAX {
                    return false;
                }
                let x = v[t];
                let p = acc[c];
                let z = if op == 2 {
                    if y == 0 || x < p { x } else { p }
                } else {
                    if y == 0 || x > p { x } else { p }
                };
                acc[c] = z;
                nn[c] = y + 1;
            }
            proof {
                let r = b + t;
                let g = gm[s as int];
                assert(gidx(sh, rtup(ids, r)) == Some(g));
                assert(isnull == anull(sh, ji, rtup(ids, r)));
                assert(val_at(sh, ids, ji, b, t as int, v@[t as int] as int));
                assert forall|o: int| 0 <= o < gm.len() implies #[trigger] acc@[cix(o, ji, nai)] as int == gacc(sh, ids, ji, gm[o], lo, b + (t + 1))
                    && #[trigger] nn@[cix(o, ji, nai)] as int == gnn(sh, ids, ji, gm[o], lo, b + (t + 1)) by {
                    lemma_cell_in(o, ji, nai, gm.len() as int);
                    if o != s as int {
                        assert(gm[o] != g);
                        lemma_cell_ne(o, ji, s as int, ji, nai);
                        assert(!ing(sh, ids, gm[o], r));
                    } else {
                        assert(ing(sh, ids, g, r));
                    }
                }
                assert forall|o: int, q: int| 0 <= o < gm.len() && 0 <= q < na && q != j implies #[trigger] acc@[cix(o, q, nai)] == a0[cix(o, q, nai)]
                    && #[trigger] nn@[cix(o, q, nai)] == n0[cix(o, q, nai)] by {
                    lemma_cell_in(o, q, nai, gm.len() as int);
                    lemma_cell_ne(o, q, s as int, ji, nai);
                }
            }
        } else {
            proof {
                lemma_skip(sh, ids, b, st@, gm, t as int);
                assert forall|o: int| 0 <= o < gm.len() implies #[trigger] acc@[cix(o, ji, nai)] as int == gacc(sh, ids, ji, gm[o], lo, b + (t + 1))
                    && #[trigger] nn@[cix(o, ji, nai)] as int == gnn(sh, ids, ji, gm[o], lo, b + (t + 1)) by {
                    assert(!ing(sh, ids, gm[o], b + t));
                }
            }
        }
        t = t + 1;
    }
    true
}


// =========================================================================================== one block

pub open spec fn argdef(sh: Shape, ids: Seq<Seq<u32>>, j: int, r: int) -> bool {
    anull(sh, j, rtup(ids, r)) || nx_spec(sh.exprs@[j], rtup(ids, r)) is Some
}

/// A COUNT over a bare column of a NULL-padded input needs no values, only that every tuple's id of that input is
/// NULL padding or a row of the column (a sequential test of the id list instead of a gather of the column).
fn ids_def(sh: &Shape, j: usize, ids: &Vec<Vec<u32>>, k: usize, cl: usize, b: usize, len: usize, Ghost(nr): Ghost<int>) -> (ok: bool)
    requires
        shape_wf(*sh),
        j < sh.na,
        ids_ok(idv(ids@), nr),
        nr <= usize::MAX,
        b + len <= nr,
        k < ids@.len(),
        sh.anul@[j as int],
        sh.exprs@[j as int] matches NExpr::Col { k: k2, col: _, len: l2 } && k2 == k && l2 == cl,
    ensures
        ok ==> forall|t: int| 0 <= t < len ==> #[trigger] argdef(*sh, idv(ids@), j as int, b + t),
    no_unwind
{
    let ghost iv = idv(ids@);
    let l: &Vec<u32> = &ids[k];
    proof {
        assert(iv[k as int] == l@);
        assert(l@.len() == nr);
    }
    let mut t: usize = 0;
    while t < len
        invariant
            t <= len,
            b + len <= nr,
            iv == idv(ids@),
            ids_ok(iv, nr),
            nr <= usize::MAX,
            k < ids@.len(),
            l@ == iv[k as int],
            l@.len() == nr,
            sh.anul@[j as int],
            sh.exprs@[j as int] matches NExpr::Col { k: k2, col: _, len: l2 } && k2 == k && l2 == cl,
            forall|t2: int| 0 <= t2 < t ==> #[trigger] argdef(*sh, iv, j as int, b + t2),
        decreases len - t,
    {
        let id = l[b + t];
        if id != NULL_ID && id as usize >= cl {
            return false;
        }
        proof {
            let tup = rtup(iv, b + t);
            assert(tup[k as int] == id);
            assert(argdef(*sh, iv, j as int, b + t));
        }
        t = t + 1;
    }
    true
}

/// The values of aggregate `j`'s argument on tuples `b .. b + len`: column-wise in `i64` into `stk[0 .. len]`
/// (`Some(true)`), else into `vals[0 .. len]` (`Some(false)`: a NULL-aware column, or per tuple in `i128`); `None`: a
/// tuple without its argument.
pub fn eval_arg_blk(sh: &Shape, j: usize, ids: &Vec<Vec<u32>>, b: usize, len: usize, st: &Vec<usize>, dense: bool,
    tup: &mut Vec<u32>, stk: &mut Vec<i64>, vals: &mut Vec<i128>, Ghost(nr): Ghost<int>) -> (r: Option<bool>)
    requires
        shape_wf(*sh),
        j < sh.na,
        ids_ok(idv(ids@), nr),
        nr <= usize::MAX,
        b + len <= nr,
        len <= 1024,
        len <= st@.len(),
        old(tup)@.len() == ids@.len(),
        old(vals)@.len() == 1024,
    ensures
        final(tup)@.len() == ids@.len(),
        final(stk)@.len() == old(stk)@.len(),
        final(vals)@.len() == 1024,
        r == Some(true) ==> len <= final(stk)@.len()
            && forall|t: int| 0 <= t < len && st@[t] != SKIP ==> #[trigger] val_at(*sh, idv(ids@), j as int, b as int, t, final(stk)@[t] as int),
        r == Some(false) ==> forall|t: int| 0 <= t < len && st@[t] != SKIP ==>
            #[trigger] val_at(*sh, idv(ids@), j as int, b as int, t, final(vals)@[t] as int),
    no_unwind
{
    let ghost iv = idv(ids@);
    let ghost s = *sh;
    let ghost n = nr;
    let e = &sh.exprs[j];
    proof {
        assert(nx_wf(*e));
    }
    if sh.anul[j] {
        match e {
            NExpr::Col { k, col, len: cl } => {
                if *k >= ids.len() {
                    return None;
                }
                let l = &ids[*k];
                proof {
                    assert(iv[*k as int] == l@);
                    assert(l@.len() == n);
                }
                if !gather_vals(col, *cl, l, b, len, vals, 0) {
                    return None;
                }
                proof {
                    assert forall|t: int| 0 <= t < len implies #[trigger] val_at(s, iv, j as int, b as int, t, vals@[t] as int) by {
                        let tp = rtup(iv, b + t);
                        assert(tp.len() == ids@.len());
                        assert(tp[*k as int] == l@[b + t]);
                        assert(vals@[0 + t] == vals@[t]);
                        if l@[b + t] == NULL_ID {
                            assert(anull(s, j as int, tp));
                            assert(vals@[t] == 0);
                        } else {
                            assert(!anull(s, j as int, tp));
                            assert(nx_spec(s.exprs@[j as int], tp) == Some(vals@[t] as int));
                        }
                    }
                }
                return Some(false);
            },
            _ => {
                return None;
            },
        }
    }
    let sp = span_of(e);
    if dense && sp < SPAN_CAP && sp <= stk.len() {
        if blk_eval(e, ids, b, len, stk, 0, Ghost(n)) {
            proof {
                lemma_span_ge(*e);
                assert forall|t: int| 0 <= t < len implies #[trigger] val_at(s, iv, j as int, b as int, t, stk@[t] as int) by {
                    assert(nx_spec(*e, rtup(iv, b + t)) == Some(stk@[0 + t] as int));
                }
            }
            return Some(true);
        }
    }
    // per tuple, in i128
    let ghost v0 = vals@;
    let mut t: usize = 0;
    while t < len
        invariant
            s == *sh,
            shape_wf(s),
            iv == idv(ids@),
            ids_ok(iv, n),
            n == nr,
            nr <= usize::MAX,
            b + len <= n,
            j < s.na,
            *e == s.exprs@[j as int],
            !s.anul@[j as int],
            nx_wf(*e),
            len <= 1024,
            t <= len,
            tup@.len() == ids@.len(),
            vals@.len() == 1024,
            stk@.len() == old(stk)@.len(),
            len <= st@.len(),
            forall|u: int| 0 <= u < t && st@[u] != SKIP ==> #[trigger] val_at(s, iv, j as int, b as int, u, vals@[u] as int),
        decreases len - t,
    {
        if st[t] != SKIP {
            let _full = fill_tup(ids, b + t, tup, Ghost(n));
            let x = match fx_eval(e, tup) {
                Some(x) => x,
                None => {
                    return None;
                },
            };
            let ghost v1 = vals@;
            vals[t] = x;
            proof {
                assert forall|u: int| 0 <= u < t + 1 && st@[u] != SKIP implies #[trigger] val_at(s, iv, j as int, b as int, u, vals@[u] as int) by {
                    if u < t {
                        assert(vals@[u] == v1[u]);
                    }
                }
            }
        }
        t = t + 1;
    }
    Some(false)
}

fn widen(stk: &Vec<i64>, vals: &mut Vec<i128>, len: usize)
    requires len <= stk@.len(), len <= old(vals)@.len(),
    ensures
        final(vals)@.len() == old(vals)@.len(),
        forall|t: int| 0 <= t < len ==> #[trigger] final(vals)@[t] as int == stk@[t] as int,
    no_unwind
{
    let _vl = vals.len();
    let mut t: usize = 0;
    while t < len
        invariant
            len <= stk@.len(),
            len <= vals@.len(),
            vals@.len() == old(vals)@.len(),
            t <= len,
            forall|u: int| 0 <= u < t ==> #[trigger] vals@[u] as int == stk@[u] as int,
        decreases len - t,
    {
        vals[t] = stk[t] as i128;
        t = t + 1;
    }
}

/// Accumulate tuples `b .. b + len` of the list (slot `st[t]` for tuple `b + t`) into the entries: the counts, then
/// every aggregate, its argument evaluated for the block, then its cells (`false`: a tuple without an argument, or
/// an overflow).
#[verifier::spinoff_prover]
pub fn acc_block(sh: &Shape, ids: &Vec<Vec<u32>>, b: usize, len: usize, st: &Vec<usize>, dense: bool, tup: &mut Vec<u32>,
    stk: &mut Vec<i64>, vals: &mut Vec<i128>, cnt: &mut Vec<i64>, acc: &mut Vec<i128>, nn: &mut Vec<i64>,
    Ghost(lo): Ghost<int>, Ghost(gm): Ghost<Seq<int>>, Ghost(nr): Ghost<int>) -> (ok: bool)
    requires
        shape_wf(*sh),
        ids_ok(idv(ids@), nr),
        nr <= usize::MAX,
        0 <= lo <= b,
        b + len <= nr,
        len <= 1024,
        old(tup)@.len() == ids@.len(),
        old(vals)@.len() == 1024,
        !sh.nulls ==> forall|t: int| 0 <= t < len && st@[t] != SKIP ==> #[trigger] rfull(idv(ids@), b + t),
        slots_in(*sh, idv(ids@), b as int, len as int, st@, gm),
        ests(*sh, idv(ids@), lo, b as int, gm, old(cnt)@, old(acc)@, old(nn)@),
    ensures
        final(tup)@.len() == ids@.len(),
        final(stk)@.len() == old(stk)@.len(),
        final(vals)@.len() == 1024,
        final(cnt)@.len() == old(cnt)@.len(),
        final(acc)@.len() == old(acc)@.len(),
        final(nn)@.len() == old(nn)@.len(),
        forall|x: int| gm.len() <= x < old(cnt)@.len() ==> #[trigger] final(cnt)@[x] == old(cnt)@[x],
        forall|x: int| gm.len() * sh.na <= x < old(acc)@.len() ==> #[trigger] final(acc)@[x] == old(acc)@[x],
        forall|x: int| nnlen(*sh, gm.len() as int) <= x < old(nn)@.len() ==> #[trigger] final(nn)@[x] == old(nn)@[x],
        ok ==> ests(*sh, idv(ids@), lo, b + len, gm, final(cnt)@, final(acc)@, final(nn)@),
        ok && (forall|t: int| 0 <= t < len ==> #[trigger] st@[t] != SKIP) ==>
            forall|r: int| b <= r < b + len ==> #[trigger] rgin(*sh, idv(ids@), gm, r),
    no_unwind
{
    let ghost iv = idv(ids@);
    let ghost s = *sh;
    let ghost (c0, a0, n0) = (cnt@, acc@, nn@);
    let ghost m = gm.len() as int;
    let ghost bi = b as int;
    let ghost e2 = bi + len;
    let na = sh.na;
    let ghost nai = na as int;
    let vc = sh.vc;
    proof {
        lemma_cix(m, nai);
        assert forall|o: int| 0 <= o < m implies #[trigger] c0[o] as int == gcount(s, iv, gm[o], lo, bi) by {
            assert(cells_at(s, iv, lo, bi, c0, a0, n0, o, gm[o]));
        }
    }
    if !pass_count(st, len, cnt, Ghost(s), Ghost(iv), Ghost(lo), Ghost(bi), Ghost(gm)) {
        return false;
    }
    let nin = ids.len();
    let mut j: usize = 0;
    while j < na
        invariant
            s == *sh,
            shape_wf(s),
            iv == idv(ids@),
            ids_ok(iv, nr),
            nr <= usize::MAX,
            0 <= lo <= bi,
            bi == b as int,
            e2 == bi + len,
            b + len <= nr,
            len <= 1024,
            na == s.na,
            nai == na as int,
            vc == s.vc,
            nin == ids@.len(),
            m == gm.len(),
            c0 == old(cnt)@,
            a0 == old(acc)@,
            n0 == old(nn)@,
            j <= na,
            tup@.len() == ids@.len(),
            vals@.len() == 1024,
            stk@.len() == old(stk)@.len(),
            slots_in(s, iv, bi, len as int, st@, gm),
            ests(s, iv, lo, bi, gm, c0, a0, n0),
            cnt@.len() == c0.len(),
            acc@.len() == a0.len(),
            nn@.len() == n0.len(),
            forall|x: int| m <= x < c0.len() ==> #[trigger] cnt@[x] == c0[x],
            forall|o: int| 0 <= o < m ==> #[trigger] cnt@[o] as int == gcount(s, iv, gm[o], lo, e2),
            forall|x: int| m * na <= x < a0.len() ==> #[trigger] acc@[x] == a0[x],
            forall|x: int| nnlen(s, m) <= x < n0.len() ==> #[trigger] nn@[x] == n0[x],
            forall|o: int, q: int| 0 <= o < m && 0 <= q < j ==> #[trigger] acc@[cix(o, q, nai)] as int == gacc(s, iv, q, gm[o], lo, e2),
            forall|o: int, q: int| 0 <= o < m && j <= q < na ==> #[trigger] acc@[cix(o, q, nai)] == a0[cix(o, q, nai)],
            vc ==> forall|o: int, q: int| 0 <= o < m && 0 <= q < j ==> #[trigger] nn@[cix(o, q, nai)] as int == gnn(s, iv, q, gm[o], lo, e2),
            vc ==> forall|o: int, q: int| 0 <= o < m && j <= q < na ==> #[trigger] nn@[cix(o, q, nai)] == n0[cix(o, q, nai)],
            forall|q: int, t: int| 0 <= q < j && 0 <= t < len && st@[t] != SKIP ==> #[trigger] argdef(s, iv, q, bi + t),
        decreases na - j,
    {
        let ghost (a1, n1) = (acc@, nn@);
        let ghost ji = j as int;
        proof {
            assert forall|o: int| 0 <= o < m implies #[trigger] a1[cix(o, ji, nai)] as int == gacc(s, iv, ji, gm[o], lo, bi) by {
                assert(cells_at(s, iv, lo, bi, c0, a0, n0, o, gm[o]));
                assert(a1[cix(o, ji, nai)] == a0[cix(o, ji, nai)]);
            }
            if vc {
                assert forall|o: int| 0 <= o < m implies #[trigger] n1[cix(o, ji, nai)] as int == gnn(s, iv, ji, gm[o], lo, bi) by {
                    assert(cells_at(s, iv, lo, bi, c0, a0, n0, o, gm[o]));
                    assert(n1[cix(o, ji, nai)] == n0[cix(o, ji, nai)]);
                }
                assert(m * na <= n0.len());
            }
        }
        let op = sh.ops[j];
        let e = &sh.exprs[j];
        let isconst = match e {
            NExpr::Const(_) => true,
            _ => false,
        };
        // the argument's values (none needed for a constant COUNT argument)
        let mut vk: u8 = 0;
        // a COUNT of a bare column of a NULL-padded input: only the ids are tested
        let skipv = op == 4 && sh.anul[j] && match e {
            NExpr::Col { k, col: _, len: cl } => *k < nin && ids_def(sh, j, ids, *k, *cl, b, len, Ghost(nr)),
            _ => false,
        };
        if !((op == 0 || op == 4) && isconst) && !skipv {
            match eval_arg_blk(sh, j, ids, b, len, st, dense, tup, stk, vals, Ghost(nr)) {
                None => {
                    return false;
                },
                Some(true) => {
                    vk = 1;
                },
                Some(false) => {
                    vk = 2;
                },
            }
        }
        proof {
            assert forall|t: int| 0 <= t < len && st@[t] != SKIP implies #[trigger] argdef(s, iv, ji, bi + t) by {
                if vk == 1 {
                    assert(val_at(s, iv, ji, bi, t, stk@[t] as int));
                } else if vk == 2 {
                    assert(val_at(s, iv, ji, bi, t, vals@[t] as int));
                } else if !skipv {
                    assert(isconst);
                }
            }
        }
        // where the argument can be NULL: the id list of its column's input
        let mut un = false;
        let mut nl: &Vec<u32> = &*tup;
        if sh.anul[j] {
            match e {
                NExpr::Col { k, col, len: cl } => {
                    if *k < nin {
                        un = true;
                        nl = &ids[*k];
                        proof {
                            assert(nl@ == iv[*k as int]);
                            assert(nl@.len() == nr);
                        }
                    }
                },
                _ => {},
            }
        }
        proof {
            assert(null_src(s, iv, ji, un, nl@));
        }
        let mut ok = true;
        if vc {
            if op == 2 || op == 3 {
                if vk == 1 {
                    widen(stk, vals, len);
                    proof {
                        assert forall|t: int| 0 <= t < len && st@[t] != SKIP implies #[trigger] val_at(s, iv, ji, bi, t, vals@[t] as int) by {
                            assert(val_at(s, iv, ji, bi, t, stk@[t] as int));
                        }
                    }
                }
                ok = pass_ext(st, len, vals, nl, un, acc, nn, na, j, op, Ghost(s), Ghost(iv), Ghost(lo), Ghost(bi), b, Ghost(gm));
            } else {
                ok = pass_nn(st, len, nl, un, nn, na, j, Ghost(s), Ghost(iv), Ghost(lo), Ghost(bi), b, Ghost(gm));
                if ok && op == 1 {
                    if vk == 1 {
                        ok = pass_sum64(st, len, stk, acc, na, j, Ghost(s), Ghost(iv), Ghost(lo), Ghost(bi), Ghost(gm));
                    } else {
                        ok = pass_sum128(st, len, vals, acc, na, j, Ghost(s), Ghost(iv), Ghost(lo), Ghost(bi), Ghost(gm));
                    }
                }
            }
        } else {
            if op == 1 {
                if vk == 1 {
                    ok = pass_sum64(st, len, stk, acc, na, j, Ghost(s), Ghost(iv), Ghost(lo), Ghost(bi), Ghost(gm));
                } else {
                    ok = pass_sum128(st, len, vals, acc, na, j, Ghost(s), Ghost(iv), Ghost(lo), Ghost(bi), Ghost(gm));
                }
            } else if op == 2 || op == 3 {
                ok = false;
            }
        }
        if !ok {
            return false;
        }
        proof {
            if !(op == 1 || op == 2 || op == 3) {
                assert forall|o: int| 0 <= o < m implies #[trigger] acc@[cix(o, ji, nai)] as int == gacc(s, iv, ji, gm[o], lo, e2) by {
                    lemma_gacc_none(s, iv, ji, gm[o], lo, bi);
                    lemma_gacc_none(s, iv, ji, gm[o], lo, e2);
                }
            }
            assert forall|o: int, q: int| 0 <= o < m && 0 <= q < j + 1 implies #[trigger] acc@[cix(o, q, nai)] as int == gacc(s, iv, q, gm[o], lo, e2) by {
                if q < ji {
                    assert(acc@[cix(o, q, nai)] == a1[cix(o, q, nai)]);
                }
            }
            assert forall|o: int, q: int| 0 <= o < m && j + 1 <= q < na implies #[trigger] acc@[cix(o, q, nai)] == a0[cix(o, q, nai)] by {
                assert(acc@[cix(o, q, nai)] == a1[cix(o, q, nai)]);
            }
            if vc {
                assert forall|o: int, q: int| 0 <= o < m && 0 <= q < j + 1 implies #[trigger] nn@[cix(o, q, nai)] as int == gnn(s, iv, q, gm[o], lo, e2) by {
                    if q < ji {
                        assert(nn@[cix(o, q, nai)] == n1[cix(o, q, nai)]);
                    }
                }
                assert forall|o: int, q: int| 0 <= o < m && j + 1 <= q < na implies #[trigger] nn@[cix(o, q, nai)] == n0[cix(o, q, nai)] by {
                    assert(nn@[cix(o, q, nai)] == n1[cix(o, q, nai)]);
                }
            }
            assert forall|q: int, t: int| 0 <= q < j + 1 && 0 <= t < len && st@[t] != SKIP implies #[trigger] argdef(s, iv, q, bi + t) by {}
        }
        j = j + 1;
    }
    proof {
        assert forall|r: int| lo <= r < e2 implies #[trigger] rsel(s, iv, gm, r) by {
            if r < bi {
                assert(rsel(s, iv, gm, r));
            } else {
                let t = r - bi;
                assert(slot_ok(s, iv, bi, st@, gm, t));
                if rgin(s, iv, gm, r) {
                    if st@[t] == SKIP {
                        assert(!gin(gm, gidx(s, rtup(iv, bi + t))->Some_0));
                    }
                    assert((st@[t] as int) < m && gidx(s, rtup(iv, bi + t)) == Some(gm[st@[t] as int]));
                    if !s.nulls {
                        assert(rfull(iv, bi + t));
                    }
                    assert forall|q: int| 0 <= q < s.na implies anull(s, q, rtup(iv, r)) || #[trigger] nx_spec(s.exprs@[q], rtup(iv, r)) is Some by {
                        assert(argdef(s, iv, q, bi + t));
                    }
                    assert(rgood(s, iv, r));
                }
            }
        }
        if forall|t: int| 0 <= t < len ==> #[trigger] st@[t] != SKIP {
            assert forall|r: int| bi <= r < e2 implies #[trigger] rgin(s, iv, gm, r) by {
                let t = r - bi;
                assert(slot_ok(s, iv, bi, st@, gm, t));
                assert(st@[t] != SKIP);
                let o = st@[t] as int;
                assert(o < m && gidx(s, rtup(iv, bi + t)) == Some(gm[o]));
                assert(gm[o] == gidx(s, rtup(iv, r))->Some_0);
            }
        }
        assert forall|o: int| 0 <= o < m implies #[trigger] cells_at(s, iv, lo, e2, cnt@, acc@, nn@, o, gm[o]) by {
            assert forall|q: int| 0 <= q < s.na implies #[trigger] acc@[cix(o, q, nai)] as int == gacc(s, iv, q, gm[o], lo, e2) by {}
            if vc {
                assert forall|q: int| 0 <= q < s.na implies #[trigger] nn@[cix(o, q, nai)] as int == gnn(s, iv, q, gm[o], lo, e2) by {}
            }
        }
    }
    true
}


// =========================================================================================== windows

proof fn lemma_arr_est(sh: Shape, ids: Seq<Seq<u32>>, lo: int, hi: int, gb: int, w: int, cnt: Seq<i64>, acc: Seq<i128>, nn: Seq<i64>)
    requires arr_ok(sh, ids, lo, hi, gb, w, cnt, acc, nn),
    ensures est(sh, ids, lo, hi, win_gm(gb, w), cnt, acc, nn),
{
    let gm = win_gm(gb, w);
    assert forall|r: int| lo <= r < hi implies #[trigger] rgin(sh, ids, gm, r) by {
        assert(inwin(sh, ids, r, gb, w));
        let o = gidx(sh, rtup(ids, r))->Some_0 - gb;
        assert(gm[o] == gidx(sh, rtup(ids, r))->Some_0);
    }
    assert forall|o: int| 0 <= o < gm.len() implies #[trigger] cells_at(sh, ids, lo, hi, cnt, acc, nn, o, gm[o]) by {
        assert(cells_at(sh, ids, lo, hi, cnt, acc, nn, o, gb + o));
    }
}

proof fn lemma_est_arr(sh: Shape, ids: Seq<Seq<u32>>, lo: int, hi: int, gb: int, w: int, cnt: Seq<i64>, acc: Seq<i128>, nn: Seq<i64>)
    requires
        est(sh, ids, lo, hi, win_gm(gb, w), cnt, acc, nn),
        0 <= gb, 1 <= w, gb + w <= sh.ng,
        cnt.len() == w, acc.len() == w * sh.na, nn.len() == nnlen(sh, w),
    ensures arr_ok(sh, ids, lo, hi, gb, w, cnt, acc, nn),
{
    let gm = win_gm(gb, w);
    assert forall|r: int| lo <= r < hi implies #[trigger] inwin(sh, ids, r, gb, w) by {
        assert(rgin(sh, ids, gm, r));
        let o = choose|o: int| 0 <= o < gm.len() && #[trigger] gm[o] == gidx(sh, rtup(ids, r))->Some_0;
    }
    assert forall|t: int| 0 <= t < w implies #[trigger] cells_at(sh, ids, lo, hi, cnt, acc, nn, t, gb + t) by {
        assert(cells_at(sh, ids, lo, hi, cnt, acc, nn, t, gm[t]));
    }
}

/// The slots of the block's tuples in the window `gb .. gb + w` (`false`: a group outside it).
fn slots_win(gix: &Vec<usize>, len: usize, gb: usize, w: usize, st: &mut Vec<usize>, Ghost(sh): Ghost<Shape>,
    Ghost(ids): Ghost<Seq<Seq<u32>>>, Ghost(b): Ghost<int>) -> (ok: bool)
    requires
        len <= 1024,
        gix@.len() == 1024,
        old(st)@.len() == 1024,
        forall|t: int| 0 <= t < len ==> #[trigger] gidx(sh, rtup(ids, b + t)) == Some(gix@[t] as int),
    ensures
        final(st)@.len() == 1024,
        ok ==> slots_in(sh, ids, b, len as int, final(st)@, win_gm(gb as int, w as int)),
        ok ==> forall|t: int| 0 <= t < len ==> #[trigger] final(st)@[t] != SKIP,
    no_unwind
{
    let ghost gm = win_gm(gb as int, w as int);
    let mut t: usize = 0;
    while t < len
        invariant
            len <= 1024,
            gix@.len() == 1024,
            st@.len() == 1024,
            gm == win_gm(gb as int, w as int),
            forall|t2: int| 0 <= t2 < len ==> #[trigger] gidx(sh, rtup(ids, b + t2)) == Some(gix@[t2] as int),
            t <= len,
            forall|u: int| 0 <= u < t ==> (#[trigger] st@[u] as int) < gm.len() && gidx(sh, rtup(ids, b + u)) == Some(gm[st@[u] as int])
                && st@[u] < w,
        decreases len - t,
    {
        let g = gix[t];
        if g < gb || g - gb >= w {
            return false;
        }
        st[t] = g - gb;
        proof {
            assert(gidx(sh, rtup(ids, b + t)) == Some(gix@[t as int] as int));
            assert(gm[st@[t as int] as int] == g as int);
        }
        t = t + 1;
    }
    proof {
        assert forall|u: int| 0 <= u < len implies #[trigger] slot_ok(sh, ids, b, st@, gm, u) by {
            assert(st@[u] < w);
            assert(st@[u] != SKIP);
        }
        assert forall|u: int| 0 <= u < len implies #[trigger] st@[u] != SKIP by {
            assert(st@[u] < w);
        }
    }
    true
}

/// Rows `lo .. hi` into window arrays over the dense groups `gb .. gb + w`, block by block: the block's group
/// indices, slots and accumulation (`false`: a row that cannot be accumulated, a group outside the window, or an
/// overflow).
#[verifier::spinoff_prover]
pub fn acc_rows_win(sh: &Shape, ids: &Vec<Vec<u32>>, lo: usize, hi: usize, gb: usize, w: usize, tup: &mut Vec<u32>,
    gix: &mut Vec<usize>, st: &mut Vec<usize>, stk: &mut Vec<i64>, vals: &mut Vec<i128>, cnt: &mut Vec<i64>,
    acc: &mut Vec<i128>, nn: &mut Vec<i64>) -> (ok: bool)
    requires
        shape_wf(*sh),
        ids_ok(idv(ids@), sh.n as int),
        lo <= hi <= sh.n,
        old(tup)@.len() == ids@.len(),
        old(gix)@.len() == 1024,
        old(st)@.len() == 1024,
        old(vals)@.len() == 1024,
        arr_ok(*sh, idv(ids@), lo as int, lo as int, gb as int, w as int, old(cnt)@, old(acc)@, old(nn)@),
    ensures
        final(tup)@.len() == ids@.len(),
        final(gix)@.len() == 1024,
        final(st)@.len() == 1024,
        final(stk)@.len() == old(stk)@.len(),
        final(vals)@.len() == 1024,
        final(cnt)@.len() == w,
        final(acc)@.len() == w * sh.na,
        final(nn)@.len() == nnlen(*sh, w as int),
        ok ==> arr_ok(*sh, idv(ids@), lo as int, hi as int, gb as int, w as int, final(cnt)@, final(acc)@, final(nn)@),
    no_unwind
{
    let ghost iv = idv(ids@);
    let ghost s = *sh;
    let ghost gm = win_gm(gb as int, w as int);
    proof {
        lemma_arr_est(s, iv, lo as int, lo as int, gb as int, w as int, cnt@, acc@, nn@);
    }
    let mut b: usize = lo;
    while b < hi
        invariant
            s == *sh,
            shape_wf(s),
            iv == idv(ids@),
            ids_ok(iv, s.n as int),
            gm == win_gm(gb as int, w as int),
            lo <= b <= hi,
            hi <= s.n,
            0 <= gb,
            1 <= w,
            gb + w <= s.ng,
            tup@.len() == ids@.len(),
            gix@.len() == 1024,
            st@.len() == 1024,
            stk@.len() == old(stk)@.len(),
            vals@.len() == 1024,
            cnt@.len() == w,
            acc@.len() == w * s.na,
            nn@.len() == nnlen(s, w as int),
            est(s, iv, lo as int, b as int, gm, cnt@, acc@, nn@),
        decreases hi - b,
    {
        let len = if hi - b > BLK { BLK } else { hi - b };
        let full = if sh.nulls { true } else { blk_full(ids, b, len, Ghost(s.n as int)) };
        if !full {
            return false;
        }
        if !blk_groups(sh, ids, b, len, gix, Ghost(s.n as int)) {
            return false;
        }
        if !slots_win(gix, len, gb, w, st, Ghost(s), Ghost(iv), Ghost(b as int)) {
            return false;
        }
        proof {
            lemma_est_ests(s, iv, lo as int, b as int, gm, cnt@, acc@, nn@);
        }
        if !acc_block(sh, ids, b, len, st, true, tup, stk, vals, cnt, acc, nn, Ghost(lo as int), Ghost(gm), Ghost(s.n as int)) {
            return false;
        }
        proof {
            assert forall|r: int| lo <= r < b + len implies #[trigger] rgin(s, iv, gm, r) by {
                if r < b {
                }
            }
            lemma_ests_est(s, iv, lo as int, b + len, gm, cnt@, acc@, nn@);
        }
        b = b + len;
    }
    proof {
        lemma_est_arr(s, iv, lo as int, hi as int, gb as int, w as int, cnt@, acc@, nn@);
    }
    true
}

// =========================================================================================== run lists

pub open spec fn sorted_to(pos: Seq<usize>, m: int) -> bool {
    forall|o1: int, o2: int| 0 <= o1 < o2 < m ==> #[trigger] pos[o1] < #[trigger] pos[o2]
}

pub open spec fn slot_hit(st: Seq<usize>, len: int, o: int) -> bool {
    exists|t: int| 0 <= t < len && #[trigger] st[t] as int == o
}

/// The slots of the block's tuples in a run list of `m` entries: a tuple whose group is the last entry's continues
/// it, a larger group appends an entry (`(m2, false)`: a smaller group, or no room).
fn slots_run(gix: &Vec<usize>, len: usize, pos: &mut Vec<usize>, m: usize, st: &mut Vec<usize>, Ghost(sh): Ghost<Shape>,
    Ghost(ids): Ghost<Seq<Seq<u32>>>, Ghost(b): Ghost<int>) -> (r: (usize, bool))
    requires
        len <= 1024,
        gix@.len() == 1024,
        old(st)@.len() == 1024,
        m <= old(pos)@.len(),
        sorted_to(old(pos)@, m as int),
        forall|t: int| 0 <= t < len ==> #[trigger] gidx(sh, rtup(ids, b + t)) == Some(gix@[t] as int) && gix@[t] < sh.ng,
        forall|o: int| 0 <= o < m ==> #[trigger] old(pos)@[o] < sh.ng,
    ensures
        final(st)@.len() == 1024,
        final(pos)@.len() == old(pos)@.len(),
        m <= r.0 <= final(pos)@.len(),
        forall|o: int| 0 <= o < m ==> #[trigger] final(pos)@[o] == old(pos)@[o],
        r.1 ==> {
            &&& sorted_to(final(pos)@, r.0 as int)
            &&& slots_in(sh, ids, b, len as int, final(st)@, pgm(final(pos)@, r.0 as int))
            &&& forall|t: int| 0 <= t < len ==> #[trigger] final(st)@[t] != SKIP
            &&& forall|o: int| m <= o < r.0 ==> #[trigger] slot_hit(final(st)@, len as int, o)
            &&& forall|o: int| 0 <= o < r.0 ==> #[trigger] final(pos)@[o] < sh.ng
        },
    no_unwind
{
    let cap = pos.len();
    let ghost p0 = pos@;
    let mut k: usize = m;
    let mut t: usize = 0;
    while t < len
        invariant
            len <= 1024,
            gix@.len() == 1024,
            st@.len() == 1024,
            cap == pos@.len(),
            p0.len() == cap,
            p0 == old(pos)@,
            m <= k <= cap,
            forall|t2: int| 0 <= t2 < len ==> #[trigger] gidx(sh, rtup(ids, b + t2)) == Some(gix@[t2] as int) && gix@[t2] < sh.ng,
            forall|o: int| 0 <= o < m ==> #[trigger] pos@[o] == p0[o],
            forall|o: int| 0 <= o < k ==> #[trigger] pos@[o] < sh.ng,
            sorted_to(pos@, k as int),
            t <= len,
            forall|u: int| 0 <= u < t ==> (#[trigger] st@[u] as int) < k && gidx(sh, rtup(ids, b + u)) == Some(pos@[st@[u] as int] as int),
            forall|o: int| m <= o < k ==> #[trigger] slot_hit(st@, t as int, o),
        decreases len - t,
    {
        let g = gix[t];
        let ghost pz = pos@;
        let ghost sz = st@;
        proof {
            assert(gidx(sh, rtup(ids, b + t)) == Some(gix@[t as int] as int) && gix@[t as int] < sh.ng);
        }
        if k > 0 && pos[k - 1] == g {
            st[t] = k - 1;
        } else if k == 0 || pos[k - 1] < g {
            if k >= cap {
                return (k, false);
            }
            pos[k] = g;
            st[t] = k;
            proof {
                assert forall|o1: int, o2: int| 0 <= o1 < o2 < k + 1 implies #[trigger] pos@[o1] < #[trigger] pos@[o2] by {
                    if o2 == k as int {
                        if o1 < k - 1 {
                            assert(pz[o1] < pz[k - 1]);
                        }
                    } else {
                        assert(pz[o1] < pz[o2]);
                    }
                }
            }
            k = k + 1;
        } else {
            return (k, false);
        }
        proof {
            assert forall|u: int| 0 <= u < t + 1 implies (#[trigger] st@[u] as int) < k && gidx(sh, rtup(ids, b + u)) == Some(pos@[st@[u] as int] as int) by {
                if u < t {
                    assert(st@[u] == sz[u]);
                    assert(pos@[st@[u] as int] == pz[st@[u] as int]);
                }
            }
            assert forall|o: int| m <= o < k implies #[trigger] slot_hit(st@, t + 1, o) by {
                if o < k - 1 || st@[t as int] as int != o {
                    if slot_hit(sz, t as int, o) {
                        let u = choose|u: int| 0 <= u < t && #[trigger] sz[u] as int == o;
                        assert(st@[u] == sz[u]);
                    } else {
                        assert(st@[t as int] as int == o);
                    }
                } else {
                    assert(st@[t as int] as int == o);
                }
            }
        }
        t = t + 1;
    }
    proof {
        let gm = pgm(pos@, k as int);
        assert forall|u: int| 0 <= u < len implies #[trigger] slot_ok(sh, ids, b, st@, gm, u) by {
            assert((st@[u] as int) < k);
            assert(st@[u] != SKIP);
        }
        assert forall|u: int| 0 <= u < len implies #[trigger] st@[u] != SKIP by {
            assert((st@[u] as int) < k);
        }
    }
    (k, true)
}

/// Rows `lo .. hi` as a run list into zeroed arrays of `pos.len()` entries (`(m, true)`: `m` entries; `false`: a
/// group below the last one, a row that cannot be accumulated, or an overflow).
#[verifier::spinoff_prover]
pub fn acc_rows_run(sh: &Shape, ids: &Vec<Vec<u32>>, lo: usize, hi: usize, tup: &mut Vec<u32>, gix: &mut Vec<usize>,
    st: &mut Vec<usize>, stk: &mut Vec<i64>, vals: &mut Vec<i128>, pos: &mut Vec<usize>, cnt: &mut Vec<i64>,
    acc: &mut Vec<i128>, nn: &mut Vec<i64>) -> (r: (usize, bool))
    requires
        shape_wf(*sh),
        ids_ok(idv(ids@), sh.n as int),
        lo <= hi <= sh.n,
        old(tup)@.len() == ids@.len(),
        old(gix)@.len() == 1024,
        old(st)@.len() == 1024,
        old(vals)@.len() == 1024,
        old(cnt)@.len() == old(pos)@.len(),
        old(acc)@.len() == old(pos)@.len() * sh.na,
        old(nn)@.len() == nnlen(*sh, old(pos)@.len() as int),
        zeros_i64(old(cnt)@),
        zeros_i128(old(acc)@),
        zeros_i64(old(nn)@),
    ensures
        final(tup)@.len() == ids@.len(),
        final(gix)@.len() == 1024,
        final(st)@.len() == 1024,
        final(stk)@.len() == old(stk)@.len(),
        final(vals)@.len() == 1024,
        final(pos)@.len() == old(pos)@.len(),
        final(cnt)@.len() == old(cnt)@.len(),
        final(acc)@.len() == old(acc)@.len(),
        final(nn)@.len() == old(nn)@.len(),
        r.1 ==> cmp_ok(*sh, idv(ids@), lo as int, hi as int, final(pos)@, final(cnt)@, final(acc)@, final(nn)@, r.0 as int),
        r.1 ==> tail_zero(*sh, final(cnt)@, final(acc)@, final(nn)@, r.0 as int),
    no_unwind
{
    acc_rows_run_n(sh, ids, lo, hi, tup, gix, st, stk, vals, pos, cnt, acc, nn, Ghost(sh.n as int))
}

/// `acc_rows_run` over id lists of `nr` ids (not necessarily the shape's row count, e.g. a task's own lists).
#[verifier::spinoff_prover]
pub fn acc_rows_run_n(sh: &Shape, ids: &Vec<Vec<u32>>, lo: usize, hi: usize, tup: &mut Vec<u32>, gix: &mut Vec<usize>,
    st: &mut Vec<usize>, stk: &mut Vec<i64>, vals: &mut Vec<i128>, pos: &mut Vec<usize>, cnt: &mut Vec<i64>,
    acc: &mut Vec<i128>, nn: &mut Vec<i64>, Ghost(nr): Ghost<int>) -> (r: (usize, bool))
    requires
        shape_wf(*sh),
        ids_ok(idv(ids@), nr),
        nr <= usize::MAX,
        lo <= hi <= nr,
        old(tup)@.len() == ids@.len(),
        old(gix)@.len() == 1024,
        old(st)@.len() == 1024,
        old(vals)@.len() == 1024,
        old(cnt)@.len() == old(pos)@.len(),
        old(acc)@.len() == old(pos)@.len() * sh.na,
        old(nn)@.len() == nnlen(*sh, old(pos)@.len() as int),
        zeros_i64(old(cnt)@),
        zeros_i128(old(acc)@),
        zeros_i64(old(nn)@),
    ensures
        final(tup)@.len() == ids@.len(),
        final(gix)@.len() == 1024,
        final(st)@.len() == 1024,
        final(stk)@.len() == old(stk)@.len(),
        final(vals)@.len() == 1024,
        final(pos)@.len() == old(pos)@.len(),
        final(cnt)@.len() == old(cnt)@.len(),
        final(acc)@.len() == old(acc)@.len(),
        final(nn)@.len() == old(nn)@.len(),
        r.1 ==> cmp_ok(*sh, idv(ids@), lo as int, hi as int, final(pos)@, final(cnt)@, final(acc)@, final(nn)@, r.0 as int),
        r.1 ==> tail_zero(*sh, final(cnt)@, final(acc)@, final(nn)@, r.0 as int),
    no_unwind
{
    let ghost iv = idv(ids@);
    let ghost s = *sh;
    let ghost na = sh.na as int;
    let cap = pos.len();
    let ghost capi = cap as int;
    let mut m: usize = 0;
    proof {
        let gm = pgm(pos@, 0);
        assert(gm.len() == 0);
        assert(0 * na == 0);
        assert(nnlen(s, 0) == 0);
        assert(est(s, iv, lo as int, lo as int, gm, cnt@, acc@, nn@));
    }
    let mut b: usize = lo;
    while b < hi
        invariant
            s == *sh,
            shape_wf(s),
            iv == idv(ids@),
            ids_ok(iv, nr),
            nr <= usize::MAX,
            na == s.na as int,
            capi == cap as int,
            cap == old(pos)@.len(),
            old(cnt)@.len() == cap,
            old(acc)@.len() == cap * na,
            old(nn)@.len() == nnlen(s, capi),
            lo <= b <= hi,
            hi <= nr,
            tup@.len() == ids@.len(),
            gix@.len() == 1024,
            st@.len() == 1024,
            stk@.len() == old(stk)@.len(),
            vals@.len() == 1024,
            pos@.len() == cap,
            cnt@.len() == cap,
            acc@.len() == cap * na,
            nn@.len() == nnlen(s, capi),
            m <= cap,
            sorted_to(pos@, m as int),
            forall|o: int| 0 <= o < m ==> #[trigger] pos@[o] < s.ng && cnt@[o] > 0,
            est(s, iv, lo as int, b as int, pgm(pos@, m as int), cnt@, acc@, nn@),
            forall|x: int| m <= x < cap ==> #[trigger] cnt@[x] == 0,
            forall|x: int| m * na <= x < cap * na ==> #[trigger] acc@[x] == 0,
            forall|x: int| nnlen(s, m as int) <= x < nnlen(s, capi) ==> #[trigger] nn@[x] == 0,
        decreases hi - b,
    {
        let len = if hi - b > BLK { BLK } else { hi - b };
        let full = if sh.nulls { true } else { blk_full(ids, b, len, Ghost(nr)) };
        if !full {
            return (m, false);
        }
        if !blk_groups(sh, ids, b, len, gix, Ghost(nr)) {
            return (m, false);
        }
        let ghost (p0, c0, a0, n0) = (pos@, cnt@, acc@, nn@);
        let ghost g0 = pgm(p0, m as int);
        let (m2, ok) = slots_run(gix, len, pos, m, st, Ghost(s), Ghost(iv), Ghost(b as int));
        if !ok {
            return (m, false);
        }
        let ghost g2 = pgm(pos@, m2 as int);
        proof {
            // the new entries hold groups without rows so far: zero cells
            assert(m2 * na <= cap * na) by (nonlinear_arith) requires m2 <= cap, na >= 0;
            assert(m * na <= m2 * na) by (nonlinear_arith) requires m <= m2, na >= 0;
            assert(nnlen(s, m2 as int) <= nnlen(s, capi));
            assert(nnlen(s, m as int) <= nnlen(s, m2 as int));
            lemma_cix(m2 as int, na);
            assert forall|o1: int, o2: int| 0 <= o1 < g2.len() && 0 <= o2 < g2.len() && o1 != o2 implies #[trigger] g2[o1] != #[trigger] g2[o2] by {
                if o1 < o2 {
                    assert(pos@[o1] < pos@[o2]);
                } else {
                    assert(pos@[o2] < pos@[o1]);
                }
            }
            assert forall|r: int| lo <= r < b implies #[trigger] rgin(s, iv, g2, r) by {
                assert(rgin(s, iv, g0, r));
                let o = choose|o: int| 0 <= o < g0.len() && #[trigger] g0[o] == gidx(s, rtup(iv, r))->Some_0;
                assert(pos@[o] == p0[o]);
                assert(g2[o] == g0[o]);
            }
            assert forall|o: int| 0 <= o < g2.len() implies #[trigger] cells_at(s, iv, lo as int, b as int, cnt@, acc@, nn@, o, g2[o]) by {
                if o < m {
                    assert(pos@[o] == p0[o]);
                    assert(g2[o] == g0[o]);
                    assert(cells_at(s, iv, lo as int, b as int, c0, a0, n0, o, g0[o]));
                } else {
                    let g = g2[o];
                    lemma_gcount_nonneg(s, iv, g, lo as int, b as int);
                    if gcount(s, iv, g, lo as int, b as int) > 0 {
                        let q = lemma_gcount_witness(s, iv, g, lo as int, b as int);
                        assert(rgin(s, iv, g0, q));
                        let o2 = choose|o2: int| 0 <= o2 < g0.len() && #[trigger] g0[o2] == gidx(s, rtup(iv, q))->Some_0;
                        assert(pos@[o2] == p0[o2]);
                        assert(pos@[o2] < pos@[o]);
                    }
                    assert(cnt@[o] == 0);
                    assert forall|j: int| 0 <= j < s.na implies #[trigger] acc@[cix(o, j, na)] as int == gacc(s, iv, j, g, lo as int, b as int) by {
                        lemma_gzero(s, iv, j, g, lo as int, b as int);
                        lemma_row_base(o, m2 as int, na);
                        assert(m * na <= o * na) by (nonlinear_arith) requires m <= o, na >= 0;
                        assert(acc@[cix(o, j, na)] == 0);
                    }
                    if s.vc {
                        assert forall|j: int| 0 <= j < s.na implies #[trigger] nn@[cix(o, j, na)] as int == gnn(s, iv, j, g, lo as int, b as int) by {
                            lemma_gzero(s, iv, j, g, lo as int, b as int);
                            lemma_row_base(o, m2 as int, na);
                            assert(m * na <= o * na) by (nonlinear_arith) requires m <= o, na >= 0;
                            assert(nn@[cix(o, j, na)] == 0);
                        }
                    }
                }
            }
            assert(est(s, iv, lo as int, b as int, g2, cnt@, acc@, nn@));
        }
        let ghost (c1, a1, n1) = (cnt@, acc@, nn@);
        proof {
            lemma_est_ests(s, iv, lo as int, b as int, g2, cnt@, acc@, nn@);
        }
        if !acc_block(sh, ids, b, len, st, true, tup, stk, vals, cnt, acc, nn, Ghost(lo as int), Ghost(g2), Ghost(nr)) {
            return (m2, false);
        }
        proof {
            assert forall|r: int| lo <= r < b + len implies #[trigger] rgin(s, iv, g2, r) by {
                if r < b {
                }
            }
            lemma_ests_est(s, iv, lo as int, b + len, g2, cnt@, acc@, nn@);
            assert forall|o: int| 0 <= o < m2 implies #[trigger] pos@[o] < s.ng && cnt@[o] > 0 by {
                assert(cells_at(s, iv, lo as int, b + len, cnt@, acc@, nn@, o, g2[o]));
                if o < m {
                    assert(cells_at(s, iv, lo as int, b as int, c1, a1, n1, o, g2[o]));
                    assert(c1[o] == c0[o]);
                    lemma_merge(s, iv, 0, g2[o], lo as int, b as int, b + len);
                    lemma_gcount_nonneg(s, iv, g2[o], b as int, b + len);
                } else {
                    assert(slot_hit(st@, len as int, o));
                    let t = choose|t: int| 0 <= t < len && #[trigger] st@[t] as int == o;
                    assert(slot_ok(s, iv, b as int, st@, g2, t));
                    assert(st@[t] != SKIP);
                    assert(gidx(s, rtup(iv, b + t)) == Some(g2[o]));
                    lemma_gcount_pos(s, iv, g2[o], lo as int, b + len, b + t);
                }
            }
            assert forall|x: int| m2 * na <= x < cap * na implies #[trigger] acc@[x] == 0 by {
                assert(a1[x] == a0[x]);
            }
            assert forall|x: int| nnlen(s, m2 as int) <= x < nnlen(s, capi) implies #[trigger] nn@[x] == 0 by {
                assert(n1[x] == n0[x]);
            }
        }
        m = m2;
        b = b + len;
    }
    proof {
        let gm = pgm(pos@, m as int);
        assert forall|o: int| 0 <= o < m implies #[trigger] cells_at(s, iv, lo as int, hi as int, cnt@, acc@, nn@, o, pos@[o] as int) by {
            assert(cells_at(s, iv, lo as int, hi as int, cnt@, acc@, nn@, o, gm[o]));
        }
        assert forall|i: int| 0 <= i < s.ng && #[trigger] gcount(s, iv, i, lo as int, hi as int) > 0 implies listed(pos@, m as int, i) by {
            let q = lemma_gcount_witness(s, iv, i, lo as int, hi as int);
            assert(rgin(s, iv, gm, q));
            let o = choose|o: int| 0 <= o < gm.len() && #[trigger] gm[o] == gidx(s, rtup(iv, q))->Some_0;
            assert(pos@[o] as int == i);
        }
        assert forall|o1: int, o2: int| 0 <= o1 < o2 < m implies pos@[o1] < pos@[o2] by {
            assert(sorted_to(pos@, m as int));
        }
    }
    (m, true)
}


/// Zero the cells of the first `mz` entries of arrays whose cells from `mz` on are zero: then every cell is zero.
pub fn zero_head(sh: &Shape, cnt: &mut Vec<i64>, acc: &mut Vec<i128>, nn: &mut Vec<i64>, mz: usize)
    requires
        shape_wf(*sh),
        mz <= old(cnt)@.len(),
        old(acc)@.len() == old(cnt)@.len() * sh.na,
        old(nn)@.len() == nnlen(*sh, old(cnt)@.len() as int),
        tail_zero(*sh, old(cnt)@, old(acc)@, old(nn)@, mz as int),
    ensures
        final(cnt)@.len() == old(cnt)@.len(),
        final(acc)@.len() == old(acc)@.len(),
        final(nn)@.len() == old(nn)@.len(),
        zeros_i64(final(cnt)@),
        zeros_i128(final(acc)@),
        zeros_i64(final(nn)@),
    no_unwind
{
    let na = sh.na;
    let ghost cap = cnt@.len() as int;
    let _al = acc.len();
    let _nl = nn.len();
    proof {
        assert(mz * na <= cap * na) by (nonlinear_arith) requires mz <= cap, na >= 0;
    }
    let ea = mz * na;
    let en: usize = if sh.vc { ea } else { 0 };
    let mut x: usize = 0;
    while x < mz
        invariant
            x <= mz,
            mz <= cap,
            cnt@.len() == cap,
            forall|y: int| 0 <= y < x ==> #[trigger] cnt@[y] == 0,
            forall|y: int| mz <= y < cap ==> #[trigger] cnt@[y] == 0,
        decreases mz - x,
    {
        cnt[x] = 0;
        x = x + 1;
    }
    let mut x: usize = 0;
    while x < ea
        invariant
            x <= ea,
            ea <= acc@.len(),
            acc@.len() == old(acc)@.len(),
            forall|y: int| 0 <= y < x ==> #[trigger] acc@[y] == 0,
            forall|y: int| ea <= y < acc@.len() ==> #[trigger] acc@[y] == 0,
        decreases ea - x,
    {
        acc[x] = 0;
        x = x + 1;
    }
    let mut x: usize = 0;
    while x < en
        invariant
            x <= en,
            en as int == nnlen(*sh, mz as int),
            en <= nn@.len(),
            nn@.len() == old(nn)@.len(),
            forall|y: int| 0 <= y < x ==> #[trigger] nn@[y] == 0,
            forall|y: int| en <= y < nn@.len() ==> #[trigger] nn@[y] == 0,
        decreases en - x,
    {
        nn[x] = 0;
        x = x + 1;
    }
}

// =========================================================================================== run tasks

/// One run task: rows `lo .. hi` of the shared id lists as a run list into its own zeroed arrays.
pub struct RunTask {
    pub sh: Arc<Shape>,
    pub ids: Arc<Vec<Vec<u32>>>,
    pub lo: usize,
    pub hi: usize,
    pub tup: Vec<u32>,
    pub gix: Vec<usize>,
    pub st: Vec<usize>,
    pub stk: Vec<i64>,
    pub vals: Vec<i128>,
    pub pos: Vec<usize>,
    pub cnt: Vec<i64>,
    pub acc: Vec<i128>,
    pub nn: Vec<i64>,
}

impl WorkerTask for RunTask {
    type Output = (Vec<usize>, Vec<i64>, Vec<i128>, Vec<i64>, usize, bool);

    open spec fn pre(&self) -> bool {
        &&& shape_wf(*self.sh)
        &&& ids_ok(idv((*self.ids)@), self.sh.n as int)
        &&& self.lo <= self.hi <= self.sh.n
        &&& self.tup@.len() == (*self.ids)@.len()
        &&& self.gix@.len() == 1024
        &&& self.st@.len() == 1024
        &&& self.vals@.len() == 1024
        &&& self.cnt@.len() == self.pos@.len()
        &&& self.acc@.len() == self.pos@.len() * self.sh.na
        &&& self.nn@.len() == nnlen(*self.sh, self.pos@.len() as int)
        &&& zeros_i64(self.cnt@)
        &&& zeros_i128(self.acc@)
        &&& zeros_i64(self.nn@)
    }

    open spec fn post(&self, out: (Vec<usize>, Vec<i64>, Vec<i128>, Vec<i64>, usize, bool)) -> bool {
        out.5 ==> cmp_ok(*self.sh, idv((*self.ids)@), self.lo as int, self.hi as int, out.0@, out.1@, out.2@, out.3@, out.4 as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: (Vec<usize>, Vec<i64>, Vec<i128>, Vec<i64>, usize, bool)) {
        let RunTask { sh, ids, lo, hi, tup, gix, st, stk, vals, pos, cnt, acc, nn } = self;
        let mut tup = tup;
        let mut gix = gix;
        let mut st = st;
        let mut stk = stk;
        let mut vals = vals;
        let mut pos = pos;
        let mut cnt = cnt;
        let mut acc = acc;
        let mut nn = nn;
        let shr: &Shape = &*sh;
        let idr: &Vec<Vec<u32>> = &*ids;
        let (m, ok) = acc_rows_run(shr, idr, lo, hi, &mut tup, &mut gix, &mut st, &mut stk, &mut vals, &mut pos, &mut cnt,
            &mut acc, &mut nn);
        (pos, cnt, acc, nn, m, ok)
    }
}


} // verus!
