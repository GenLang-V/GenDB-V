//! Eager aggregation of a GROUP BY over a two-input JOIN tree whose big input `x0` has a deferred filter (a kernel)
//! and joins the other input `y` on one typed key whose build keys are distinct over a small range (the direct
//! table of `scan_fused_join`). The GROUP BY keys are columns of `y` read through one row-id digit of `y`
//! (`dense_group_by::compile_shape2` with `rid_all`), so a joined pair's dense group is its `y` row and every table entry
//! `e` holds one group. Each scan task tests the kernel on its rows, looks every passing row's key up in the table
//! and accumulates the pair's aggregate arguments into the cells of its entry (count, then accumulators): the
//! joined pairs are never written. The tasks' cells merge per entry on merge tasks; the entries with pairs, in
//! increasing `y` row order, are the compact list of the pair list, which `eager_aggregation_correctness::merged_out_l` turns into the
//! GROUP BY's rows. Two groupings of the same block (a HAVING comparison with a subquery grouping it again,
//! `having_subquery_reuse`) share one scan.
//! Proof: the pair list is a ghost list (`kx`: the output rows of `x0`, in row order; `kiv`: with their entries'
//! rows of `y`); a task over rows `lo .. hi` holds, per entry, the count and the accumulators (`ecount`, `eacc`)
//! of the list positions `kpos(lo) .. kpos(hi)`; the positions of consecutive tasks are adjacent, so their cells
//! merge (`lemma_emerge`); under a row-id shape these are `dense_group_by`'s `gcount` / `gacc` (`lemma_gsame`). The list holds
//! exactly the good pairs (`lemma_ea_exact`, as `scan_fused_join::lemma_kd_exact`), hence (`eager_aggregation_correctness::lemma_flat_bag_l`)
//! the JOIN tree's rows.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::exec::ast::*;
use crate::agent::values::sql_values::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::storage_access::base_tables::*;
use crate::agent::joins::from_block::{
    kcol_at, good, unit_set, lazy_ok, cand_ok, cands_ok, lemma_extend_good, lemma_good_shaped, subset_of,
    lemma_good_conj, shaped, lemma_restrict_good, lemma_cand_lt, lemma_good_keys, JKey, KCol, none_set, conj_mask,
    mask_empty, mview, setup_ok, filter_list, cview, lemma_iota_cands, materialize, filter_kern, unit_vec, copy_bools,
    keys_conj, eq_info, mask_within, eq_ok, hash_conj, key_pos, kc_compat_exec, resid_list, lemma_tpos_dict, tkey_ok,
    tkeys_ok, kcol_len, mask_for, bkey_rel, kc_val
};
use crate::agent::joins::chunked_tuple_lists::cstep_ok;
use crate::agent::expressions::compiled_expressions::{NExpr, nx_spec, nx_wf};
use crate::agent::filters::scan_kernels::{Kern, RPlan, kv, kern_wf, has_like, filt, rng, incr, plan_ok, range_plan, scan_rows, lemma_filt_props};
use crate::agent::joins::scan_fused_join::{
    KDP, kd_row, KD_NONE, kdp_wf, KD_CH, kd_look, kd_link, lemma_kd_xy, lemma_kd_key, KD_RANGE, kd_table
};
use crate::agent::aggregation::dense::dense_group_by::{
    ids_ok, rtup, astep, cix, amerge, Shape, shape_wf, KeyCol, gidx, rads, vrad, kd, alldig, digits, enc, gcount, ing,
    gnn, gacc, lemma_gnn_full, ingv, lemma_cix, lemma_row_base, fx_eval, astep_exec, amerge_exec, rfull, CList, cl_ok,
    prodr, cells_at, rgood, anull, nnlen, cmp_ok, KSrc, binds2, Par, compile_shape2
};
use crate::agent::aggregation::dense::dense_group_by::listed;
use crate::agent::execution::query_evaluator::eval_leaves;
use crate::agent::joins::join_tree_flattening::in_len;
use crate::agent::joins::join_tree_flattening::{fl_tree, fl_conjs, fl_ok, spine_inputs};
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::agent::relations::tuple_lists::{input_len_exec, lemma_input_len_bound, single_tuple};
use crate::agent::relations::conjunct_reads::conj_local;
use crate::agent::relations::from_block_shape::{make_posmap, qviews};
use crate::agent::planning::subquery_conjunct_plans::{Subs, subs_ok};

verus! {

// =========================================================================================== the scanned pairs

/// Row `r` of `x0` is in the fused scan's output: a kernel row with a build entry.
pub open spec fn kok(kern: Kern, p: KDP, r: int) -> bool {
    kv(kern, r) == Truth::True && kd_row(p, r) != KD_NONE
}

/// The scan's output rows of `lo .. hi`, increasing.
pub open spec fn kx(kern: Kern, p: KDP, lo: int, hi: int) -> Seq<u32>
    decreases hi - lo,
{
    if hi <= lo {
        Seq::empty()
    } else {
        let s = kx(kern, p, lo, hi - 1);
        if kok(kern, p, hi - 1) { s.push((hi - 1) as u32) } else { s }
    }
}

/// The list position of row `r`: the number of output rows below it.
pub open spec fn kpos(kern: Kern, p: KDP, r: int) -> int {
    kx(kern, p, 0, r).len() as int
}

/// The rows of `y` of the list (each output row's entry's row).
pub open spec fn kys(kern: Kern, p: KDP, n: int) -> Seq<u32> {
    kx(kern, p, 0, n).map_values(|x: u32| p.bid@[kd_row(p, x as int) as int])
}

/// The list of the pairs of the two-input block, column-major (`x0`: the scanned input, the other one `y`).
pub open spec fn kiv(kern: Kern, p: KDP, n: int, x0: int) -> Seq<Seq<u32>> {
    if x0 == 0 { seq![kx(kern, p, 0, n), kys(kern, p, n)] } else { seq![kys(kern, p, n), kx(kern, p, 0, n)] }
}

pub proof fn lemma_kx_split(kern: Kern, p: KDP, lo: int, mid: int, hi: int)
    requires lo <= mid <= hi,
    ensures kx(kern, p, lo, hi) == kx(kern, p, lo, mid) + kx(kern, p, mid, hi),
    decreases hi - mid,
{
    if hi == mid {
        assert(kx(kern, p, lo, mid) + kx(kern, p, mid, hi) =~= kx(kern, p, lo, mid));
    } else {
        lemma_kx_split(kern, p, lo, mid, hi - 1);
        let a = kx(kern, p, lo, mid);
        let b = kx(kern, p, mid, hi - 1);
        if kok(kern, p, hi - 1) {
            assert((a + b).push((hi - 1) as u32) =~= a + b.push((hi - 1) as u32));
        }
    }
}

pub proof fn lemma_kx_props(kern: Kern, p: KDP, lo: int, hi: int)
    requires 0 <= lo, hi < 0x1_0000_0000,
    ensures
        kx(kern, p, lo, hi).len() <= if hi >= lo { hi - lo } else { 0 },
        forall|q: int| 0 <= q < kx(kern, p, lo, hi).len() ==> lo <= #[trigger] kx(kern, p, lo, hi)[q] < hi
            && kok(kern, p, kx(kern, p, lo, hi)[q] as int),
        forall|q1: int, q2: int| 0 <= q1 < q2 < kx(kern, p, lo, hi).len() ==>
            #[trigger] kx(kern, p, lo, hi)[q1] < #[trigger] kx(kern, p, lo, hi)[q2],
        forall|r: int| lo <= r < hi && #[trigger] kok(kern, p, r) ==> kx(kern, p, lo, hi).contains(r as u32),
    decreases hi - lo,
{
    if hi > lo {
        lemma_kx_props(kern, p, lo, hi - 1);
        let s = kx(kern, p, lo, hi - 1);
        let t = kx(kern, p, lo, hi);
        if kok(kern, p, hi - 1) {
            assert(t == s.push((hi - 1) as u32));
            assert forall|q: int| 0 <= q < t.len() implies lo <= #[trigger] t[q] < hi && kok(kern, p, t[q] as int) by {
                if q < s.len() { assert(t[q] == s[q]); }
            }
            assert forall|q1: int, q2: int| 0 <= q1 < q2 < t.len() implies #[trigger] t[q1] < #[trigger] t[q2] by {
                assert(t[q1] == s[q1]);
                if q2 < s.len() { assert(t[q2] == s[q2]); }
            }
            assert forall|r: int| lo <= r < hi && #[trigger] kok(kern, p, r) implies t.contains(r as u32) by {
                if r < hi - 1 {
                    assert(s.contains(r as u32));
                    let q = choose|q: int| 0 <= q < s.len() && s[q] == r as u32;
                    assert(t[q] == s[q]);
                } else {
                    assert(t[s.len() as int] == r as u32);
                }
            }
        } else {
            assert forall|r: int| lo <= r < hi && #[trigger] kok(kern, p, r) implies t.contains(r as u32) by {
                assert(r < hi - 1);
            }
        }
    }
}

pub proof fn lemma_kx_none(kern: Kern, p: KDP, a: int, b: int)
    requires forall|r: int| a <= r < b ==> #[trigger] kv(kern, r) != Truth::True,
    ensures kx(kern, p, a, b) == Seq::<u32>::empty(),
    decreases b - a,
{
    if b > a {
        lemma_kx_none(kern, p, a, b - 1);
        assert(kv(kern, b - 1) != Truth::True);
    }
}

pub proof fn lemma_kpos_gap(kern: Kern, p: KDP, a: int, b: int)
    requires 0 <= a <= b, forall|r: int| a <= r < b ==> #[trigger] kv(kern, r) != Truth::True,
    ensures kpos(kern, p, b) == kpos(kern, p, a),
{
    lemma_kx_split(kern, p, 0, a, b);
    lemma_kx_none(kern, p, a, b);
}

pub proof fn lemma_kpos_at(kern: Kern, p: KDP, n: int, r: int)
    requires 0 <= r < n, kok(kern, p, r),
    ensures
        kpos(kern, p, r + 1) == kpos(kern, p, r) + 1,
        kpos(kern, p, r) < kx(kern, p, 0, n).len(),
        kx(kern, p, 0, n)[kpos(kern, p, r)] == r as u32,
{
    lemma_kx_split(kern, p, 0, r, n);
    lemma_kx_split(kern, p, r, r + 1, n);
    assert(kx(kern, p, r, r) =~= Seq::<u32>::empty());
    assert(kx(kern, p, r, r + 1) =~= seq![r as u32]);
    lemma_kx_split(kern, p, 0, r, r + 1);
    let a = kx(kern, p, 0, r);
    let b = kx(kern, p, r + 1, n);
    assert(kx(kern, p, 0, n) == a + (seq![r as u32] + b));
    assert((a + (seq![r as u32] + b))[a.len() as int] == r as u32);
}

pub proof fn lemma_kpos_skip(kern: Kern, p: KDP, r: int)
    requires 0 <= r, !kok(kern, p, r),
    ensures kpos(kern, p, r + 1) == kpos(kern, p, r),
{
}

pub proof fn lemma_kpos_mono(kern: Kern, p: KDP, a: int, b: int)
    requires 0 <= a <= b, b < 0x1_0000_0000,
    ensures kpos(kern, p, a) <= kpos(kern, p, b), kpos(kern, p, b) <= b,
{
    lemma_kx_split(kern, p, 0, a, b);
    lemma_kx_props(kern, p, 0, b);
}

pub proof fn lemma_kiv(kern: Kern, p: KDP, n: int, x0: int, q: int)
    requires 0 <= n < 0x1_0000_0000, 0 <= x0 < 2, 0 <= q < kx(kern, p, 0, n).len(),
    ensures
        kiv(kern, p, n, x0).len() == 2,
        ids_ok(kiv(kern, p, n, x0), kx(kern, p, 0, n).len() as int),
        rtup(kiv(kern, p, n, x0), q)[x0] == kx(kern, p, 0, n)[q],
        rtup(kiv(kern, p, n, x0), q)[1 - x0] == p.bid@[kd_row(p, kx(kern, p, 0, n)[q] as int) as int],
        rtup(kiv(kern, p, n, x0), q).len() == 2,
        kiv(kern, p, n, x0)[1 - x0][q] == p.bid@[kd_row(p, kx(kern, p, 0, n)[q] as int) as int],
        kok(kern, p, kx(kern, p, 0, n)[q] as int),
        (kx(kern, p, 0, n)[q] as int) < n,
{
    lemma_kx_props(kern, p, 0, n);
    let iv = kiv(kern, p, n, x0);
    assert forall|k: int| 0 <= k < iv.len() implies (#[trigger] iv[k]).len() == kx(kern, p, 0, n).len() by {}
}

pub proof fn lemma_kiv_dist(kern: Kern, p: KDP, n: int, x0: int, q1: int, q2: int)
    requires 0 <= n < 0x1_0000_0000, 0 <= x0 < 2, 0 <= q1 < kx(kern, p, 0, n).len(), 0 <= q2 < kx(kern, p, 0, n).len(), q1 != q2,
    ensures rtup(kiv(kern, p, n, x0), q1) != rtup(kiv(kern, p, n, x0), q2),
{
    lemma_kx_props(kern, p, 0, n);
    lemma_kiv(kern, p, n, x0, q1);
    lemma_kiv(kern, p, n, x0, q2);
    let x = kx(kern, p, 0, n);
    if q1 < q2 { assert(x[q1] < x[q2]); } else { assert(x[q2] < x[q1]); }
}

// =========================================================================================== cells of an entry

/// Positions `a .. b` of the list whose row of `y` is `g`.
pub open spec fn ecount(iv: Seq<Seq<u32>>, y: int, g: int, a: int, b: int) -> int
    decreases b - a,
{
    if b <= a { 0 } else { ecount(iv, y, g, a, b - 1) + if iv[y][b - 1] as int == g { 1int } else { 0int } }
}

pub open spec fn eval_at(iv: Seq<Seq<u32>>, ex: NExpr, q: int) -> int {
    nx_spec(ex, rtup(iv, q))->Some_0
}

/// The accumulator of `op` over argument `ex` of the positions `a .. b` whose row of `y` is `g`.
pub open spec fn eacc(iv: Seq<Seq<u32>>, y: int, ex: NExpr, op: u8, g: int, a: int, b: int) -> int
    decreases b - a,
{
    if b <= a { 0 } else {
        let prev = eacc(iv, y, ex, op, g, a, b - 1);
        if iv[y][b - 1] as int == g { astep(op, ecount(iv, y, g, a, b - 1) == 0, prev, eval_at(iv, ex, b - 1)) } else { prev }
    }
}

/// The cells of entry `e` (group `g`) over positions `a .. b` in rows of `w` cells: the count, then one
/// accumulator per argument `exs[j]` of `ops[j]`.
pub open spec fn ecells(cel: Seq<i128>, iv: Seq<Seq<u32>>, y: int, exs: Seq<NExpr>, ops: Seq<u8>, w: int, e: int, g: int,
    a: int, b: int) -> bool {
    &&& cel[cix(e, 0, w)] as int == ecount(iv, y, g, a, b)
    &&& forall|j: int| 0 <= j < exs.len() ==> #[trigger] cel[cix(e, 1 + j, w)] as int == eacc(iv, y, exs[j], ops[j], g, a, b)
}

pub open spec fn args_ok(iv: Seq<Seq<u32>>, exs: Seq<NExpr>, a: int, b: int) -> bool {
    forall|q: int, j: int| a <= q < b && 0 <= j < exs.len() ==> #[trigger] nx_spec(exs[j], rtup(iv, q)) is Some
}

pub proof fn lemma_ecount_bounds(iv: Seq<Seq<u32>>, y: int, g: int, a: int, b: int)
    requires a <= b,
    ensures 0 <= ecount(iv, y, g, a, b) <= b - a,
    decreases b - a,
{
    if b > a { lemma_ecount_bounds(iv, y, g, a, b - 1); }
}

pub proof fn lemma_eacc_zero(iv: Seq<Seq<u32>>, y: int, ex: NExpr, op: u8, g: int, a: int, b: int)
    requires ecount(iv, y, g, a, b) == 0, a <= b,
    ensures eacc(iv, y, ex, op, g, a, b) == 0,
    decreases b - a,
{
    if b > a {
        lemma_ecount_bounds(iv, y, g, a, b - 1);
        lemma_eacc_zero(iv, y, ex, op, g, a, b - 1);
    }
}

/// Ranges merge: counts add, accumulators merge (`amerge` over the counts).
pub proof fn lemma_emerge(iv: Seq<Seq<u32>>, y: int, ex: NExpr, op: u8, g: int, a: int, m: int, b: int)
    requires a <= m <= b, op <= 4,
    ensures
        ecount(iv, y, g, a, b) == ecount(iv, y, g, a, m) + ecount(iv, y, g, m, b),
        eacc(iv, y, ex, op, g, a, b) == amerge(op, ecount(iv, y, g, a, m), eacc(iv, y, ex, op, g, a, m),
            ecount(iv, y, g, m, b), eacc(iv, y, ex, op, g, m, b)),
    decreases b - m,
{
    if b > m {
        lemma_emerge(iv, y, ex, op, g, a, m, b - 1);
        lemma_ecount_bounds(iv, y, g, a, m);
        lemma_ecount_bounds(iv, y, g, m, b - 1);
        if ecount(iv, y, g, a, m) == 0 {
            lemma_eacc_zero(iv, y, ex, op, g, a, m);
        }
        if ecount(iv, y, g, m, b - 1) == 0 {
            lemma_eacc_zero(iv, y, ex, op, g, m, b - 1);
        }
    } else {
        assert(ecount(iv, y, g, m, b) == 0);
        assert(eacc(iv, y, ex, op, g, m, b) == 0);
    }
}

pub proof fn lemma_ecount_witness(iv: Seq<Seq<u32>>, y: int, g: int, a: int, b: int) -> (q: int)
    requires ecount(iv, y, g, a, b) > 0,
    ensures a <= q < b, iv[y][q] as int == g,
    decreases b - a,
{
    if iv[y][b - 1] as int == g {
        b - 1
    } else {
        lemma_ecount_witness(iv, y, g, a, b - 1)
    }
}

// =========================================================================================== the shapes' cells

/// A shape over one row-id digit of `y` (no NULL digit, no NULL padding, no non-NULL counts), whose radix and row
/// count exceed the rows `ys` of `y`.
pub open spec fn rid_shape(sh: Shape, y: int, ylen: int) -> bool {
    &&& shape_wf(sh)
    &&& sh.keys@.len() == 1
    &&& sh.keys@[0] matches KeyCol::Rid { k, len } && k as int == y && ylen <= len
    &&& !sh.knul@[0]
    &&& ylen <= sh.radix@[0]
    &&& !sh.vc
    &&& !sh.nulls
}

pub proof fn lemma_gidx_rid(sh: Shape, y: int, ylen: int, tup: Seq<u32>)
    requires rid_shape(sh, y, ylen), 0 <= y < tup.len(), (tup[y] as int) < ylen,
    ensures gidx(sh, tup) == Some(tup[y] as int),
{
    assert(rads(sh)[0] == sh.radix@[0] as int);
    assert(vrad(sh, 0) == rads(sh)[0]);
    assert(kd(sh, 0, tup) == Some(tup[y] as int));
    assert(alldig(sh, tup));
    let ds = digits(sh, tup);
    assert(ds =~= seq![tup[y] as int]);
    assert(ds.drop_last() =~= Seq::<int>::empty());
    assert(enc(ds.drop_last(), rads(sh)) == 0);
}

pub proof fn lemma_gsame_cnt(sh: Shape, y: int, ylen: int, iv: Seq<Seq<u32>>, i: int, a: int, b: int)
    requires
        rid_shape(sh, y, ylen),
        0 <= y < iv.len(),
        forall|q: int| a <= q < b ==> (#[trigger] iv[y][q] as int) < ylen,
    ensures
        gcount(sh, iv, i, a, b) == ecount(iv, y, i, a, b),
    decreases b - a,
{
    if b > a {
        lemma_gsame_cnt(sh, y, ylen, iv, i, a, b - 1);
        let tup = rtup(iv, b - 1);
        assert(tup[y] == iv[y][b - 1]);
        lemma_gidx_rid(sh, y, ylen, tup);
        assert(ing(sh, iv, i, b - 1) == (iv[y][b - 1] as int == i));
    }
}

pub proof fn lemma_gsame(sh: Shape, y: int, ylen: int, iv: Seq<Seq<u32>>, i: int, j: int, a: int, b: int)
    requires
        rid_shape(sh, y, ylen),
        0 <= y < iv.len(),
        0 <= j < sh.na,
        forall|q: int| a <= q < b ==> (#[trigger] iv[y][q] as int) < ylen,
    ensures
        gcount(sh, iv, i, a, b) == ecount(iv, y, i, a, b),
        gnn(sh, iv, j, i, a, b) == ecount(iv, y, i, a, b),
        gacc(sh, iv, j, i, a, b) == eacc(iv, y, sh.exprs@[j], sh.ops@[j], i, a, b),
    decreases b - a,
{
    assert(!sh.anul@[j]);
    lemma_gsame_cnt(sh, y, ylen, iv, i, a, b);
    lemma_gnn_full(sh, iv, j, i, a, b);
    if b > a {
        lemma_gsame(sh, y, ylen, iv, i, j, a, b - 1);
        lemma_gnn_full(sh, iv, j, i, a, b - 1);
        let tup = rtup(iv, b - 1);
        assert(tup[y] == iv[y][b - 1]);
        lemma_gidx_rid(sh, y, ylen, tup);
        assert(ing(sh, iv, i, b - 1) == (iv[y][b - 1] as int == i));
        assert(ingv(sh, iv, j, i, b - 1) == ing(sh, iv, i, b - 1));
    }
}
// =========================================================================================== the scan tasks

/// Largest cell count before a task gives up.
pub const EA_CMAX: i128 = 0x1_0000_0000_0000;

/// The arguments of one shape, or two (`two`), in cell order.
pub open spec fn ea_exs(s0: Shape, s2: Shape, two: bool) -> Seq<NExpr> {
    if two { s0.exprs@ + s2.exprs@ } else { s0.exprs@ }
}

/// The accumulations of one shape, or two (`two`), in cell order.
pub open spec fn ea_ops(s0: Shape, s2: Shape, two: bool) -> Seq<u8> {
    if two { s0.ops@ + s2.ops@ } else { s0.ops@ }
}

pub open spec fn bid_incr(bid: Seq<u32>) -> bool {
    forall|e1: int, e2: int| 0 <= e1 < e2 < bid.len() ==> #[trigger] bid[e1] < #[trigger] bid[e2]
}

#[verifier::opaque]
pub open spec fn cells_ea(cel: Seq<i128>, iv: Seq<Seq<u32>>, y: int, exs: Seq<NExpr>, ops: Seq<u8>, w: int, bid: Seq<u32>,
    a: int, b: int) -> bool {
    forall|e: int| 0 <= e < bid.len() ==> #[trigger] ecells(cel, iv, y, exs, ops, w, e, bid[e] as int, a, b)
}

pub open spec fn exs_wf(exs: Seq<NExpr>, ops: Seq<u8>) -> bool {
    &&& ops.len() == exs.len()
    &&& forall|j: int| 0 <= j < exs.len() ==> nx_wf(#[trigger] exs[j])
    &&& forall|j: int| 0 <= j < ops.len() ==> #[trigger] ops[j] <= 4
}

pub proof fn lemma_exs_wf(s0: Shape, s2: Shape, two: bool)
    requires shape_wf(s0), two ==> shape_wf(s2),
    ensures
        exs_wf(ea_exs(s0, s2, two), ea_ops(s0, s2, two)),
        ea_exs(s0, s2, two).len() == if two { s0.na + s2.na } else { s0.na as int },
        forall|j: int| 0 <= j < s0.na ==> #[trigger] ea_exs(s0, s2, two)[j] == s0.exprs@[j] && ea_ops(s0, s2, two)[j] == s0.ops@[j],
        two ==> forall|j: int| 0 <= j < s2.na ==> #[trigger] ea_exs(s0, s2, two)[s0.na + j] == s2.exprs@[j]
            && ea_ops(s0, s2, two)[s0.na + j] == s2.ops@[j],
{
    let exs = ea_exs(s0, s2, two);
    let ops = ea_ops(s0, s2, two);
    assert forall|j: int| 0 <= j < exs.len() implies nx_wf(#[trigger] exs[j]) by {
        if two && j >= s0.na { assert(exs[j] == s2.exprs@[j - s0.na]); }
    }
    assert forall|j: int| 0 <= j < ops.len() implies #[trigger] ops[j] <= 4 by {
        if two && j >= s0.na { assert(ops[j] == s2.ops@[j - s0.na]); }
    }
}

pub proof fn lemma_cells_get(cel: Seq<i128>, iv: Seq<Seq<u32>>, y: int, exs: Seq<NExpr>, ops: Seq<u8>, w: int, bid: Seq<u32>,
    a: int, b: int, e: int)
    requires cells_ea(cel, iv, y, exs, ops, w, bid, a, b), 0 <= e < bid.len(),
    ensures ecells(cel, iv, y, exs, ops, w, e, bid[e] as int, a, b),
{
    reveal(cells_ea);
}

pub proof fn lemma_cells_zero(cel: Seq<i128>, iv: Seq<Seq<u32>>, y: int, exs: Seq<NExpr>, ops: Seq<u8>, w: int, bid: Seq<u32>, a: int)
    requires
        w == 1 + exs.len(),
        cel.len() == bid.len() * w,
        forall|x: int| 0 <= x < cel.len() ==> #[trigger] cel[x] == 0,
    ensures
        cells_ea(cel, iv, y, exs, ops, w, bid, a, a),
{
    let m = bid.len() as int;
    lemma_cix(m, w);
    assert forall|e: int| 0 <= e < bid.len() implies #[trigger] ecells(cel, iv, y, exs, ops, w, e, bid[e] as int, a, a) by {
        assert(0 <= cix(e, 0, w) < m * w);
        assert forall|j: int| 0 <= j < exs.len() implies #[trigger] cel[cix(e, 1 + j, w)] as int
            == eacc(iv, y, exs[j], ops[j], bid[e] as int, a, a) by {
            assert(0 <= cix(e, 1 + j, w) < m * w);
        }
    }
    reveal(cells_ea);
}

/// Accumulate tuple `qq` (entry `en`, its tuple in `tup`) into the cells of positions `a .. qq` (`false`: an
/// argument without a value, an overflow, or a count too large).
fn ea_add(cel: &mut Vec<i128>, en: usize, w: usize, s0: &Shape, s2: &Shape, two: bool, tup: &Vec<u32>,
    Ghost(iv): Ghost<Seq<Seq<u32>>>, Ghost(y): Ghost<int>, Ghost(bid): Ghost<Seq<u32>>, Ghost(a): Ghost<int>, Ghost(qq): Ghost<int>)
    -> (ok: bool)
    requires
        shape_wf(*s0),
        two ==> shape_wf(*s2),
        w == 1 + ea_exs(*s0, *s2, two).len(),
        old(cel)@.len() == bid.len() * w,
        old(cel)@.len() < 0x1_0000_0000,
        (en as int) < bid.len(),
        bid_incr(bid),
        a <= qq,
        0 <= y < iv.len(),
        iv[y][qq] == bid[en as int],
        tup@ == rtup(iv, qq),
        cells_ea(old(cel)@, iv, y, ea_exs(*s0, *s2, two), ea_ops(*s0, *s2, two), w as int, bid, a, qq),
    ensures
        final(cel)@.len() == old(cel)@.len(),
        ok ==> cells_ea(final(cel)@, iv, y, ea_exs(*s0, *s2, two), ea_ops(*s0, *s2, two), w as int, bid, a, qq + 1),
        ok ==> forall|j: int| 0 <= j < ea_exs(*s0, *s2, two).len() ==> #[trigger] nx_spec(ea_exs(*s0, *s2, two)[j], rtup(iv, qq)) is Some,
    no_unwind
{
    let ghost exs = ea_exs(*s0, *s2, two);
    let ghost ops = ea_ops(*s0, *s2, two);
    let ghost m = bid.len() as int;
    let ghost wi = w as int;
    let ghost g0 = bid[en as int] as int;
    let ghost c0v = cel@;
    proof {
        lemma_exs_wf(*s0, *s2, two);
        lemma_cix(m, wi);
        lemma_row_base(en as int, m, wi);
        lemma_cells_get(c0v, iv, y, exs, ops, wi, bid, a, qq, en as int);
    }
    let na1 = s0.na;
    let na = w - 1;
    let base = en * w;
    let c0 = cel[base];
    proof {
        assert(cix(en as int, 0, wi) == base);
        lemma_ecount_bounds(iv, y, g0, a, qq);
    }
    if c0 >= EA_CMAX {
        return false;
    }
    let mut jj: usize = 0;
    while jj < na
        invariant
            shape_wf(*s0),
            two ==> shape_wf(*s2),
            exs == ea_exs(*s0, *s2, two),
            ops == ea_ops(*s0, *s2, two),
            exs_wf(exs, ops),
            exs.len() == if two { s0.na + s2.na } else { s0.na as int },
            forall|j: int| 0 <= j < s0.na ==> #[trigger] exs[j] == s0.exprs@[j] && ops[j] == s0.ops@[j],
            two ==> forall|j: int| 0 <= j < s2.na ==> #[trigger] exs[s0.na + j] == s2.exprs@[j] && ops[s0.na + j] == s2.ops@[j],
            na1 == s0.na,
            na as int == exs.len(),
            w == na + 1,
            wi == w as int,
            base == en * w,
            base + w <= m * wi,
            cel@.len() == c0v.len(),
            c0v.len() == m * wi,
            c0v == old(cel)@,
            c0v.len() < 0x1_0000_0000,
            m == bid.len(),
            (en as int) < bid.len(),
            g0 == bid[en as int] as int,
            bid_incr(bid),
            iv[y][qq] == bid[en as int],
            0 <= y < iv.len(),
            a <= qq,
            cells_ea(c0v, iv, y, exs, ops, wi, bid, a, qq),
            ecells(c0v, iv, y, exs, ops, wi, en as int, g0, a, qq),
            c0 == c0v[base as int],
            c0 as int == ecount(iv, y, g0, a, qq),
            jj <= na,
            tup@ == rtup(iv, qq),
            forall|x: int| 0 <= x < cel@.len() && !(base + 1 <= x < base + 1 + jj) ==> #[trigger] cel@[x] == c0v[x],
            forall|j: int| 0 <= j < jj ==> #[trigger] cel@[base + 1 + j] as int
                == astep(ops[j], ecount(iv, y, g0, a, qq) == 0, eacc(iv, y, exs[j], ops[j], g0, a, qq), eval_at(iv, exs[j], qq)),
            forall|j: int| 0 <= j < jj ==> #[trigger] nx_spec(exs[j], rtup(iv, qq)) is Some,
        decreases na - jj,
    {
        let ex: &NExpr = if jj < na1 { &s0.exprs[jj] } else { &s2.exprs[jj - na1] };
        let op: u8 = if jj < na1 { s0.ops[jj] } else { s2.ops[jj - na1] };
        proof {
            if jj < na1 {
                assert(exs[jj as int] == s0.exprs@[jj as int]);
            } else {
                assert(two);
                assert(exs[s0.na + (jj - na1)] == s2.exprs@[jj - na1]);
            }
            assert(*ex == exs[jj as int] && op == ops[jj as int]);
            assert(nx_wf(exs[jj as int]));
        }
        let v = match fx_eval(ex, tup) {
            Some(v) => v,
            None => { return false; },
        };
        let ix = base + 1 + jj;
        let prev = cel[ix];
        proof {
            assert(cix(en as int, 1 + jj, wi) == ix);
            assert(c0v[cix(en as int, 1 + jj as int, wi)] as int == eacc(iv, y, exs[jj as int], ops[jj as int], g0, a, qq));
        }
        let z = match astep_exec(op, c0 == 0, prev, v) {
            Some(z) => z,
            None => { return false; },
        };
        let ghost cb = cel@;
        cel[ix] = z;
        proof {
            assert forall|j: int| 0 <= j < jj + 1 implies #[trigger] cel@[base + 1 + j] as int
                == astep(ops[j], ecount(iv, y, g0, a, qq) == 0, eacc(iv, y, exs[j], ops[j], g0, a, qq), eval_at(iv, exs[j], qq)) by {
                if j < jj { assert(cel@[base + 1 + j] == cb[base + 1 + j]); }
            }
            assert forall|j: int| 0 <= j < jj + 1 implies #[trigger] nx_spec(exs[j], rtup(iv, qq)) is Some by {}
        }
        jj = jj + 1;
    }
    let ghost cb = cel@;
    cel[base] = c0 + 1;
    proof {
        let c1 = cel@;
        assert forall|e: int| 0 <= e < bid.len() implies #[trigger] ecells(c1, iv, y, exs, ops, wi, e, bid[e] as int, a, qq + 1) by {
            let g = bid[e] as int;
            lemma_cells_get(c0v, iv, y, exs, ops, wi, bid, a, qq, e);
            assert(ecount(iv, y, g, a, qq + 1) == ecount(iv, y, g, a, qq) + if iv[y][qq] as int == g { 1int } else { 0int });
            if e == en as int {
                assert(c1[cix(e, 0, wi)] as int == ecount(iv, y, g, a, qq + 1));
                assert forall|j: int| 0 <= j < exs.len() implies #[trigger] c1[cix(e, 1 + j, wi)] as int
                    == eacc(iv, y, exs[j], ops[j], g, a, qq + 1) by {
                    assert(cix(e, 1 + j, wi) == base + 1 + j);
                    assert(c1[base + 1 + j] == cb[base + 1 + j]);
                }
            } else {
                if e < en as int { assert(bid[e] < bid[en as int]); } else { assert(bid[en as int] < bid[e]); }
                assert(iv[y][qq] as int != g);
                lemma_row_base(e, m, wi);
                assert(c1[cix(e, 0, wi)] == c0v[cix(e, 0, wi)]) by {
                    assert(cix(e, 0, wi) != cix(en as int, 0, wi));
                    if base <= cix(e, 0, wi) < base + w {
                        assert(cix(e, 0, wi) == cix(en as int, cix(e, 0, wi) - base, wi));
                    }
                }
                assert forall|j: int| 0 <= j < exs.len() implies #[trigger] c1[cix(e, 1 + j, wi)] as int
                    == eacc(iv, y, exs[j], ops[j], g, a, qq + 1) by {
                    let x = cix(e, 1 + j, wi);
                    if base <= x < base + w {
                        assert(x == cix(en as int, x - base, wi));
                    }
                    assert(c1[x] == c0v[x]);
                }
            }
        }
        reveal(cells_ea);
    }
    true
}

/// One fused scan task: the output rows of `lo .. hi` (kernel rows with a build entry) accumulated into their
/// entries' cells (`cel`, zeroed, rows of `w` cells: the count, then the arguments of the shape `sh`, then of `sh2`
/// when `two`).
pub struct EaTask {
    pub kern: Arc<Kern>,
    pub plan: Arc<RPlan>,
    pub p: Arc<KDP>,
    pub sh: Arc<Shape>,
    pub sh2: Arc<Shape>,
    pub two: bool,
    pub n: usize,
    pub x0: usize,
    pub lo: usize,
    pub hi: usize,
    pub w: usize,
    pub buf: Vec<u32>,
    pub tup: Vec<u32>,
    pub cel: Vec<i128>,
}

impl WorkerTask for EaTask {
    type Output = (Vec<i128>, bool);

    open spec fn pre(&self) -> bool {
        &&& kern_wf(*self.kern, self.n as nat)
        &&& plan_ok(*self.plan, *self.kern, self.n as nat)
        &&& !has_like(*self.kern)
        &&& self.n < NULL_ID
        &&& kdp_wf(*self.p, self.n as int)
        &&& bid_incr(self.p.bid@)
        &&& self.lo <= self.hi <= self.n
        &&& self.x0 < 2
        &&& self.buf@.len() >= KD_CH
        &&& self.tup@.len() == 2
        &&& shape_wf(*self.sh)
        &&& (self.two ==> shape_wf(*self.sh2))
        &&& self.w == 1 + ea_exs(*self.sh, *self.sh2, self.two).len()
        &&& self.cel@.len() == self.p.bid@.len() * self.w
        &&& self.cel@.len() < 0x1_0000_0000
        &&& forall|x: int| 0 <= x < self.cel@.len() ==> #[trigger] self.cel@[x] == 0
    }

    open spec fn post(&self, o: Self::Output) -> bool {
        o.1 ==> {
            let iv = kiv(*self.kern, *self.p, self.n as int, self.x0 as int);
            let exs = ea_exs(*self.sh, *self.sh2, self.two);
            let ops = ea_ops(*self.sh, *self.sh2, self.two);
            let a = kpos(*self.kern, *self.p, self.lo as int);
            let b = kpos(*self.kern, *self.p, self.hi as int);
            &&& o.0@.len() == self.cel@.len()
            &&& cells_ea(o.0@, iv, 1 - self.x0 as int, exs, ops, self.w as int, self.p.bid@, a, b)
            &&& args_ok(iv, exs, a, b)
        }
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (o: Self::Output) {
        let ghost slf = self;
        let EaTask { kern, plan, p, sh, sh2, two, n, x0, lo, hi, w, buf, tup, cel } = self;
        let mut buf = buf;
        let mut tup = tup;
        let mut cel = cel;
        let kr: &Kern = &*kern;
        let pr: &RPlan = &*plan;
        let pp: &KDP = &*p;
        let s0: &Shape = &*sh;
        let s2: &Shape = &*sh2;
        let y: usize = 1 - x0;
        let ghost kg = *kr;
        let ghost pg = *pp;
        let ghost iv = kiv(kg, pg, n as int, x0 as int);
        let ghost exs = ea_exs(*s0, *s2, two);
        let ghost ops = ea_ops(*s0, *s2, two);
        let ghost bid = pg.bid@;
        let ghost a0 = kpos(kg, pg, lo as int);
        let ghost yi = y as int;
        proof {
            lemma_cells_zero(cel@, iv, yi, exs, ops, w as int, bid, a0);
            assert(iv.len() == 2);
        }
        let mut s: usize = lo;
        while s < hi
            invariant
                kg == *kr,
                pg == *pp,
                kern_wf(kg, n as nat),
                plan_ok(*pr, kg, n as nat),
                !has_like(kg),
                n < NULL_ID,
                kdp_wf(pg, n as int),
                bid == pg.bid@,
                bid_incr(bid),
                lo <= s <= hi <= n,
                x0 < 2,
                y == 1 - x0,
                yi == y as int,
                iv == kiv(kg, pg, n as int, x0 as int),
                iv.len() == 2,
                buf@.len() >= KD_CH,
                tup@.len() == 2,
                shape_wf(*s0),
                two ==> shape_wf(*s2),
                exs == ea_exs(*s0, *s2, two),
                ops == ea_ops(*s0, *s2, two),
                w == 1 + exs.len(),
                cel@.len() == bid.len() * w,
                cel@.len() < 0x1_0000_0000,
                a0 == kpos(kg, pg, lo as int),
                a0 <= kpos(kg, pg, s as int),
                cells_ea(cel@, iv, yi, exs, ops, w as int, bid, a0, kpos(kg, pg, s as int)),
                args_ok(iv, exs, a0, kpos(kg, pg, s as int)),
            decreases hi - s,
        {
            let e: usize = if hi - s > KD_CH { s + KD_CH } else { hi };
            let c = scan_rows(kr, pr, n, s, e, &mut buf);
            let ghost f = filt(kg, rng(s as int, e as int));
            proof {
                lemma_filt_props(kg, rng(s as int, e as int));
                crate::agent::joins::filtered_first_input::lemma_rng_facts(s as int, e as int);
                assert(buf@.subrange(0, c as int) == f);
                assert forall|q2: int| 0 <= q2 < c implies s <= #[trigger] f[q2] < e && kv(kg, f[q2] as int) == Truth::True by {
                    assert(f.contains(f[q2]));
                }
            }
            let mut q: usize = 0;
            while q < c
                invariant
                    kg == *kr,
                    pg == *pp,
                    kdp_wf(pg, n as int),
                    bid == pg.bid@,
                    bid_incr(bid),
                    lo <= s < e <= hi <= n,
                    n < NULL_ID,
                    x0 < 2,
                    y == 1 - x0,
                    yi == y as int,
                    iv == kiv(kg, pg, n as int, x0 as int),
                    iv.len() == 2,
                    c <= e - s,
                    c <= buf@.len(),
                    buf@.subrange(0, c as int) == f,
                    f.len() == c,
                    incr(f),
                    forall|q2: int| 0 <= q2 < c ==> s <= #[trigger] f[q2] < e && kv(kg, f[q2] as int) == Truth::True,
                    forall|x: u32| #[trigger] f.contains(x) <==> (rng(s as int, e as int).contains(x) && kv(kg, x as int) == Truth::True),
                    forall|x: u32| #[trigger] rng(s as int, e as int).contains(x) <==> s <= (x as int) < e,
                    q <= c,
                    tup@.len() == 2,
                    shape_wf(*s0),
                    two ==> shape_wf(*s2),
                    exs == ea_exs(*s0, *s2, two),
                    ops == ea_ops(*s0, *s2, two),
                    w == 1 + exs.len(),
                    cel@.len() == bid.len() * w,
                    cel@.len() < 0x1_0000_0000,
                    a0 <= kpos(kg, pg, (if q == 0 { s as int } else { f[q - 1] + 1 })),
                    cells_ea(cel@, iv, yi, exs, ops, w as int, bid, a0, kpos(kg, pg, (if q == 0 { s as int } else { f[q - 1] + 1 }))),
                    args_ok(iv, exs, a0, kpos(kg, pg, (if q == 0 { s as int } else { f[q - 1] + 1 }))),
                decreases c - q,
            {
                let ghost cur: int = if q == 0 { s as int } else { f[q - 1] + 1 };
                let r = buf[q];
                proof {
                    assert(buf@[q as int] == buf@.subrange(0, c as int)[q as int]);
                    assert(r == f[q as int]);
                    if q > 0 { assert(f[q - 1] < f[q as int]); }
                    assert forall|x: int| cur <= x < r implies #[trigger] kv(kg, x) != Truth::True by {
                        if kv(kg, x) == Truth::True {
                            let xu = x as u32;
                            assert(rng(s as int, e as int).contains(xu));
                            assert(f.contains(xu));
                            let i = choose|i: int| 0 <= i < f.len() && f[i] == xu;
                            if i < q { if i < q - 1 { assert(f[i] < f[q - 1]); } } else if i > q { assert(f[q as int] < f[i]); }
                        }
                    }
                    lemma_kpos_gap(kg, pg, cur, r as int);
                }
                let en = kd_look(pp, r as usize);
                if en != KD_NONE {
                    let ghost qq = kpos(kg, pg, r as int);
                    proof {
                        assert(kok(kg, pg, r as int));
                        lemma_kpos_at(kg, pg, n as int, r as int);
                        lemma_kiv(kg, pg, n as int, x0 as int, qq);
                        let x = kcol_at(pg.pc, r as int);
                        assert(pg.slot@[x - pg.bmin] == en);
                        assert((en as int) < bid.len());
                    }
                    let yid = pp.bid[en as usize];
                    tup[x0] = r;
                    tup[y] = yid;
                    proof {
                        assert(tup@ =~= rtup(iv, qq));
                        assert(iv[yi][qq] == bid[en as int]);
                    }
                    if !ea_add(&mut cel, en as usize, w, s0, s2, two, &tup, Ghost(iv), Ghost(yi), Ghost(bid), Ghost(a0), Ghost(qq)) {
                        return (cel, false);
                    }
                    proof {
                        assert forall|q3: int, j: int| a0 <= q3 < qq + 1 && 0 <= j < exs.len() implies
                            #[trigger] nx_spec(exs[j], rtup(iv, q3)) is Some by {}
                    }
                } else {
                    proof {
                        assert(!kok(kg, pg, r as int));
                        lemma_kpos_skip(kg, pg, r as int);
                    }
                }
                q = q + 1;
            }
            proof {
                let cur: int = if c == 0 { s as int } else { f[c - 1] + 1 };
                if c > 0 { assert(f[c - 1] < e); }
                assert forall|x: int| cur <= x < e implies #[trigger] kv(kg, x) != Truth::True by {
                    if kv(kg, x) == Truth::True {
                        let xu = x as u32;
                        assert(rng(s as int, e as int).contains(xu));
                        assert(f.contains(xu));
                        let i = choose|i: int| 0 <= i < f.len() && f[i] == xu;
                        if i < c - 1 { assert(f[i] < f[c - 1]); }
                    }
                }
                lemma_kpos_gap(kg, pg, cur, e as int);
            }
            s = e;
        }
        (cel, true)
    }
}
// =========================================================================================== merging the tasks' cells

/// One merge task: the entries `lo .. hi` of every scan task's cells (task `t` over positions `pb[t] .. pb[t + 1]`),
/// merged into `out` (zeroed, rows of `w` cells) over positions `pb[0] .. pb[last]`.
pub struct EaMerge {
    pub parts: Arc<Vec<Vec<i128>>>,
    pub ops: Arc<Vec<u8>>,
    pub w: usize,
    pub lo: usize,
    pub hi: usize,
    pub out: Vec<i128>,
    pub iv: Ghost<Seq<Seq<u32>>>,
    pub y: Ghost<int>,
    pub exs: Ghost<Seq<NExpr>>,
    pub bid: Ghost<Seq<u32>>,
    pub pb: Ghost<Seq<int>>,
}

pub open spec fn parts_ok(parts: Seq<Vec<i128>>, iv: Seq<Seq<u32>>, y: int, exs: Seq<NExpr>, ops: Seq<u8>, w: int,
    bid: Seq<u32>, pb: Seq<int>) -> bool {
    &&& pb.len() == parts.len() + 1
    &&& forall|t: int| 0 <= t < parts.len() ==> #[trigger] pb[t] <= pb[t + 1]
    &&& forall|t: int| 0 <= t < parts.len() ==> (#[trigger] parts[t])@.len() == bid.len() * w
    &&& forall|t: int| 0 <= t < parts.len() ==> cells_ea((#[trigger] parts[t])@, iv, y, exs, ops, w, bid, pb[t], pb[t + 1])
}

impl WorkerTask for EaMerge {
    type Output = (Vec<i128>, bool);

    open spec fn pre(&self) -> bool {
        &&& self.w >= 1
        &&& self.ops@.len() + 1 == self.w
        &&& self.exs@.len() + 1 == self.w
        &&& forall|j: int| 0 <= j < self.ops@.len() ==> #[trigger] self.ops@[j] <= 4
        &&& self.lo <= self.hi <= self.bid@.len()
        &&& self.bid@.len() * self.w < 0x1_0000_0000
        &&& self.out@.len() == (self.hi - self.lo) * self.w
        &&& forall|x: int| 0 <= x < self.out@.len() ==> #[trigger] self.out@[x] == 0
        &&& parts_ok((*self.parts)@, self.iv@, self.y@, self.exs@, self.ops@, self.w as int, self.bid@, self.pb@)
    }

    open spec fn post(&self, o: Self::Output) -> bool {
        o.1 ==> {
            &&& o.0@.len() == self.out@.len()
            &&& forall|e: int| self.lo <= e < self.hi ==> #[trigger] ecells(o.0@, self.iv@, self.y@, self.exs@, self.ops@,
                    self.w as int, e - self.lo, self.bid@[e] as int, self.pb@[0], self.pb@[self.parts@.len() as int])
        }
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (o: Self::Output) {
        let ghost slf = self;
        let EaMerge { parts, ops, w, lo, hi, out, iv, y, exs, bid, pb } = self;
        let ghost (iv, y, exs, bid, pb) = (iv@, y@, exs@, bid@, pb@);
        let ps: &Vec<Vec<i128>> = &*parts;
        let os: &Vec<u8> = &*ops;
        let ghost opv = os@;
        let ghost wi = w as int;
        let ghost m = bid.len() as int;
        let np = ps.len();
        let na = w - 1;
        let mut out = out;
        let tot = out.len();
        proof {
            lemma_cix(m, wi);
            lemma_cix(hi - lo, wi);
        }
        let mut e: usize = lo;
        while e < hi
            invariant
                lo <= e <= hi,
                m == bid.len(),
                hi <= m,
                w >= 1,
                wi == w as int,
                na + 1 == w,
                opv == os@,
                opv.len() == na,
                exs.len() == na,
                forall|j: int| 0 <= j < opv.len() ==> #[trigger] opv[j] <= 4,
                m * wi < 0x1_0000_0000,
                np == ps@.len(),
                parts_ok(ps@, iv, y, exs, opv, wi, bid, pb),
                out@.len() == (hi - lo) * w,
                tot == out@.len(),
                forall|x: int| (e - lo) * wi <= x < out@.len() ==> #[trigger] out@[x] == 0,
                forall|e2: int| lo <= e2 < e ==> #[trigger] ecells(out@, iv, y, exs, opv, wi, e2 - lo, bid[e2] as int, pb[0], pb[np as int]),
            decreases hi - e,
        {
            proof {
                lemma_row_base(e - lo, hi - lo, wi);
                lemma_row_base(e as int, m, wi);
            }
            let ob = (e - lo) * w;
            let base = e * w;
            let ghost g = bid[e as int] as int;
            let ghost o0 = out@;
            let mut c1: i128 = 0;
            let mut t: usize = 0;
            while t < np
                invariant
                    lo <= e < hi,
                    m == bid.len(),
                    hi <= m,
                    w >= 1,
                    wi == w as int,
                    na + 1 == w,
                    opv == os@,
                    opv.len() == na,
                    exs.len() == na,
                    forall|j: int| 0 <= j < opv.len() ==> #[trigger] opv[j] <= 4,
                    m * wi < 0x1_0000_0000,
                    np == ps@.len(),
                    parts_ok(ps@, iv, y, exs, opv, wi, bid, pb),
                    ob == (e - lo) * w,
                    ob + w <= (hi - lo) * w,
                    base == e * w,
                    base + w <= m * wi,
                    g == bid[e as int] as int,
                    t <= np,
                    tot == out@.len(),
                    out@.len() == (hi - lo) * w,
                    out@.len() == o0.len(),
                    forall|x: int| 0 <= x < out@.len() && !(ob + 1 <= x < ob + w) ==> #[trigger] out@[x] == o0[x],
                    c1 as int == ecount(iv, y, g, pb[0], pb[t as int]),
                    pb[0] <= pb[t as int],
                    forall|j: int| 0 <= j < na ==> #[trigger] out@[ob + 1 + j] as int == eacc(iv, y, exs[j], opv[j], g, pb[0], pb[t as int]),
                decreases np - t,
            {
                let a2: &Vec<i128> = &ps[t];
                proof {
                    assert(a2@.len() == bid.len() * w);
                    assert(cells_ea(a2@, iv, y, exs, opv, wi, bid, pb[t as int], pb[t + 1]));
                    lemma_cells_get(a2@, iv, y, exs, opv, wi, bid, pb[t as int], pb[t + 1], e as int);
                    assert(ecells(a2@, iv, y, exs, opv, wi, e as int, g, pb[t as int], pb[t + 1]));
                }
                let x = a2[base];
                proof {
                    assert(cix(e as int, 0, wi) == base);
                    lemma_ecount_bounds(iv, y, g, pb[t as int], pb[t + 1]);
                    assert(pb[t as int] <= pb[t + 1]);
                }
                proof { lemma_ecount_bounds(iv, y, g, pb[0], pb[t as int]); }
                if c1 > EA_CMAX || x > EA_CMAX {
                    return (out, false);
                }
                let ghost ob0 = out@;
                let mut j: usize = 0;
                while j < na
                    invariant
                        j <= na,
                        na + 1 == w,
                        wi == w as int,
                        opv == os@,
                        opv.len() == na,
                        exs.len() == na,
                        forall|j2: int| 0 <= j2 < opv.len() ==> #[trigger] opv[j2] <= 4,
                        a2 == &ps@[t as int],
                        a2@.len() == m * wi,
                        ob + w <= (hi - lo) * w,
                        base + w <= m * wi,
                        ob == (e - lo) * w,
                        base == e * w,
                        out@.len() == ob0.len(),
                        ob0.len() == (hi - lo) * w,
                        tot == out@.len(),
                        m * wi < 0x1_0000_0000,
                        0 <= c1 <= EA_CMAX,
                        0 <= x <= EA_CMAX,
                        c1 as int == ecount(iv, y, g, pb[0], pb[t as int]),
                        x as int == ecount(iv, y, g, pb[t as int], pb[t + 1]),
                        ecells(a2@, iv, y, exs, opv, wi, e as int, g, pb[t as int], pb[t + 1]),
                        forall|x2: int| 0 <= x2 < out@.len() && !(ob + 1 <= x2 < ob + 1 + j) ==> #[trigger] out@[x2] == ob0[x2],
                        forall|j2: int| 0 <= j2 < j ==> #[trigger] out@[ob + 1 + j2] as int == amerge(opv[j2],
                            ecount(iv, y, g, pb[0], pb[t as int]), ob0[ob + 1 + j2] as int,
                            ecount(iv, y, g, pb[t as int], pb[t + 1]), eacc(iv, y, exs[j2], opv[j2], g, pb[t as int], pb[t + 1])),
                    decreases na - j,
                {
                    let ix = ob + 1 + j;
                    proof {
                        assert(cix(e as int, 1 + j, wi) == base + 1 + j);
                    }
                    let z = match amerge_exec(os[j], c1 as i64, out[ix], x as i64, a2[base + 1 + j]) {
                        Some(z) => z,
                        None => { return (out, false); },
                    };
                    let ghost ob1 = out@;
                    out[ix] = z;
                    proof {
                        assert forall|j2: int| 0 <= j2 < j + 1 implies #[trigger] out@[ob + 1 + j2] as int == amerge(opv[j2],
                            ecount(iv, y, g, pb[0], pb[t as int]), ob0[ob + 1 + j2] as int,
                            ecount(iv, y, g, pb[t as int], pb[t + 1]), eacc(iv, y, exs[j2], opv[j2], g, pb[t as int], pb[t + 1])) by {
                            if j2 < j { assert(out@[ob + 1 + j2] == ob1[ob + 1 + j2]); }
                        }
                    }
                    j = j + 1;
                }
                proof {
                    assert forall|j2: int| 0 <= j2 < na implies #[trigger] out@[ob + 1 + j2] as int
                        == eacc(iv, y, exs[j2], opv[j2], g, pb[0], pb[t + 1]) by {
                        lemma_emerge(iv, y, exs[j2], opv[j2], g, pb[0], pb[t as int], pb[t + 1]);
                    }
                    lemma_emerge(iv, y, exs[0], 0, g, pb[0], pb[t as int], pb[t + 1]);
                }
                c1 = c1 + x;
                t = t + 1;
            }
            let ghost ob2 = out@;
            out[ob] = c1;
            proof {
                assert forall|e2: int| lo <= e2 < e + 1 implies #[trigger] ecells(out@, iv, y, exs, opv, wi, e2 - lo, bid[e2] as int,
                    pb[0], pb[np as int]) by {
                    if e2 < e {
                        assert(ecells(o0, iv, y, exs, opv, wi, e2 - lo, bid[e2] as int, pb[0], pb[np as int]));
                        lemma_row_base(e2 - lo, e - lo, wi);
                        assert(cix(e2 - lo, 0, wi) < ob);
                        assert forall|j2: int| 0 <= j2 < exs.len() implies #[trigger] out@[cix(e2 - lo, 1 + j2, wi)] as int
                            == eacc(iv, y, exs[j2], opv[j2], bid[e2] as int, pb[0], pb[np as int]) by {
                            assert(cix(e2 - lo, 1 + j2, wi) < ob);
                        }
                    } else {
                        assert(cix(e2 - lo, 0, wi) == ob);
                        assert forall|j2: int| 0 <= j2 < exs.len() implies #[trigger] out@[cix(e2 - lo, 1 + j2, wi)] as int
                            == eacc(iv, y, exs[j2], opv[j2], bid[e2] as int, pb[0], pb[np as int]) by {
                            assert(cix(e2 - lo, 1 + j2, wi) == ob + 1 + j2);
                            assert(out@[ob + 1 + j2] == ob2[ob + 1 + j2]);
                        }
                    }
                }
                assert forall|x2: int| (e + 1 - lo) * wi <= x2 < out@.len() implies #[trigger] out@[x2] == 0 by {
                    assert((e + 1 - lo) * wi == ob + w) by (nonlinear_arith) requires ob == (e - lo) * wi, wi == w;
                }
            }
            e = e + 1;
        }
        (out, true)
    }
}
// =========================================================================================== the block

pub open spec fn ek<'a>(eb: &EaBlk<'a>) -> Kern { *eb.kern }

pub open spec fn ep<'a>(eb: &EaBlk<'a>) -> KDP { *eb.p }

pub open spec fn sv(a: &Arc<Shape>) -> Shape { **a }


/// The two-input block's facts: the fused step's link (`scan_fused_join::kd_link`) of the scanned input `x0` and the build
/// input `y`, the kernel's range plan, the table's entries (increasing rows of `y`).
pub open spec fn ea_wf<'a, 'b>(db: Database, env: &Env<'a, 'b>, eb: &EaBlk<'a>) -> bool {
    &&& env.inputs@ == eb.inputs@
    &&& env_ok(env, db)
    &&& env.inputs@.len() == 2
    &&& eb.x0 < 2
    &&& eb.y == 1 - eb.x0
    &&& eb.len0 as int == input_len(db, &env.inputs@[eb.x0 as int])
    &&& eb.ylen as int == input_len(db, &env.inputs@[eb.y as int])
    &&& eb.len0 < NULL_ID
    &&& eb.ylen < NULL_ID
    &&& kd_link(db, env, eb.pv@, eb.ms@, eb.x0 as int, eb.y as int, eb.kq@, eb.pc@, eb.bc@, eb.d@, *eb.kern, *eb.p, eb.bk@)
    &&& kern_wf(*eb.kern, eb.len0 as nat)
    &&& !has_like(*eb.kern)
    &&& plan_ok(*eb.plan, *eb.kern, eb.len0 as nat)
    &&& kdp_wf(*eb.p, eb.len0 as int)
    &&& bid_incr(eb.p.bid@)
    &&& forall|e: int| 0 <= e < eb.p.bid@.len() ==> (#[trigger] eb.p.bid@[e] as int) < eb.ylen
}

/// The block query `gq` (a JOIN tree) of the block: its conjuncts are the step's, total, and its spine low.
pub open spec fn ea_query<'a, 'b>(db: Database, env: &Env<'a, 'b>, eb: &EaBlk<'a>, gq: Query) -> bool {
    &&& eb.pv@ == fl_conjs(gq)
    &&& prod_leaves(fl_tree(gq)).len() == env.inputs@.len()
    &&& forall|k: int| 0 <= k < env.inputs@.len() ==> leaf_ok(db, svals_view(env.ctx@), #[trigger] prod_leaves(fl_tree(gq))[k], &env.inputs@[k])
    &&& conjs_total(db, env, fl_conjs(gq))
    &&& fl_ok(gq, env.ctx@.len() as nat, db.schema)
    &&& spine_inputs(db, svals_view(env.ctx@), prod_leaves(fl_tree(gq)), env.inputs@)
}

pub open spec fn ea_iv<'a>(eb: &EaBlk<'a>) -> Seq<Seq<u32>> {
    kiv(*eb.kern, *eb.p, eb.len0 as int, eb.x0 as int)
}

pub open spec fn ea_n<'a>(eb: &EaBlk<'a>) -> int {
    kx(*eb.kern, *eb.p, 0, eb.len0 as int).len() as int
}

pub open spec fn ykey(iv: Seq<Seq<u32>>, y: int, bid: Seq<u32>, q: int) -> bool {
    exists|e: int| 0 <= e < bid.len() && iv[y][q] == bid[e]
}

pub open spec fn ea_list_ok<'a>(db: Database, inputs: Seq<Input<'a>>, eb: &EaBlk<'a>) -> bool {
    let iv = ea_iv(eb);
    let n = ea_n(eb);
    &&& crate::agent::aggregation::eager_aggregation_correctness::lwf(db, inputs, iv, n)
    &&& forall|q: int| 0 <= q < n ==> #[trigger] rfull(iv, q)
    &&& forall|q: int| 0 <= q < n ==> (#[trigger] iv[eb.y as int][q] as int) < eb.ylen
    &&& forall|q: int| 0 <= q < n ==> #[trigger] ykey(iv, eb.y as int, eb.p.bid@, q)
}

proof fn lemma_kd_ent<'a>(p: KDP, len0: int, r: int)
    requires kdp_wf(p, len0), kd_row(p, r) != KD_NONE,
    ensures (kd_row(p, r) as int) < p.bid@.len(),
{
    let x = kcol_at(p.pc, r);
    assert(p.slot@[x - p.bmin] != KD_NONE);
}

proof fn lemma_ea_good<'a, 'b>(db: Database, env: &Env<'a, 'b>, eb: &EaBlk<'a>, r: u32)
    requires ea_wf(db, env, eb), (r as int) < eb.len0, kok(*eb.kern, *eb.p, r as int),
    ensures
        good(db, env, eb.pv@, eb.ms@, unit_set(2, eb.x0 as int).update(eb.y as int, true),
            single_tuple(2, eb.x0 as int, r).update(eb.y as int, eb.p.bid@[kd_row(*eb.p, r as int) as int])),
{
    let (pv, ms, x0, y, kq, pc, bc, d, kern, p, bk) = (eb.pv@, eb.ms@, eb.x0 as int, eb.y as int, eb.kq@, eb.pc@, eb.bc@, eb.d@, ek(eb), ep(eb), eb.bk@);
    let j0 = unit_set(2, x0);
    lemma_kd_xy(db, env, pv, ms, x0, y, kq, pc, bc, d, kern, p, bk);
    lemma_kd_ent(p, eb.len0 as int, r as int);
    let e = kd_row(p, r as int) as int;
    assert(lazy_ok(db, env, pv, ms, x0, kern));
    assert(cand_ok(db, env, pv, ms, x0, r));
    lemma_kd_key(db, env, pv, ms, x0, y, kq, pc, bc, d, kern, p, bk, r, e);
    assert(cands_ok(db, env, pv, ms, y, p.bid@));
    assert(cand_ok(db, env, pv, ms, y, p.bid@[e]));
    lemma_extend_good(db, env, pv, ms, j0, y, single_tuple(2, x0, r), p.bid@[e], seq![kq], Seq::<usize>::empty());
}

proof fn lemma_ea_full<'a, 'b>(db: Database, env: &Env<'a, 'b>, eb: &EaBlk<'a>, t: Seq<u32>)
    requires ea_wf(db, env, eb),
    ensures
        good(db, env, eb.pv@, eb.ms@, unit_set(2, eb.x0 as int).update(eb.y as int, true), t)
            <==> full_tuple(db, env.inputs@, t) && all_true(db, env, t, eb.pv@),
{
    let (pv, ms, x0, y) = (eb.pv@, eb.ms@, eb.x0 as int, eb.y as int);
    let j2 = unit_set(2, x0).update(y, true);
    lemma_kd_xy(db, env, pv, ms, x0, y, eb.kq@, eb.pc@, eb.bc@, eb.d@, ek(eb), ep(eb), eb.bk@);
    assert forall|k: int| 0 <= k < 2 implies #[trigger] j2[k] by {
        if k != y { assert(k == x0); }
    }
    if good(db, env, pv, ms, j2, t) {
        lemma_good_shaped(db, env, pv, ms, j2, t);
        assert forall|k: int| 0 <= k < 2 implies #[trigger] t[k] < input_len(db, &env.inputs@[k]) by {
            assert(j2[k]);
        }
        assert forall|j: int| 0 <= j < pv.len() implies #[trigger] conj_true(db, env, t, pv[j]) by {
            assert(ms[j].len() == 2);
            assert(subset_of(ms[j], j2));
            lemma_good_conj(db, env, pv, ms, j2, t, j);
        }
    }
    if full_tuple(db, env.inputs@, t) && all_true(db, env, t, pv) {
        reveal(good);
        assert(shaped(db, env.inputs@, j2, t)) by {
            assert forall|k: int| 0 <= k < 2 implies (if j2[k] { #[trigger] t[k] < input_len(db, &env.inputs@[k]) } else { t[k] == NULL_ID }) by {
                assert(j2[k]);
            }
        }
        assert forall|j: int| 0 <= j < pv.len() && subset_of(ms[j], j2) implies #[trigger] conj_true(db, env, t, pv[j]) by {
            assert(conj_true(db, env, t, pv[j]));
        }
    }
}

proof fn lemma_ea_find<'a, 'b>(db: Database, env: &Env<'a, 'b>, eb: &EaBlk<'a>, t: Seq<u32>) -> (q: int)
    requires
        ea_wf(db, env, eb),
        good(db, env, eb.pv@, eb.ms@, unit_set(2, eb.x0 as int).update(eb.y as int, true), t),
    ensures
        0 <= q < ea_n(eb),
        rtup(ea_iv(eb), q) == t,
{
    let (pv, ms, x0, y, kq, pc, bc, d, kern, p, bk) = (eb.pv@, eb.ms@, eb.x0 as int, eb.y as int, eb.kq@, eb.pc@, eb.bc@, eb.d@, ek(eb), ep(eb), eb.bk@);
    let n = eb.len0 as int;
    let j0 = unit_set(2, x0);
    lemma_kd_xy(db, env, pv, ms, x0, y, kq, pc, bc, d, kern, p, bk);
    lemma_restrict_good(db, env, pv, ms, j0, y, t);
    let t0 = t.update(y, NULL_ID);
    lemma_good_shaped(db, env, pv, ms, j0, t0);
    let i = t0[x0];
    assert(t0 =~= single_tuple(2, x0, i));
    assert(cand_ok(db, env, pv, ms, x0, i));
    lemma_cand_lt(db, env, pv, ms, x0, i);
    assert(lazy_ok(db, env, pv, ms, x0, kern));
    assert(kv(kern, i as int) == Truth::True);
    let id = t[y];
    assert(cand_ok(db, env, pv, ms, y, id));
    assert(cands_ok(db, env, pv, ms, y, p.bid@));
    let e = choose|e: int| 0 <= e < p.bid@.len() && p.bid@[e] == id;
    assert(cstep_ok(db, env, pv, ms, j0, y, seq![kq], seq![pc], seq![bc], seq![d]));
    lemma_good_keys(db, env, pv, ms, j0, y, seq![kq], t);
    assert(t == single_tuple(2, x0, i).update(y, p.bid@[e]));
    lemma_kd_key(db, env, pv, ms, x0, y, kq, pc, bc, d, kern, p, bk, i, e);
    assert(kd_row(p, i as int) as int == e);
    assert(kok(kern, p, i as int));
    lemma_kx_props(kern, p, 0, n);
    let xs = kx(kern, p, 0, n);
    assert(xs.contains(i));
    let q = choose|q: int| 0 <= q < xs.len() && xs[q] == i;
    lemma_kiv(kern, p, n, x0, q);
    let u = rtup(ea_iv(eb), q);
    assert(u =~= t) by {
        assert(u[x0] == i);
        assert(u[y] == id);
        assert forall|k: int| 0 <= k < 2 implies u[k] == t[k] by {
            if k == x0 { assert(t[x0] == t0[x0]); } else { assert(k == y); }
        }
    }
    q
}

pub proof fn lemma_ea_exact<'a, 'b>(db: Database, env: &Env<'a, 'b>, eb: &EaBlk<'a>)
    requires ea_wf(db, env, eb),
    ensures
        crate::agent::aggregation::eager_aggregation_correctness::tl_exact(db, env, eb.pv@, crate::agent::aggregation::eager_aggregation_correctness::ltups(ea_iv(eb), ea_n(eb))),
        ea_list_ok(db, env.inputs@, eb),
{
    let (pv, ms, x0, y, kern, p) = (eb.pv@, eb.ms@, eb.x0 as int, eb.y as int, ek(eb), ep(eb));
    let n = eb.len0 as int;
    let iv = ea_iv(eb);
    let nn = ea_n(eb);
    let ts = crate::agent::aggregation::eager_aggregation_correctness::ltups(iv, nn);
    let j2 = unit_set(2, x0).update(y, true);
    lemma_kx_props(kern, p, 0, n);
    let xs = kx(kern, p, 0, n);
    // each list tuple: a good pair
    assert forall|q: int| 0 <= q < nn implies {
        &&& full_tuple(db, env.inputs@, #[trigger] rtup(iv, q))
        &&& all_true(db, env, rtup(iv, q), pv)
        &&& tuple_ok(db, env.inputs@, rtup(iv, q))
        &&& rfull(iv, q)
        &&& (iv[y][q] as int) < eb.ylen
        &&& ykey(iv, y, p.bid@, q)
    } by {
        lemma_kiv(kern, p, n, x0, q);
        let r = xs[q];
        lemma_ea_good(db, env, eb, r);
        let e = kd_row(p, r as int) as int;
        lemma_kd_ent(p, n, r as int);
        let t2 = single_tuple(2, x0, r).update(y, p.bid@[e]);
        assert(rtup(iv, q) =~= t2) by {
            assert forall|k: int| 0 <= k < 2 implies rtup(iv, q)[k] == t2[k] by {
                if k != x0 { assert(k == y); }
            }
        }
        lemma_ea_full(db, env, eb, t2);
        assert(tuple_ok(db, env.inputs@, t2)) by {
            assert forall|k: int| 0 <= k < 2 implies (#[trigger] t2[k] == NULL_ID || t2[k] < input_len(db, &env.inputs@[k])) by {}
        }
        assert(rfull(iv, q)) by {
            assert forall|k: int| 0 <= k < iv.len() implies #[trigger] iv[k][q] != NULL_ID by {
                assert(iv[k][q] == rtup(iv, q)[k]);
                assert(t2[k] < input_len(db, &env.inputs@[k]));
                lemma_input_len_bound(db, env, k);
            }
        }
        assert(iv[y][q] == p.bid@[e]);
    }
    assert(ts.no_duplicates()) by {
        assert forall|i: int, j: int| 0 <= i < ts.len() && 0 <= j < ts.len() && i != j implies ts[i] != ts[j] by {
            lemma_kiv_dist(kern, p, n, x0, i, j);
        }
    }
    assert forall|x: Seq<u32>| #[trigger] ts.contains(x) <==> full_tuple(db, env.inputs@, x) && all_true(db, env, x, pv) by {
        if ts.contains(x) {
            let q = choose|q: int| 0 <= q < ts.len() && ts[q] == x;
            assert(ts[q] == rtup(iv, q));
        }
        if full_tuple(db, env.inputs@, x) && all_true(db, env, x, pv) {
            lemma_ea_full(db, env, eb, x);
            let q = lemma_ea_find(db, env, eb, x);
            assert(ts[q] == x);
        }
    }
    assert(crate::agent::aggregation::eager_aggregation_correctness::lwf(db, env.inputs@, iv, nn)) by {
        if nn > 0 { lemma_kiv(kern, p, n, x0, 0); } else {
            assert forall|k: int| 0 <= k < iv.len() implies (#[trigger] iv[k]).len() == nn by {}
        }
        assert forall|q: int| 0 <= q < nn implies tuple_ok(db, env.inputs@, #[trigger] rtup(iv, q)) by {}
    }
}
// =========================================================================================== the driver

/// The merged cells of every entry of the block's table over the whole pair list, under one shape or two (`two`):
/// rows of `w` cells (the count, then the arguments of `sh`, then of `sh2`) (`None`: a failed task, an argument
/// without a value or an overflow).
pub fn ea_cells<'a, 'b>(env: &Env<'a, 'b>, eb: &EaBlk<'a>, sh: &Arc<Shape>, sh2: &Arc<Shape>, two: bool, workers: usize,
    dispatch: &mut Dispatch, Ghost(db): Ghost<Database>) -> (r: Option<(Vec<i128>, usize)>)
    requires
        1 <= workers <= MAX_WORKERS,
        ea_wf(db, env, eb),
        shape_wf(**sh),
        two ==> shape_wf(**sh2),
    ensures
        r matches Some((cel, w)) ==> {
            let exs = ea_exs(sv(sh), sv(sh2), two);
            &&& w == 1 + exs.len()
            &&& cel@.len() == eb.p.bid@.len() * w
            &&& eb.p.bid@.len() * w < 0x1_0000_0000
            &&& cells_ea(cel@, ea_iv(eb), eb.y as int, exs, ea_ops(**sh, **sh2, two), w as int, eb.p.bid@, 0, ea_n(eb))
            &&& args_ok(ea_iv(eb), exs, 0, ea_n(eb))
        },
{
    let ghost exs = ea_exs(sv(sh), sv(sh2), two);
    let ghost opv = ea_ops(sv(sh), sv(sh2), two);
    let ghost kg = ek(eb);
    let ghost pg = ep(eb);
    let ghost bid = pg.bid@;
    let ghost iv = ea_iv(eb);
    let ghost yi = eb.y as int;
    proof { lemma_exs_wf(sv(sh), sv(sh2), two); }
    let m = eb.p.bid.len();
    let na1 = sh.na;
    if two && sh2.na >= 0x100 {
        return None;
    }
    let na = if two { na1 + sh2.na } else { na1 };
    if m == 0 || na >= 0x100 || m >= 0x100_0000 {
        return None;
    }
    let w = na + 1;
    let ghost wi = w as int;
    proof {
        assert(m * w < 0x1_0000_0000) by (nonlinear_arith) requires m < 0x100_0000, w <= 0x100;
    }
    let (parts, Ghost(pb)) = ea_scan(env, eb, sh, sh2, two, w, workers, dispatch, Ghost(db))?;
    proof {
        assert(exs_wf(exs, opv));
    }
    let mut ops: Vec<u8> = Vec::with_capacity(na);
    let mut j: usize = 0;
    while j < na
        invariant j <= na, na == exs.len(), na1 == sh.na, two ==> na == na1 + sh2.na, !two ==> na == na1,
            shape_wf(**sh), two ==> shape_wf(**sh2), opv == ea_ops(**sh, **sh2, two),
            ops@ == opv.subrange(0, j as int),
            opv.len() == na,
        decreases na - j,
    {
        let op = if j < na1 { sh.ops[j] } else { sh2.ops[j - na1] };
        proof {
            if j >= na1 { assert(two); assert(opv[j as int] == sh2.ops@[j - na1]); } else { assert(opv[j as int] == sh.ops@[j as int]); }
        }
        ops.push(op);
        proof { assert(ops@ =~= opv.subrange(0, j + 1)); }
        j = j + 1;
    }
    proof { assert(ops@ =~= opv); }
    let cel = ea_merge(parts, Ghost(pb), ops, w, m, workers, dispatch, Ghost(iv), Ghost(yi), Ghost(exs), Ghost(bid), Ghost(ea_n(eb)))?;
    Some((cel, w))
}

/// The scan tasks' cells (task `t` over the list positions `pb[t] .. pb[t + 1]`, together `0 .. ea_n`), every argument
/// evaluating on every pair (`None`: a failed task).
fn ea_scan<'a, 'b>(env: &Env<'a, 'b>, eb: &EaBlk<'a>, sh: &Arc<Shape>, sh2: &Arc<Shape>, two: bool, w: usize, workers: usize,
    dispatch: &mut Dispatch, Ghost(db): Ghost<Database>) -> (r: Option<(Vec<Vec<i128>>, Ghost<Seq<int>>)>)
    requires
        1 <= workers <= MAX_WORKERS,
        ea_wf(db, env, eb),
        shape_wf(**sh),
        two ==> shape_wf(**sh2),
        w == 1 + ea_exs(sv(sh), sv(sh2), two).len(),
        eb.p.bid@.len() * w < 0x1_0000_0000,
    ensures
        r matches Some((parts, pb)) ==> {
            &&& parts_ok(parts@, ea_iv(eb), eb.y as int, ea_exs(sv(sh), sv(sh2), two), ea_ops(sv(sh), sv(sh2), two), w as int,
                    eb.p.bid@, pb@)
            &&& pb@[0] == 0
            &&& pb@[parts@.len() as int] == ea_n(eb)
            &&& args_ok(ea_iv(eb), ea_exs(sv(sh), sv(sh2), two), 0, ea_n(eb))
        },
{
    let ghost exs = ea_exs(sv(sh), sv(sh2), two);
    let ghost opv = ea_ops(sv(sh), sv(sh2), two);
    let ghost kg = ek(eb);
    let ghost pg = ep(eb);
    let ghost bid = pg.bid@;
    let ghost iv = ea_iv(eb);
    let ghost yi = eb.y as int;
    let m = eb.p.bid.len();
    let len0 = eb.len0;
    let n = len0;
    let x0 = eb.x0;
    // scan tasks over about `workers` ranges
    let seg: usize = len0 / workers + 1;
    let mut tasks: Vec<EaTask> = Vec::new();
    let ghost mut bnds: Seq<int> = seq![0int];
    let mut lo: usize = 0;
    while lo < len0 && tasks.len() < workers
        invariant
            ea_wf(db, env, eb),
            kg == *eb.kern,
            pg == *eb.p,
            bid == pg.bid@,
            m == bid.len(),
            shape_wf(**sh),
            two ==> shape_wf(**sh2),
            exs == ea_exs(**sh, **sh2, two),
            w == 1 + exs.len(),
            m * w < 0x1_0000_0000,
            n == len0,
            len0 == eb.len0,
            x0 == eb.x0,
            lo <= len0,
            seg >= 1,
            tasks@.len() <= workers,
            workers <= MAX_WORKERS,
            bnds.len() == tasks@.len() + 1,
            bnds[0] == 0,
            bnds[tasks@.len() as int] == lo,
            forall|t: int| 0 <= t < tasks@.len() ==> {
                &&& (#[trigger] tasks@[t]).pre()
                &&& *tasks@[t].kern == kg
                &&& *tasks@[t].p == pg
                &&& *tasks@[t].sh == **sh
                &&& *tasks@[t].sh2 == **sh2
                &&& tasks@[t].two == two
                &&& tasks@[t].n == n
                &&& tasks@[t].x0 == x0
                &&& tasks@[t].w == w
                &&& tasks@[t].cel@.len() == m * w
                &&& tasks@[t].lo as int == bnds[t]
                &&& tasks@[t].hi as int == bnds[t + 1]
                &&& bnds[t] <= bnds[t + 1]
            },
        decreases len0 - lo,
    {
        let hi: usize = if len0 - lo < seg { len0 } else { lo + seg };
        let buf: Vec<u32> = crate::agent::support::zeroed_buffers::zero_u32_fresh(KD_CH);
        let mut tup: Vec<u32> = Vec::with_capacity(2);
        tup.push(0);
        tup.push(0);
        let cel: Vec<i128> = crate::agent::support::zeroed_buffers::zero_i128_fresh(m * w);
        let task = EaTask {
            kern: eb.kern.clone(), plan: eb.plan.clone(), p: eb.p.clone(), sh: sh.clone(), sh2: sh2.clone(), two,
            n, x0, lo, hi, w, buf, tup, cel,
        };
        proof {
            assert(task.pre()) by {
                assert(forall|x: int| 0 <= x < task.cel@.len() ==> #[trigger] task.cel@[x] == 0);
            }
        }
        let ghost t0 = tasks@;
        tasks.push(task);
        proof {
            bnds = bnds.push(hi as int);
            assert forall|t: int| 0 <= t < tasks@.len() implies {
                &&& (#[trigger] tasks@[t]).pre()
                &&& *tasks@[t].kern == kg
                &&& *tasks@[t].p == pg
                &&& *tasks@[t].sh == **sh
                &&& *tasks@[t].sh2 == **sh2
                &&& tasks@[t].two == two
                &&& tasks@[t].n == n
                &&& tasks@[t].x0 == x0
                &&& tasks@[t].w == w
                &&& tasks@[t].cel@.len() == m * w
                &&& tasks@[t].lo as int == bnds[t]
                &&& tasks@[t].hi as int == bnds[t + 1]
                &&& bnds[t] <= bnds[t + 1]
            } by {
                if t < t0.len() { assert(tasks@[t] == t0[t]); }
            }
        }
        lo = hi;
    }
    if lo < len0 {
        return None;
    }
    let ghost ts = tasks@;
    let nt = tasks.len();
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { return None; },
    };
    let ghost ov = outs@;
    let ghost pb = Seq::new((nt + 1) as nat, |t: int| kpos(kg, pg, bnds[t]));
    let mut outs = outs;
    let mut parts: Vec<Vec<i128>> = Vec::with_capacity(nt);
    let mut i: usize = 0;
    while outs.len() > 0
        invariant
            nt == ts.len(),
            ov.len() == nt,
            i + outs@.len() == nt,
            outs@ == ov.subrange(i as int, nt as int),
            parts@.len() == i,
            m == bid.len(),
            bid == pg.bid@,
            bnds.len() == nt + 1,
            pb.len() == nt + 1,
            forall|t: int| 0 <= t <= nt ==> #[trigger] pb[t] == kpos(kg, pg, bnds[t]),
            bnds[0] == 0,
            iv == kiv(kg, pg, n as int, x0 as int),
            yi == 1 - x0 as int,
            exs == ea_exs(**sh, **sh2, two),
            opv == ea_ops(**sh, **sh2, two),
            forall|t: int| 0 <= t < nt ==> (#[trigger] ts[t]).post(ov[t]) && ts[t].pre() && *ts[t].kern == kg && *ts[t].p == pg
                && *ts[t].sh == **sh && *ts[t].sh2 == **sh2 && ts[t].two == two && ts[t].n == n && ts[t].x0 == x0
                && ts[t].w == w && ts[t].cel@.len() == m * w
                && ts[t].lo as int == bnds[t] && ts[t].hi as int == bnds[t + 1] && bnds[t] <= bnds[t + 1],
            n < 0x1_0000_0000,
            bnds[nt as int] <= n,
            forall|t: int| 0 <= t < i ==> (#[trigger] parts@[t])@.len() == bid.len() * w,
            forall|t: int| 0 <= t < i ==> cells_ea((#[trigger] parts@[t])@, iv, yi, exs, opv, w as int, bid, pb[t], pb[t + 1]),
            forall|t: int| 0 <= t < i ==> #[trigger] pb[t] <= pb[t + 1],
            args_ok(iv, exs, 0, pb[i as int]),
        decreases outs@.len(),
    {
        let o = outs.remove(0);
        proof {
            assert(o == ov[i as int]);
            assert(outs@ =~= ov.subrange(i + 1, nt as int));
            assert(ts[i as int].post(ov[i as int]));
        }
        let (a2, ok) = o;
        if !ok {
            return None;
        }
        proof {
            lemma_kpos_mono(kg, pg, bnds[i as int], bnds[i + 1]);
            assert(pb[i as int] == kpos(kg, pg, bnds[i as int]));
            assert(pb[i + 1] == kpos(kg, pg, bnds[i + 1]));
            assert forall|q: int, j: int| 0 <= q < pb[i + 1] && 0 <= j < exs.len() implies
                #[trigger] nx_spec(exs[j], rtup(iv, q)) is Some by {
                if q >= pb[i as int] {
                    assert(args_ok(iv, exs, pb[i as int], pb[i + 1]));
                }
            }
        }
        proof {
            let tk = ts[i as int];
            assert(tk.post(ov[i as int]));
            assert(*tk.kern == kg && *tk.p == pg && *tk.sh == **sh && *tk.sh2 == **sh2 && tk.two == two);
            assert(kiv(*tk.kern, *tk.p, tk.n as int, tk.x0 as int) == iv);
            assert(ea_exs(*tk.sh, *tk.sh2, tk.two) == exs);
            assert(ea_ops(*tk.sh, *tk.sh2, tk.two) == opv);
            assert(kpos(*tk.kern, *tk.p, tk.lo as int) == pb[i as int]);
            assert(kpos(*tk.kern, *tk.p, tk.hi as int) == pb[i + 1]);
            assert(a2@ == ov[i as int].0@);
            assert(a2@.len() == bid.len() * w);
            assert(cells_ea(a2@, iv, yi, exs, opv, w as int, bid, pb[i as int], pb[i + 1]));
        }
        let ghost p0 = parts@;
        parts.push(a2);
        proof {
            assert forall|t: int| 0 <= t < i + 1 implies (#[trigger] parts@[t])@.len() == bid.len() * w
                && cells_ea(parts@[t]@, iv, yi, exs, opv, w as int, bid, pb[t], pb[t + 1]) by {
                if t < i { assert(parts@[t] == p0[t]); }
            }
        }
        i = i + 1;
    }
    proof {
        assert(bnds[nt as int] == len0 as int) by {
            if nt == 0 {
                assert(len0 == 0);
            } else {
                assert(ts[nt - 1].hi as int == bnds[nt as int]);
            }
        }
        assert(pb[0] == 0);
        assert(pb[nt as int] == ea_n(eb));
        assert(parts_ok(parts@, iv, yi, exs, opv, w as int, bid, pb));
    }
    Some((parts, Ghost(pb)))
}

/// The scan tasks' cells merged per entry on merge tasks over entry ranges (`None`: a failed task or an overflow).
fn ea_merge(parts: Vec<Vec<i128>>, Ghost(pb): Ghost<Seq<int>>, ops: Vec<u8>, w: usize, m: usize, workers: usize,
    dispatch: &mut Dispatch, Ghost(iv): Ghost<Seq<Seq<u32>>>, Ghost(yi): Ghost<int>, Ghost(exs): Ghost<Seq<NExpr>>,
    Ghost(bid): Ghost<Seq<u32>>, Ghost(nn): Ghost<int>) -> (r: Option<Vec<i128>>)
    requires
        1 <= workers <= MAX_WORKERS,
        parts_ok(parts@, iv, yi, exs, ops@, w as int, bid, pb),
        pb[0] == 0,
        pb[parts@.len() as int] == nn,
        exs_wf(exs, ops@),
        w == 1 + exs.len(),
        m == bid.len(),
        m < 0x100_0000,
        m * w < 0x1_0000_0000,
    ensures
        r matches Some(cel) ==> cel@.len() == m * w && cells_ea(cel@, iv, yi, exs, ops@, w as int, bid, 0, nn),
{
    hide(parts_ok);
    let ghost opv = ops@;
    let nt = parts.len();
    let pa = Arc::new(parts);
    let oa = Arc::new(ops);
    proof {
        assert(m <= m * w) by (nonlinear_arith) requires w >= 1;
    }
    let mt: usize = if workers < 2 || m < 0x4000 { 1 } else { workers };
    let mseg: usize = m / mt + 1;
    let mut mts: Vec<EaMerge> = Vec::new();
    let ghost mut mb: Seq<int> = seq![0int];
    let mut lo: usize = 0;
    while lo < m && mts.len() < mt
        invariant
            lo <= m,
            mseg >= 1,
            mts@.len() <= mt,
            mt <= MAX_WORKERS,
            m == bid.len(),
            m * w < 0x1_0000_0000,
            w == 1 + exs.len(),
            (*oa)@ == opv,
            exs_wf(exs, opv),
            parts_ok((*pa)@, iv, yi, exs, opv, w as int, bid, pb),
            mb.len() == mts@.len() + 1,
            mb[0] == 0,
            mb[mts@.len() as int] == lo,
            forall|t: int| 0 <= t < mts@.len() ==> {
                &&& (#[trigger] mts@[t]).pre()
                &&& *mts@[t].parts == *pa
                &&& mts@[t].ops@ == opv
                &&& mts@[t].w == w
                &&& mts@[t].iv@ == iv
                &&& mts@[t].y@ == yi
                &&& mts@[t].exs@ == exs
                &&& mts@[t].bid@ == bid
                &&& mts@[t].pb@ == pb
                &&& mts@[t].lo as int == mb[t]
                &&& mts@[t].hi as int == mb[t + 1]
                &&& mb[t] <= mb[t + 1]
            },
        decreases m - lo,
    {
        let hi: usize = if m - lo < mseg { m } else { lo + mseg };
        proof {
            assert((hi - lo) * w <= m * w) by (nonlinear_arith) requires hi - lo <= m, w >= 1;
        }
        let out = crate::agent::support::zeroed_buffers::zero_i128((hi - lo) * w);
        let task = EaMerge { parts: pa.clone(), ops: oa.clone(), w, lo, hi, out, iv: Ghost(iv), y: Ghost(yi), exs: Ghost(exs),
            bid: Ghost(bid), pb: Ghost(pb) };
        proof {
            assert(task.pre()) by {
                assert(forall|x: int| 0 <= x < task.out@.len() ==> #[trigger] task.out@[x] == 0);
            }
        }
        let ghost t0 = mts@;
        mts.push(task);
        proof {
            mb = mb.push(hi as int);
            assert forall|t: int| 0 <= t < mts@.len() implies {
                &&& (#[trigger] mts@[t]).pre()
                &&& *mts@[t].parts == *pa
                &&& mts@[t].ops@ == opv
                &&& mts@[t].w == w
                &&& mts@[t].iv@ == iv
                &&& mts@[t].y@ == yi
                &&& mts@[t].exs@ == exs
                &&& mts@[t].bid@ == bid
                &&& mts@[t].pb@ == pb
                &&& mts@[t].lo as int == mb[t]
                &&& mts@[t].hi as int == mb[t + 1]
                &&& mb[t] <= mb[t + 1]
            } by {
                if t < t0.len() { assert(mts@[t] == t0[t]); }
            }
        }
        lo = hi;
    }
    if lo < m {
        return None;
    }
    let ghost mts_v = mts@;
    let nmt = mts.len();
    let mouts = match fork_join(dispatch, mts) {
        Ok(o) => o,
        Err(_) => { return None; },
    };
    let ghost mo = mouts@;
    let mut mouts = mouts;
    let mut cel: Vec<i128> = Vec::with_capacity(m * w);
    let mut i: usize = 0;
    proof { lemma_cix(m as int, w as int); }
    while mouts.len() > 0
        invariant
            nmt == mts_v.len(),
            mo.len() == nmt,
            i + mouts@.len() == nmt,
            mouts@ == mo.subrange(i as int, nmt as int),
            mb.len() == nmt + 1,
            mb[0] == 0,
            pb[0] == 0,
            pb[nt as int] == nn,
            (*pa)@.len() == nt,
            m == bid.len(),
            w >= 1,
            m * w < 0x1_0000_0000,
            forall|t: int| 0 <= t < nmt ==> (#[trigger] mts_v[t]).post(mo[t]) && mts_v[t].pre()
                && *mts_v[t].parts == *pa && mts_v[t].ops@ == opv && mts_v[t].w == w
                && mts_v[t].iv@ == iv && mts_v[t].y@ == yi && mts_v[t].exs@ == exs && mts_v[t].bid@ == bid && mts_v[t].pb@ == pb
                && mts_v[t].lo as int == mb[t] && mts_v[t].hi as int == mb[t + 1] && mb[t] <= mb[t + 1],
            cel@.len() == mb[i as int] * w,
            forall|e: int| 0 <= e < mb[i as int] ==> #[trigger] ecells(cel@, iv, yi, exs, opv, w as int, e, bid[e] as int, 0, nn),
        decreases mouts@.len(),
    {
        let o = mouts.remove(0);
        proof {
            assert(o == mo[i as int]);
            assert(mouts@ =~= mo.subrange(i + 1, nmt as int));
            assert(mts_v[i as int].post(mo[i as int]));
        }
        let (v, ok) = o;
        if !ok {
            return None;
        }
        let ghost c0 = cel@;
        let ghost (l1, h1) = (mb[i as int], mb[i + 1]);
        let mut v = v;
        cel.append(&mut v);
        proof {
            assert(cel@ == c0 + mo[i as int].0@);
            assert(cel@.len() == h1 * w) by (nonlinear_arith) requires cel@.len() == l1 * w + (h1 - l1) * w;
            assert forall|e: int| 0 <= e < h1 implies #[trigger] ecells(cel@, iv, yi, exs, opv, w as int, e, bid[e] as int, 0, nn) by {
                let wi = w as int;
                if e < l1 {
                    assert(ecells(c0, iv, yi, exs, opv, wi, e, bid[e] as int, 0, nn));
                    lemma_row_base(e, l1, wi);
                    assert(cel@[cix(e, 0, wi)] == c0[cix(e, 0, wi)]);
                    assert forall|j2: int| 0 <= j2 < exs.len() implies #[trigger] cel@[cix(e, 1 + j2, wi)] as int
                        == eacc(iv, yi, exs[j2], opv[j2], bid[e] as int, 0, nn) by {
                        assert(cel@[cix(e, 1 + j2, wi)] == c0[cix(e, 1 + j2, wi)]);
                    }
                } else {
                    let ov2 = mo[i as int].0@;
                    assert(ecells(ov2, iv, yi, exs, opv, wi, e - l1, bid[e] as int, pb[0], pb[nt as int]));
                    assert forall|k: int| 0 <= k < wi implies #[trigger] cix(e, k, wi) == l1 * wi + cix(e - l1, k, wi) by {
                        assert(e * wi + k == l1 * wi + ((e - l1) * wi + k)) by (nonlinear_arith);
                    }
                    lemma_row_base(e - l1, h1 - l1, wi);
                    assert(cel@[cix(e, 0, wi)] == ov2[cix(e - l1, 0, wi)]);
                    assert forall|j2: int| 0 <= j2 < exs.len() implies #[trigger] cel@[cix(e, 1 + j2, wi)] as int
                        == eacc(iv, yi, exs[j2], opv[j2], bid[e] as int, 0, nn) by {
                        assert(cix(e, 1 + j2, wi) == l1 * wi + cix(e - l1, 1 + j2, wi));
                        assert(cel@[cix(e, 1 + j2, wi)] == ov2[cix(e - l1, 1 + j2, wi)]);
                    }
                }
            }
        }
        i = i + 1;
    }
    proof {
        assert(mb[nmt as int] == m as int) by {
            if nmt == 0 { assert(m == 0); } else { assert(mts_v[nmt - 1].hi as int == mb[nmt as int]); }
        }
        reveal(cells_ea);
        assert(cells_ea(cel@, iv, yi, exs, opv, w as int, bid, 0, nn));
    }
    Some(cel)
}

// =========================================================================================== the compact list

/// The compact list of a row-id shape whose arguments are the cells `off .. off + sh.na` of each row: the entries
/// with pairs, in entry order (increasing rows of `y`) (`None`: a count beyond `i64`).
pub fn ea_list(cel: &Vec<i128>, w: usize, off: usize, sh: &Shape, bid: &Vec<u32>, Ghost(iv): Ghost<Seq<Seq<u32>>>,
    Ghost(y): Ghost<int>, Ghost(ylen): Ghost<int>, Ghost(n): Ghost<int>, Ghost(exs): Ghost<Seq<NExpr>>, Ghost(ops): Ghost<Seq<u8>>)
    -> (r: Option<CList>)
    requires
        rid_shape(*sh, y, ylen),
        0 <= y < iv.len(),
        0 <= n,
        w == 1 + exs.len(),
        1 <= off,
        off + sh.na <= w,
        forall|j: int| 0 <= j < sh.na ==> #[trigger] exs[off - 1 + j] == sh.exprs@[j] && ops[off - 1 + j] == sh.ops@[j],
        cel@.len() == bid@.len() * w,
        bid@.len() * w < 0x1_0000_0000,
        cells_ea(cel@, iv, y, exs, ops, w as int, bid@, 0, n),
        args_ok(iv, exs, 0, n),
        bid_incr(bid@),
        forall|e: int| 0 <= e < bid@.len() ==> (#[trigger] bid@[e] as int) < ylen,
        forall|q: int| 0 <= q < n ==> #[trigger] rfull(iv, q),
        forall|q: int| 0 <= q < n ==> (#[trigger] iv[y][q] as int) < ylen,
        forall|q: int| 0 <= q < n ==> #[trigger] ykey(iv, y, bid@, q),
    ensures
        r matches Some(l) ==> cl_ok(*sh, iv, 0, n, l),
{
    let ghost s = *sh;
    let ghost wi = w as int;
    let ghost bv = bid@;
    let m = bid.len();
    let na = sh.na;
    let ghost nai = na as int;
    proof {
        lemma_cix(m as int, wi);
        assert(!s.vc);
        assert(rads(s)[0] == s.radix@[0] as int);
        assert(prodr(rads(s), 0) == 1);
        assert(s.ng as int == s.radix@[0]);
    }
    let mut pos: Vec<usize> = Vec::new();
    let mut cnt: Vec<i64> = Vec::new();
    let mut acc: Vec<i128> = Vec::new();
    let nn: Vec<i64> = Vec::new();
    let ghost mut src: Seq<int> = Seq::empty();
    let mut e: usize = 0;
    while e < m
        invariant
            s == *sh,
            rid_shape(s, y, ylen),
            0 <= y < iv.len(),
            wi == w as int,
            w == 1 + exs.len(),
            1 <= off,
            off + na <= w,
            na == s.na,
            nai == na as int,
            s.ng as int == s.radix@[0],
            forall|j: int| 0 <= j < s.na ==> #[trigger] exs[off - 1 + j] == s.exprs@[j] && ops[off - 1 + j] == s.ops@[j],
            m == bv.len(),
            bv == bid@,
            cel@.len() == m * w,
            m * w < 0x1_0000_0000,
            cells_ea(cel@, iv, y, exs, ops, wi, bv, 0, n),
            bid_incr(bv),
            forall|e2: int| 0 <= e2 < m ==> (#[trigger] bv[e2] as int) < ylen,
            forall|q: int| 0 <= q < n ==> (#[trigger] iv[y][q] as int) < ylen,
            e <= m,
            pos@.len() == cnt@.len(),
            src.len() == pos@.len(),
            acc@.len() == pos@.len() * na,
            nn@.len() == 0,
            forall|o: int| 0 <= o < pos@.len() ==> 0 <= #[trigger] src[o] < e && pos@[o] as int == bv[src[o]] as int,
            forall|o1: int, o2: int| 0 <= o1 < o2 < pos@.len() ==> #[trigger] src[o1] < #[trigger] src[o2],
            forall|o: int| 0 <= o < pos@.len() ==> (#[trigger] pos@[o] as int) < s.ng && cnt@[o] > 0,
            forall|o: int| 0 <= o < pos@.len() ==> #[trigger] cells_at(s, iv, 0, n, cnt@, acc@, nn@, o, pos@[o] as int),
            forall|e2: int| 0 <= e2 < e && ecount(iv, y, #[trigger] bv[e2] as int, 0, n) > 0 ==> listed(pos@, pos@.len() as int, bv[e2] as int),
        decreases m - e,
    {
        proof { lemma_row_base(e as int, m as int, wi); }
        let base = e * w;
        let c = cel[base];
        proof {
            lemma_cells_get(cel@, iv, y, exs, ops, wi, bv, 0, n, e as int);
            assert(cix(e as int, 0, wi) == base);
        }
        if c > 0 {
            if c > 0x7fff_ffff_ffff_ffff {
                return None;
            }
            let ghost p0 = pos@;
            let ghost k0 = cnt@;
            let ghost u0 = acc@;
            let ghost o = p0.len() as int;
            let g = bid[e];
            pos.push(g as usize);
            cnt.push(c as i64);
            let mut j: usize = 0;
            while j < na
                invariant
                    j <= na,
                    na == s.na,
                    nai == na as int,
                    wi == w as int,
                    off + na <= w,
                    base == e * w,
                    base + w <= m * w,
                    cel@.len() == m * w,
                    m * w < 0x1_0000_0000,
                    acc@.len() == o * nai + j,
                    u0.len() == o * nai,
                    forall|x: int| 0 <= x < u0.len() ==> #[trigger] acc@[x] == u0[x],
                    forall|j2: int| 0 <= j2 < j ==> #[trigger] acc@[o * nai + j2] == cel@[base + off + j2],
                decreases na - j,
            {
                let x = cel[base + off + j];
                acc.push(x);
                j = j + 1;
            }
            proof {
                let gi = g as int;
                src = src.push(e as int);
                assert(acc@.len() == pos@.len() * na) by (nonlinear_arith) requires acc@.len() == o * nai + nai, pos@.len() == o + 1, nai == na;
                lemma_gsame_cnt(s, y, ylen, iv, gi, 0, n);
                assert forall|j2: int| 0 <= j2 < s.na implies #[trigger] acc@[cix(o, j2, nai)] as int == gacc(s, iv, j2, gi, 0, n) by {
                    lemma_gsame(s, y, ylen, iv, gi, j2, 0, n);
                    assert(cix(o, j2, nai) == o * nai + j2);
                    assert(cix(e as int, 1 + (off - 1 + j2), wi) == base + off + j2);
                    assert(exs[off - 1 + j2] == s.exprs@[j2]);
                }
                assert(cells_at(s, iv, 0, n, cnt@, acc@, nn@, o, pos@[o] as int));
                assert forall|o2: int| 0 <= o2 < o implies #[trigger] cells_at(s, iv, 0, n, cnt@, acc@, nn@, o2, pos@[o2] as int) by {
                    assert(cells_at(s, iv, 0, n, k0, u0, nn@, o2, p0[o2] as int));
                    assert(pos@[o2] == p0[o2]);
                    assert(cnt@[o2] == k0[o2]);
                    assert forall|j2: int| 0 <= j2 < s.na implies #[trigger] acc@[cix(o2, j2, nai)] as int == gacc(s, iv, j2, pos@[o2] as int, 0, n) by {
                        lemma_row_base(o2, o, nai);
                        assert(acc@[cix(o2, j2, nai)] == u0[cix(o2, j2, nai)]);
                    }
                }
                assert forall|e2: int| 0 <= e2 < e + 1 && ecount(iv, y, #[trigger] bv[e2] as int, 0, n) > 0 implies
                    listed(pos@, pos@.len() as int, bv[e2] as int) by {
                    if e2 < e {
                        let o3 = choose|o3: int| 0 <= o3 < o && #[trigger] p0[o3] as int == bv[e2] as int;
                        assert(pos@[o3] == p0[o3]);
                    } else {
                        assert(pos@[o] as int == bv[e2] as int);
                    }
                }
                assert forall|o1: int| 0 <= o1 < pos@.len() implies 0 <= #[trigger] src[o1] < e + 1 && pos@[o1] as int == bv[src[o1]] as int by {
                    if o1 < o { assert(pos@[o1] == p0[o1]); }
                }
                assert forall|o1: int| 0 <= o1 < pos@.len() implies (#[trigger] pos@[o1] as int) < s.ng && cnt@[o1] > 0 by {
                    if o1 < o { assert(pos@[o1] == p0[o1]); assert(cnt@[o1] == k0[o1]); }
                }
            }
        } else {
            proof {
                assert forall|e2: int| 0 <= e2 < e + 1 && ecount(iv, y, #[trigger] bv[e2] as int, 0, n) > 0 implies
                    listed(pos@, pos@.len() as int, bv[e2] as int) by {
                    if e2 == e {
                        assert(cel@[cix(e as int, 0, wi)] as int == ecount(iv, y, bv[e2] as int, 0, n));
                    }
                }
            }
        }
        e = e + 1;
    }
    let l = CList { pos, cnt, acc, nn };
    proof {
        let pv = l.pos@;
        assert forall|o1: int, o2: int| 0 <= o1 < o2 < pv.len() implies pv[o1] < pv[o2] by {
            assert(src[o1] < src[o2]);
            assert(bv[src[o1]] < bv[src[o2]]);
        }
        assert forall|r: int| 0 <= r < n implies #[trigger] rgood(s, iv, r) by {
            let tup = rtup(iv, r);
            assert(tup[y] == iv[y][r]);
            lemma_gidx_rid(s, y, ylen, tup);
            assert forall|j: int| 0 <= j < s.na implies anull(s, j, tup) || #[trigger] nx_spec(s.exprs@[j], tup) is Some by {
                assert(exs[off - 1 + j] == s.exprs@[j]);
                assert(nx_spec(exs[off - 1 + j], rtup(iv, r)) is Some);
            }
        }
        assert forall|i: int| 0 <= i < s.ng && #[trigger] gcount(s, iv, i, 0, n) > 0 implies listed(pv, pv.len() as int, i) by {
            lemma_gsame_cnt(s, y, ylen, iv, i, 0, n);
            let q = lemma_ecount_witness(iv, y, i, 0, n);
            assert(ykey(iv, y, bv, q));
            let e2 = choose|e2: int| 0 <= e2 < bv.len() && iv[y][q] == bv[e2];
            assert(ecount(iv, y, bv[e2] as int, 0, n) > 0);
        }
        assert(nnlen(s, pv.len() as int) == 0);
        assert(cmp_ok(s, iv, 0, n, l.pos@, l.cnt@, l.acc@, l.nn@, pv.len() as int));
    }
    Some(l)
}
// =========================================================================================== the block's setup

/// A two-input block ready for the fused scan: its inputs, the scanned input `x0` (its kernel and range plan), the
/// build input `y` and the direct table `p` (`p.bid[e]`: the row of `y` of entry `e`), with the step's ghost facts.
pub struct EaBlk<'a> {
    pub inputs: Vec<Input<'a>>,
    pub posmap: Vec<(usize, usize)>,
    pub x0: usize,
    pub y: usize,
    pub len0: usize,
    pub ylen: usize,
    pub kern: Arc<Kern>,
    pub plan: Arc<RPlan>,
    pub p: Arc<KDP>,
    pub pv: Ghost<Seq<Pred>>,
    pub ms: Ghost<Seq<Seq<bool>>>,
    pub kq: Ghost<JKey>,
    pub pc: Ghost<KCol>,
    pub bc: Ghost<KCol>,
    pub d: Ghost<bool>,
    pub bk: Ghost<Seq<i64>>,
}

/// The outcome of `ea_setup`: the scanned input, the build input, their lengths, the kernel, the table and the
/// step's key (probe column, build column, date flag) and translated build keys.
pub struct EaSetup {
    pub x0: usize,
    pub y: usize,
    pub len0: usize,
    pub ylen: usize,
    pub kern: Kern,
    pub p: KDP,
    pub ms: Ghost<Seq<Seq<bool>>>,
    pub kq: Ghost<JKey>,
    pub pc: Ghost<KCol>,
    pub bc: Ghost<KCol>,
    pub d: Ghost<bool>,
    pub bk: Ghost<Seq<i64>>,
}

/// The masks, the kernel of the big input, the candidates of the other one and the direct table of a two-input
/// block whose only conjunct over both inputs is one typed key equality (`None`: another shape).
fn ea_setup<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, workers: usize, dispatch: &mut Dispatch,
    Ghost(db): Ghost<Database>) -> (r: Option<EaSetup>)
    requires
        1 <= workers <= MAX_WORKERS,
        env_ok(env, db),
        subs_ok(db, env, conjs@, subs),
        env.inputs@.len() == 2,
    ensures
        r matches Some(s) ==> {
            &&& s.x0 < 2
            &&& s.y == 1 - s.x0
            &&& s.len0 as int == input_len(db, &env.inputs@[s.x0 as int])
            &&& s.ylen as int == input_len(db, &env.inputs@[s.y as int])
            &&& s.len0 < NULL_ID
            &&& s.ylen < NULL_ID
            &&& kd_link(db, env, conj_views(conjs@), s.ms@, s.x0 as int, s.y as int, s.kq@, s.pc@, s.bc@, s.d@, s.kern, s.p, s.bk@)
            &&& kern_wf(s.kern, s.len0 as nat)
            &&& !has_like(s.kern)
            &&& kdp_wf(s.p, s.len0 as int)
            &&& bid_incr(s.p.bid@)
            &&& forall|e: int| 0 <= e < s.p.bid@.len() ==> (#[trigger] s.p.bid@[e] as int) < s.ylen
        },
{
    let ghost pv = conj_views(conjs@);
    let n = env.inputs.len();
    let nc = conjs.len();
    // the inputs every conjunct reads; a conjunct reading none: another shape
    let mut masks: Vec<Vec<bool>> = Vec::with_capacity(nc);
    let mut j: usize = 0;
    while j < nc
        invariant
            env_ok(env, db),
            nc == conjs@.len(),
            n == env.inputs@.len(),
            pv == conj_views(conjs@),
            j <= nc,
            masks@.len() == j,
            forall|j2: int| 0 <= j2 < j ==> (#[trigger] masks@[j2])@.len() == n && conj_local(db, env, pv[j2], masks@[j2]@)
                && !none_set(masks@[j2]@),
        decreases nc - j,
    {
        let m = conj_mask(conjs[j], env, false, false, Ghost(db));
        if mask_empty(&m) {
            return None;
        }
        masks.push(m);
        j = j + 1;
    }
    let ghost ms = mview(masks@);
    proof {
        assert forall|j2: int| 0 <= j2 < ms.len() implies (#[trigger] ms[j2]).len() == n && conj_local(db, env, pv[j2], ms[j2])
            && !none_set(ms[j2]) by {
            assert(ms[j2] == masks@[j2]@);
        }
        assert(setup_ok(db, env, pv, ms));
    }
    // the scanned input: the bigger one, filtered by a kernel
    let l0 = input_len_exec(env, 0, Ghost(db));
    let l1 = input_len_exec(env, 1, Ghost(db));
    let (x0, y) = if l0 >= l1 { (0usize, 1usize) } else { (1usize, 0usize) };
    let len0 = if x0 == 0 { l0 } else { l1 };
    let ylen = if x0 == 0 { l1 } else { l0 };
    proof {
        lemma_input_len_bound(db, env, 0);
        lemma_input_len_bound(db, env, 1);
    }
    if len0 < crate::agent::joins::filtered_first_input::KSCAN_MIN || ylen == 0 || ylen >= KD_RANGE {
        return None;
    }
    match &env.inputs[x0] { Input::Base(_) => {}, _ => { return None; } }
    match &env.inputs[y] { Input::Base(_) => {}, _ => { return None; } }
    let kn = match crate::agent::joins::deferred_filters::lazy_filter(env, conjs, subs, &masks, x0, len0, Ghost(db), Ghost(ms)) {
        Some(k) => k,
        None => { return None; },
    };
    let fly = filter_list(env, conjs, subs, &masks, y, ylen, Ghost(db), Ghost(ms));
    let cy: Vec<u32> = if fly.len() == 0 {
        proof {
            let c = cview(Seq::<u32>::empty(), true, ylen as nat);
            assert forall|i: int| 0 <= i < c.len() implies #[trigger] c[i] as int == i by {}
            lemma_iota_cands(db, env, pv, ms, y as int, fly@, c);
        }
        materialize(Vec::new(), true, ylen)
    } else {
        match filter_kern(env, conjs, subs, &masks, y, ylen, workers, dispatch, Ghost(db), Ghost(ms)) {
            Some(c) => c,
            None => { return None; },
        }
    };
    proof {
        assert(cands_ok(db, env, pv, ms, y as int, cy@));
    }
    if cy.len() == 0 {
        return None;
    }
    // the step's key: exactly one column equality between the inputs, typed on both sides, and no residual
    let jset = unit_vec(n, x0);
    let mut jplus = copy_bools(&jset);
    jplus.set(y, true);
    proof {
        assert forall|j2: int| 0 <= j2 < masks@.len() implies (#[trigger] masks@[j2])@.len() == jset@.len() by {
            assert(ms[j2] == masks@[j2]@);
        }
    }
    let mut cks: Vec<JKey> = Vec::new();
    let mut j: usize = 0;
    while j < nc
        invariant
            n == env.inputs@.len(),
            n == 2,
            nc == conjs@.len(),
            pv == conj_views(conjs@),
            setup_ok(db, env, pv, ms),
            ms == mview(masks@),
            masks@.len() == nc,
            jset@ == unit_set(n as nat, x0 as int),
            jset@.len() == n,
            x0 < 2,
            y == 1 - x0,
            !jset@[y as int],
            jplus@ == jset@.update(y as int, true),
            forall|j2: int| 0 <= j2 < masks@.len() ==> (#[trigger] masks@[j2])@.len() == jset@.len(),
            j <= nc,
            keys_conj(env, pv, ms, jset@, y as int, cks@),
        decreases nc - j,
    {
        let e = eq_info(conjs[j], env);
        proof { assert(ms[j as int] == masks@[j as int]@); }
        if e.2 < n && e.3 < n && ((e.2 == y && jset[e.3]) || (e.3 == y && jset[e.2])) && mask_within(&masks[j], &jplus) {
            let kq = if e.2 == y { JKey { h: j, pp: e.1, bp: e.0, x: e.3 } } else { JKey { h: j, pp: e.0, bp: e.1, x: e.2 } };
            proof {
                assert(eq_ok(env, pv[j as int], e));
                assert(hash_conj(env, pv, ms, jset@, y as int, kq.h as int, kq.pp as int, kq.bp as int, kq.x as int));
            }
            let ghost ks0 = cks@;
            cks.push(kq);
            proof {
                assert forall|k: int| 0 <= k < cks@.len() implies #[trigger] hash_conj(env, pv, ms, jset@, y as int,
                    cks@[k].h as int, cks@[k].pp as int, cks@[k].bp as int, cks@[k].x as int) by {
                    if k < ks0.len() { assert(cks@[k] == ks0[k]); }
                }
            }
        }
        j = j + 1;
    }
    if cks.len() != 1 {
        return None;
    }
    let kq = cks[0];
    proof {
        assert(hash_conj(env, pv, ms, jset@, y as int, kq.h as int, kq.pp as int, kq.bp as int, kq.x as int));
        assert(kq.x == x0);
    }
    let (pc, pd) = match key_pos(env, kq.pp, Ghost(db)) {
        Some(o) => o,
        None => { return None; },
    };
    let (bc, bd) = match key_pos(env, kq.bp, Ghost(db)) {
        Some(o) => o,
        None => { return None; },
    };
    if pd != bd || !kc_compat_exec(&pc, &bc) {
        return None;
    }
    let mut tks: Vec<JKey> = Vec::new();
    tks.push(kq);
    let mut pcs: Vec<KCol> = Vec::new();
    pcs.push(pc);
    let mut bcs: Vec<KCol> = Vec::new();
    bcs.push(bc);
    let mut dts: Vec<bool> = Vec::new();
    dts.push(pd);
    let resid = resid_list(&masks, &jset, y, &tks);
    if resid.len() > 0 {
        return None;
    }
    proof {
        lemma_tpos_dict(db, env, kq.pp as int, pc, pd);
        assert(tks@ =~= seq![kq]);
        assert(pcs@ =~= seq![pc]);
        assert(bcs@ =~= seq![bc]);
        assert(dts@ =~= seq![pd]);
        assert(resid@ =~= Seq::<usize>::empty());
        assert(tkey_ok(env, tks@[0], pcs@[0], bcs@[0], dts@[0]));
        assert(tkeys_ok(env, tks@, pcs@, bcs@, dts@));
        assert(keys_conj(env, pv, ms, jset@, y as int, tks@)) by {
            assert forall|k: int| 0 <= k < tks@.len() implies #[trigger] hash_conj(env, pv, ms, jset@, y as int,
                tks@[k].h as int, tks@[k].pp as int, tks@[k].bp as int, tks@[k].x as int) by {
                assert(tks@[k] == cks@[0]);
            }
        }
        assert(cstep_ok(db, env, pv, ms, jset@, y as int, tks@, pcs@, bcs@, dts@));
        assert(kcol_len(pc) == len0);
    }
    let m = cy.len();
    let bmask = mask_for(m);
    let (bkeys, _bk) = crate::agent::joins::parallel_build_keys::cip_keys(env, Ghost(db), Ghost(pv), Ghost(ms), Ghost(jset@), y, &cy, &tks, &pcs, &bcs,
        Ghost(dts@), bmask, workers, dispatch);
    let rmax: usize = if len0 < KD_RANGE { len0 } else { KD_RANGE };
    if bkeys.len() != 1 {
        return None;
    }
    let (bmin, slot) = match kd_table(&pc, &bkeys[0], rmax) {
        Some(t) => t,
        None => { return None; },
    };
    let ghost bkg = bkeys@[0]@;
    let p = KDP { pc, bmin, slot, bid: cy };
    let ghost pg = p;
    proof {
        assert forall|e: int| 0 <= e < bkg.len() implies bkey_rel(pc, pd, kc_val(bc, pd, kcol_at(bc, pg.bid@[e] as int)),
            #[trigger] bkg[e]) by {
            assert(bkey_rel(pcs@[0], dts@[0], kc_val(bcs@[0], dts@[0], kcol_at(bcs@[0], cy@[e] as int)), bkeys@[0]@[e]));
        }
        assert(kd_link(db, env, pv, ms, x0 as int, y as int, kq, pc, bc, pd, kn, pg, bkg));
        assert(kdp_wf(pg, len0 as int));
        assert(bid_incr(pg.bid@)) by {
            assert forall|e1: int, e2: int| 0 <= e1 < e2 < pg.bid@.len() implies #[trigger] pg.bid@[e1] < #[trigger] pg.bid@[e2] by {}
        }
        assert forall|e: int| 0 <= e < pg.bid@.len() implies (#[trigger] pg.bid@[e] as int) < ylen by {
            assert(cand_ok(db, env, pv, ms, y as int, pg.bid@[e]));
            lemma_cand_lt(db, env, pv, ms, y as int, pg.bid@[e]);
        }
    }
    Some(EaSetup { x0, y, len0, ylen, kern: kn, p, ms: Ghost(ms), kq: Ghost(kq), pc: Ghost(pc), bc: Ghost(bc), d: Ghost(pd),
        bk: Ghost(bkg) })
}

/// The two-input block of the JOIN tree `gin` with its fused step's direct table (`None`: another shape).
pub fn ea_block<'a>(fuel: u64, gin: &'a EQuery, keys: &Vec<EExpr>, ctx: &Vec<SVal<'a>>, tabs: &Tables, workers: usize,
    dispatch: &mut Dispatch, Ghost(db): Ghost<Database>) -> (r: Option<EaBlk<'a>>)
    requires
        1 <= workers <= MAX_WORKERS,
        tables_ok(tabs, db),
        svals_ok(ctx@),
    ensures
        r matches Some(eb) ==> ea_wf(db, &Env { ctx, tabs, inputs: &eb.inputs, posmap: &eb.posmap }, &eb)
            && ea_query(db, &Env { ctx, tabs, inputs: &eb.inputs, posmap: &eb.posmap }, &eb, view_query(*gin)),
    decreases fuel, 0nat,
{
    if fuel < 2 {
        return None;
    }
    match gin {
        EQuery::Filter { .. } => {},
        _ => { return None; },
    }
    let mut leaves: Vec<&'a EQuery> = Vec::new();
    let mut conjs: Vec<&'a EPred> = Vec::new();
    crate::agent::joins::join_tree_flattening::fl_collect(gin, &mut leaves, &mut conjs);
    let ghost vq = view_query(*gin);
    let ghost tree = fl_tree(vq);
    let ghost cv = svals_view(ctx@);
    proof {
        assert(qviews(Seq::<&'a EQuery>::empty()) =~= Seq::<Query>::empty());
        assert(conj_views(Seq::<&'a EPred>::empty()) =~= Seq::<Pred>::empty());
        assert(qviews(leaves@) =~= prod_leaves(tree));
        assert(conj_views(conjs@) =~= fl_conjs(vq));
    }
    if leaves.len() != 2 || conjs.len() == 0 {
        return None;
    }
    let inputs = eval_leaves(fuel - 1, &leaves, ctx, tabs, workers, dispatch, Ghost(db))?;
    if inputs.len() != 2 {
        return None;
    }
    let ghost lv = qviews(leaves@);
    let mut k: usize = 0;
    while k < 2
        invariant
            tables_ok(tabs, db),
            inputs_wf(db, inputs@),
            inputs@.len() == 2,
            k <= 2,
            forall|j: int| 0 <= j < k ==> input_len(db, #[trigger] &inputs@[j]) >= 1,
        decreases 2 - k,
    {
        proof { assert(input_wf(db, &inputs@[k as int])); }
        if in_len(&inputs[k], tabs, Ghost(db)) == 0 {
            return None;
        }
        k = k + 1;
    }
    proof {
        assert forall|j: int| 0 <= j < 0 + lv.len() && j < inputs@.len() implies
            input_width(#[trigger] &inputs@[j]) == query_arity(db.schema, lv[j - 0]) by {}
    }
    match crate::agent::joins::join_tree_flattening::fl_check(gin, ctx.len(), &inputs, tabs, Ghost(db)) {
        Some(_) => {},
        None => { return None; },
    }
    let posmap = make_posmap(&inputs, tabs, Ghost(db));
    // every GROUP BY key a column of the smaller input (the build side)
    let ys: usize = if in_len(&inputs[0], tabs, Ghost(db)) >= in_len(&inputs[1], tabs, Ghost(db)) { 1 } else { 0 };
    let cl = ctx.len();
    let mut q: usize = 0;
    while q < keys.len()
        decreases keys.len() - q,
    {
        match &keys[q] {
            EExpr::Col(i) => {
                if *i < cl || *i - cl >= posmap.len() || posmap[*i - cl].0 != ys {
                    return None;
                }
            },
            _ => { return None; },
        }
        q = q + 1;
    }
    let env = Env { ctx, tabs, inputs: &inputs, posmap: &posmap };
    let sres = {
        proof {
            assert forall|k2: int| 0 <= k2 < leaves@.len() implies
                leaf_ok(db, svals_view(env.ctx@), view_query(*leaves@[k2]), #[trigger] &env.inputs@[k2]) by {
                assert(lv[k2] == view_query(*leaves@[k2]));
            }
        }
        let cls = crate::agent::planning::conjunct_totality::env_classes(&env, Ghost(db))?;
        let subs = crate::agent::subqueries::subquery_plans::plan_subs_l(fuel - 1, &env, workers, dispatch, &conjs, &cls, &leaves, Ghost(db));
        let mut j: usize = 0;
        while j < subs.entries.len()
            decreases subs.entries.len() - j,
        {
            match &subs.entries[j] {
                crate::agent::planning::subquery_conjunct_plans::SubEntry::Plain => {},
                _ => { return None; },
            }
            j = j + 1;
        }
        if !crate::agent::planning::conjunct_totality::check_total(&env, &conjs, &subs, &cls, Ghost(db)) {
            return None;
        }
        ea_setup(&env, &conjs, &subs, workers, dispatch, Ghost(db))?
    };
    proof {
        assert(conjs_total(db, &env, conj_views(conjs@)));
        assert forall|k2: int| 0 <= k2 < env.inputs@.len() implies
            leaf_ok(db, svals_view(env.ctx@), #[trigger] prod_leaves(tree)[k2], &env.inputs@[k2]) by {
            assert(lv[k2] == prod_leaves(tree)[k2]);
        }
        assert(spine_inputs(db, cv, prod_leaves(tree), inputs@));
    }
    let EaSetup { x0, y, len0, ylen, kern, p, ms, kq, pc, bc, d, bk } = sres;
    let plan = range_plan(&kern, Ghost(len0 as nat));
    let eb = EaBlk { inputs, posmap, x0, y, len0, ylen, kern: Arc::new(kern), plan: Arc::new(plan), p: Arc::new(p),
        pv: Ghost(conj_views(conjs@)), ms, kq, pc, bc, d, bk };
    proof {
        let env2 = Env { ctx, tabs, inputs: &eb.inputs, posmap: &eb.posmap };
        assert(ea_wf(db, &env2, &eb));
        assert(ea_query(db, &env2, &eb, vq));
    }
    Some(eb)
}
// =========================================================================================== the groupings

/// The shape of GROUP BY `keys` / `aggs` over the block: one row-id digit of `y` (`None`: a key not of `y`, or an
/// aggregate the shape does not take).
pub fn ea_shape<'a, 'b>(env: &Env<'a, 'b>, eb: &EaBlk<'a>, keys: &Vec<EExpr>, aggs: &'a Vec<EAgg>, workers: usize,
    dispatch: &mut Dispatch, Ghost(db): Ghost<Database>) -> (r: Option<(Arc<Shape>, Vec<KSrc>)>)
    requires
        1 <= workers <= MAX_WORKERS,
        env_ok(env, db),
    ensures
        r matches Some((sh, ksrc)) ==> rid_shape(*sh, eb.y as int, eb.ylen as int)
            && binds2(db, env, *sh, ksrc@, view_exprs(keys@), view_aggs(aggs@)),
{
    let nin = env.inputs.len();
    let mut l0: Vec<Vec<u32>> = Vec::new();
    let mut hasnull: Vec<bool> = Vec::new();
    let mut k: usize = 0;
    while k < nin
        invariant k <= nin, l0@.len() == k, hasnull@.len() == k, forall|k2: int| 0 <= k2 < k ==> (#[trigger] l0@[k2])@.len() == 0,
        decreases nin - k,
    {
        l0.push(Vec::new());
        hasnull.push(false);
        k = k + 1;
    }
    let proxy = RowSet { n: 0, ids: l0 };
    let par = Par { workers, shared: None, all: true };
    proof {
        assert(rowset_wf(db, env.inputs@, &proxy));
    }
    let (shp, _kouts, ksrc, _ident) = compile_shape2(env, &proxy.ids, 0, Ghost(proxy), keys, aggs, &hasnull, &par, false, true,
        dispatch, Ghost(db))?;
    if shp.keys.len() != 1 || shp.knul[0] || shp.vc || shp.nulls || shp.radix[0] < eb.ylen {
        return None;
    }
    match shp.keys[0] {
        KeyCol::Rid { k, len } => { if k != eb.y || len < eb.ylen { return None; } },
        _ => { return None; },
    }
    Some((Arc::new(shp), ksrc))
}

/// The GROUP BY's rows from the block's merged cells (the shape's arguments in cells `off ..` of each row).
#[verifier::spinoff_prover]
pub fn ea_finish<'a, 'b>(env: &Env<'a, 'b>, eb: &EaBlk<'a>, keys: &Vec<EExpr>, aggs: &'a Vec<EAgg>, sh: &Shape, ksrc: &Vec<KSrc>,
    cel: &Vec<i128>, w: usize, off: usize, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>,
    Ghost(input): Ghost<Query>, Ghost(exs): Ghost<Seq<NExpr>>, Ghost(ops): Ghost<Seq<u8>>) -> (r: Option<MRel<'a>>)
    requires
        1 <= workers <= MAX_WORKERS,
        env_ok(env, db),
        env.inputs@ == eb.inputs@,
        eb.y < 2,
        ea_list_ok(db, env.inputs@, eb),
        bag_ok(db, svals_view(env.ctx@), input, crate::agent::aggregation::eager_aggregation_correctness::lrows(db, env.inputs@, ea_iv(eb), ea_n(eb))),
        rid_shape(*sh, eb.y as int, eb.ylen as int),
        binds2(db, env, *sh, ksrc@, view_exprs(keys@), view_aggs(aggs@)),
        w == 1 + exs.len(),
        1 <= off,
        off + sh.na <= w,
        forall|j: int| 0 <= j < sh.na ==> #[trigger] exs[off - 1 + j] == sh.exprs@[j] && ops[off - 1 + j] == sh.ops@[j],
        cel@.len() == eb.p.bid@.len() * w,
        eb.p.bid@.len() * w < 0x1_0000_0000,
        cells_ea(cel@, ea_iv(eb), eb.y as int, exs, ops, w as int, eb.p.bid@, 0, ea_n(eb)),
        args_ok(ea_iv(eb), exs, 0, ea_n(eb)),
        bid_incr(eb.p.bid@),
        forall|e: int| 0 <= e < eb.p.bid@.len() ==> (#[trigger] eb.p.bid@[e] as int) < eb.ylen,
    ensures
        r matches Some(m) ==> mrel_wf(&m) && m.width == keys@.len() + aggs@.len()
            && bag_ok(db, svals_view(env.ctx@), Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@), input: Box::new(input) }, mrel_rows(&m)),
{
    let ghost iv = ea_iv(eb);
    let ghost n = ea_n(eb);
    proof {
        assert(iv.len() == 2);
    }
    let l = ea_list(cel, w, off, sh, &eb.p.bid, Ghost(iv), Ghost(eb.y as int), Ghost(eb.ylen as int), Ghost(n), Ghost(exs), Ghost(ops))?;
    crate::agent::aggregation::eager_aggregation_correctness::merged_out_l(env, Ghost(iv), Ghost(n), keys, aggs, sh, ksrc, l, workers, dispatch, Ghost(db), Ghost(input))
}

pub proof fn lemma_ea_rows<'a, 'b>(db: Database, env: &Env<'a, 'b>, eb: &EaBlk<'a>, gq: Query)
    requires ea_wf(db, env, eb), ea_query(db, env, eb, gq),
    ensures
        bag_ok(db, svals_view(env.ctx@), gq, crate::agent::aggregation::eager_aggregation_correctness::lrows(db, env.inputs@, ea_iv(eb), ea_n(eb))),
        ea_list_ok(db, env.inputs@, eb),
{
    lemma_ea_exact(db, env, eb);
    let t = crate::agent::aggregation::eager_aggregation_correctness::ltups(ea_iv(eb), ea_n(eb));
    crate::agent::aggregation::eager_aggregation_correctness::lemma_flat_bag_l(db, env, gq, t);
    crate::agent::aggregation::eager_aggregation_correctness::lemma_ltups_rows(db, env.inputs@, ea_iv(eb), ea_n(eb));
}

/// GROUP BY `keys` / `aggs` over the block, eagerly aggregated (`None`: keys not all of `y`, or a step that fails).
pub fn ea_group<'a, 'b>(env: &Env<'a, 'b>, eb: &EaBlk<'a>, keys: &Vec<EExpr>, aggs: &'a Vec<EAgg>, workers: usize,
    dispatch: &mut Dispatch, Ghost(db): Ghost<Database>, Ghost(input): Ghost<Query>) -> (r: Option<MRel<'a>>)
    requires
        1 <= workers <= MAX_WORKERS,
        ea_wf(db, env, eb),
        ea_query(db, env, eb, input),
    ensures
        r matches Some(m) ==> mrel_wf(&m) && m.width == keys@.len() + aggs@.len()
            && bag_ok(db, svals_view(env.ctx@), Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@), input: Box::new(input) }, mrel_rows(&m)),
{
    proof { lemma_ea_rows(db, env, eb, input); }
    let (sha, ksrc) = ea_shape(env, eb, keys, aggs, workers, dispatch, Ghost(db))?;
    let (cel, w) = ea_cells(env, eb, &sha, &sha, false, workers, dispatch, Ghost(db))?;
    proof {
        lemma_exs_wf(sv(&sha), sv(&sha), false);
        let exs = ea_exs(sv(&sha), sv(&sha), false);
        assert forall|j: int| 0 <= j < sha.na implies #[trigger] exs[1 - 1 + j] == sha.exprs@[j]
            && ea_ops(*sha, *sha, false)[1 - 1 + j] == sha.ops@[j] by {}
    }
    ea_finish(env, eb, keys, aggs, &*sha, &ksrc, &cel, w, 1, workers, dispatch, Ghost(db), Ghost(input),
        Ghost(ea_exs(sv(&sha), sv(&sha), false)), Ghost(ea_ops(sv(&sha), sv(&sha), false)))
}

} // verus!
