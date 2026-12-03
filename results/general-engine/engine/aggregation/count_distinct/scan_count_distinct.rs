//! `COUNT(DISTINCT e)` in the fused single-table scan (`fused_scan_aggregation`): `GROUP BY keys` with one `COUNT(DISTINCT e)`
//! beside plain aggregates over a base table with an optional WHERE, without a tuple list. The keys and `e` are
//! dictionary (or few-valued CASE) keys whose code ranges are known without a pass (`count_distinct_with_aggregates::dict_bounds`).
//!
//! Two parallel passes over the table's rows, each task over a contiguous row range selecting its rows block by
//! block (`block_selection::select`): `fused_scan_aggregation::run_scan` accumulates the plain aggregates (the distinct slot a COUNT(*)
//! placeholder, as `count_distinct_with_aggregates`), and `run_cbits` sets, per task, bit `g * xr + x` of a task bitmap for every selected
//! row (group `g`, distinct offset `x`, as `count_distinct_bitmaps`). The calling thread ORs the bitmaps in row order and counts
//! each group's set bits.
//!
//! Meaning: `hitl(c, s, y)` (bit `y` is the bit of some row of the row list `s`), `lbits` (a bitmap of `s`), adjacent
//! row lists merge (`lemma_hitl_cat`); a group's set bits stand for its value set `lvset` (`lemma_bset_lvset`), whose
//! size is SQLSpec's `COUNT(DISTINCT e)` over the group's members (`lemma_cd_value_l`, as `count_distinct_with_aggregates::lemma_cd_value`
//! over the selection's one-row tuples `rt(x)`).
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::spec::relation::*;
use crate::spec::equality::*;
use crate::spec::int::*;
use crate::exec::ast::*;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::work::filled;
use crate::agent::values::sql_values::*;
use crate::agent::storage_access::base_tables::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::expressions::compiled_expressions::{VLeaf, leaves_ok, acompiled, env_dom, env_rowf, env_leaves};
use crate::agent::filters::scan_kernels::{Kern, RPlan, rng};
use crate::agent::filters::block_selection::{
    sel_wf, fsel_rows, lemma_fsel_empty, select, lemma_fsel_split, sel_plan, lemma_fsel_props, fpass
};
use crate::agent::expressions::block_evaluation::{
    BW, padded, bk_eval, kslots, bt, kspan, kf_span
};
use crate::agent::aggregation::dense::computed_key_group_by::{
    gidx, kf_tag, lemma_kf_rng, lemma_kf_tag, blk_plan, blk_good, good, GPlan, plan_wf, kcompiled, agg_op, agg_expr,
    compile_key, kfs_clone, kf_clone, make_radices, radseq, build_plan, krow, group_keys, kf_eval, kf_value, keys_good,
    lemma_key_match, aval, arow, fin_value, lemma_digs_ok, compile_keys
};
use crate::agent::aggregation::count_distinct::count_distinct_by_sorting::{
    CPlan, cplan_wf, xof, cgood, dval, xdec, xrng, kf_nnx, lemma_xdec_inj, lemma_kf_dec_nonnull, lemma_dvals_len,
    vals_set, XMAX, kx_nn_exec
};
use crate::agent::aggregation::count_distinct::count_distinct_bitmaps::{tbit, nbits, bset, lemma_bset_finite, lemma_bset_wit, lemma_bset_has, lemma_tbit_dec,
    lemma_tbit_range, BMAX_BITS, set_bit};
use crate::agent::aggregation::count_distinct::count_distinct_with_aggregates::{mbinds, mrow, lemma_mrow_sem, lemma_gidx_same, distinct_slot, compile_mixed, dict_bounds};
use crate::agent::aggregation::scan::fused_scan_aggregation::{
    hing, hgood, hcnt, hsum, hmsc, hacc_ok, run_scan, lemma_hcell_prefix, lemma_hcnt_bound, lemma_hcnt_pos, in_shape
};
use crate::agent::aggregation::scan::min_max_accumulators::xplan_ok;
use crate::agent::aggregation::general_group_by::{
    vals_tagged, rows_tagged, keys_of, gargs_of, lemma_members_step, lemma_column_push, lemma_dvals_count,
    lemma_tagged_exact, lemma_grid
};
use crate::engine_link::order_free::*;
use crate::bridge::collect::lemma_collect_all;
use crate::exec::relational::domain::agg_value_results;
use crate::agent::aggregation::dense::dense_group_by::{lemma_group_link, cix};
use crate::agent::support::chunk_bounds::{chunk_lo, lemma_chunk};
use crate::agent::support::bit_words::{bit, lemma_bit_zero};
use crate::agent::support::checked_arithmetic::sub_ck;
use crate::agent::relations::tuple_lists::{rt, ids_tuple, ids_len_ok};
use crate::agent::values::sql_values::has_tag;
use crate::agent::expressions::key_expressions::{KFn, kf_int, kf_wf};
use crate::agent::filters::single_table_filter::{
    one_env, trows, lemma_one_row, where_kernel, lemma_input_ok, FCHUNK
};
use crate::agent::expressions::bounded_block_evaluation::MAX_SPAN;

verus! {

// =========================================================================================== bitmaps of row lists

pub open spec fn hitl(c: CPlan, s: Seq<u32>, y: int) -> bool
    decreases s.len(),
{
    if s.len() == 0 { false } else { hitl(c, s.drop_last(), y) || tbit(c, rt(s.last())) == y }
}

pub proof fn lemma_hitl_push(c: CPlan, s: Seq<u32>, x: u32, y: int)
    ensures hitl(c, s.push(x), y) == (hitl(c, s, y) || tbit(c, rt(x)) == y),
{
    assert(s.push(x).drop_last() =~= s);
    assert(s.push(x).last() == x);
}

pub proof fn lemma_hitl_has(c: CPlan, s: Seq<u32>, q: int)
    requires 0 <= q < s.len(),
    ensures hitl(c, s, tbit(c, rt(s[q]))),
    decreases s.len(),
{
    if q < s.len() - 1 {
        assert(s.drop_last()[q] == s[q]);
        lemma_hitl_has(c, s.drop_last(), q);
    }
}

pub proof fn lemma_hitl_wit(c: CPlan, s: Seq<u32>, y: int)
    requires hitl(c, s, y),
    ensures exists|q: int| 0 <= q < s.len() && tbit(c, rt(#[trigger] s[q])) == y,
    decreases s.len(),
{
    if s.len() > 0 {
        if hitl(c, s.drop_last(), y) {
            lemma_hitl_wit(c, s.drop_last(), y);
            let q = choose|q: int| 0 <= q < s.drop_last().len() && tbit(c, rt(#[trigger] s.drop_last()[q])) == y;
            assert(s[q] == s.drop_last()[q]);
        } else {
            assert(tbit(c, rt(s[s.len() - 1])) == y);
        }
    }
}

pub proof fn lemma_hitl_cat(c: CPlan, a: Seq<u32>, b: Seq<u32>, y: int)
    ensures hitl(c, a + b, y) == (hitl(c, a, y) || hitl(c, b, y)),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        lemma_hitl_cat(c, a, b.drop_last(), y);
    }
}

pub open spec fn lgood(c: CPlan, s: Seq<u32>) -> bool {
    forall|q: int| 0 <= q < s.len() ==> #[trigger] cgood(c, rt(s[q]))
}

pub open spec fn lbits(c: CPlan, s: Seq<u32>, bm: Seq<u64>) -> bool {
    &&& bm.len() == nbits(c) / 64 + 1
    &&& forall|y: int| 0 <= y < nbits(c) ==> #[trigger] bit(bm, y) == hitl(c, s, y)
}

pub open spec fn lvset(c: CPlan, s: Seq<u32>, g: int) -> Set<Val>
    decreases s.len(),
{
    if s.len() == 0 {
        Set::empty()
    } else {
        let r = lvset(c, s.drop_last(), g);
        if gidx(c.p, rt(s.last())) == g { r.insert(dval(c, rt(s.last()))) } else { r }
    }
}

pub proof fn lemma_lvset_wit(c: CPlan, s: Seq<u32>, g: int, v: Val)
    requires lvset(c, s, g).contains(v),
    ensures exists|q: int| 0 <= q < s.len() && gidx(c.p, rt(#[trigger] s[q])) == g && dval(c, rt(s[q])) == v,
    decreases s.len(),
{
    if s.len() > 0 {
        let x = s.last();
        if gidx(c.p, rt(x)) == g && dval(c, rt(x)) == v {
            assert(s[s.len() - 1] == x);
        } else {
            assert(lvset(c, s.drop_last(), g).contains(v));
            lemma_lvset_wit(c, s.drop_last(), g, v);
            let q = choose|q: int| 0 <= q < s.drop_last().len() && gidx(c.p, rt(#[trigger] s.drop_last()[q])) == g
                && dval(c, rt(s.drop_last()[q])) == v;
            assert(s[q] == s.drop_last()[q]);
        }
    }
}

pub proof fn lemma_lvset_has(c: CPlan, s: Seq<u32>, g: int, q: int)
    requires 0 <= q < s.len(), gidx(c.p, rt(s[q])) == g,
    ensures lvset(c, s, g).contains(dval(c, rt(s[q]))),
    decreases s.len(),
{
    if q < s.len() - 1 {
        assert(s.drop_last()[q] == s[q]);
        lemma_lvset_has(c, s.drop_last(), g, q);
    } else {
        assert(s.last() == s[q]);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_bset_lvset(c: CPlan, s: Seq<u32>, bm: Seq<u64>, g: int)
    requires
        cplan_wf(c),
        0 <= g < c.p.space,
        lbits(c, s, bm),
        lgood(c, s),
    ensures
        bset(c, bm, g, c.xr as int) == lvset(c, s, g),
{
    let xr = c.xr as int;
    assert forall|v: Val| #[trigger] bset(c, bm, g, xr).contains(v) implies lvset(c, s, g).contains(v) by {
        lemma_bset_wit(c, bm, g, xr, v);
        let x = choose|x: int| 0 <= x < xr && bit(bm, g * (c.xr as int) + x) && #[trigger] xdec(c, x) == v;
        let y = g * xr + x;
        assert(0 <= y < (c.p.space as int) * xr) by (nonlinear_arith) requires 0 <= g < c.p.space, 0 <= x < xr, y == g * xr + x;
        assert(nbits(c) == (c.p.space as int) * xr);
        assert(hitl(c, s, y));
        lemma_hitl_wit(c, s, y);
        let q = choose|q: int| 0 <= q < s.len() && tbit(c, rt(#[trigger] s[q])) == y;
        let t = rt(s[q]);
        assert(cgood(c, t));
        lemma_tbit_dec(c, t, g, x);
        assert(dval(c, t) == xdec(c, x));
        lemma_lvset_has(c, s, g, q);
    }
    assert forall|v: Val| #[trigger] lvset(c, s, g).contains(v) implies bset(c, bm, g, xr).contains(v) by {
        lemma_lvset_wit(c, s, g, v);
        let q = choose|q: int| 0 <= q < s.len() && gidx(c.p, rt(#[trigger] s[q])) == g && dval(c, rt(s[q])) == v;
        let t = rt(s[q]);
        assert(cgood(c, t));
        lemma_tbit_range(c, t);
        lemma_hitl_has(c, s, q);
        let x = xof(c, t);
        assert(dval(c, t) == xdec(c, x));
        assert(bit(bm, g * (c.xr as int) + x));
        lemma_bset_has(c, bm, g, xr, x);
    }
    assert(bset(c, bm, g, xr) =~= lvset(c, s, g));
}

#[verifier::spinoff_prover]
pub proof fn lemma_members_lvset_j(c: CPlan, l: Seq<u32>, ks: Seq<Row>, gargs: Seq<Row>, kr: Row, g: int, j: int, q: int)
    requires
        cplan_wf(c),
        0 <= q <= ks.len(),
        ks.len() == gargs.len(),
        ks.len() == l.len(),
        forall|r: int| 0 <= r < ks.len() ==> #[trigger] row_not_distinct(ks[r], kr) == (gidx(c.p, rt(l[r])) == g),
        forall|r: int| 0 <= r < ks.len() ==> (#[trigger] gargs[r])[j] == dval(c, rt(l[r])),
        lgood(c, l),
    ensures
        vals_set(column(group_members(ks.take(q), gargs.take(q), kr), j)) == lvset(c, l.take(q), g),
        vals_tagged(column(group_members(ks.take(q), gargs.take(q), kr), j), kf_tag(c.kx)),
        forall|i: int| 0 <= i < column(group_members(ks.take(q), gargs.take(q), kr), j).len() ==>
            !(#[trigger] column(group_members(ks.take(q), gargs.take(q), kr), j)[i] is Null),
    decreases q,
{
    let col = column(group_members(ks.take(q), gargs.take(q), kr), j);
    if q == 0 {
        assert(ks.take(0) =~= Seq::<Row>::empty());
        assert(col =~= Seq::<Val>::empty());
        assert(l.take(0) =~= Seq::<u32>::empty());
    } else {
        lemma_members_lvset_j(c, l, ks, gargs, kr, g, j, q - 1);
        lemma_members_step(ks, gargs, q - 1, kr);
        let m0 = group_members(ks.take(q - 1), gargs.take(q - 1), kr);
        let c0 = column(m0, j);
        let t = rt(l[q - 1]);
        let v = dval(c, t);
        assert(l.take(q).drop_last() =~= l.take(q - 1));
        assert(l.take(q).last() == l[q - 1]);
        assert(cgood(c, t));
        lemma_kf_rng(c.kx, t);
        lemma_kf_tag(c.kx, kf_int(c.kx, t)->Some_0);
        assert(kf_nnx(c.kx, kf_int(c.kx, t)->Some_0));
        lemma_kf_dec_nonnull(c.kx, kf_int(c.kx, t)->Some_0);
        if row_not_distinct(ks[q - 1], kr) {
            lemma_column_push(m0, gargs[q - 1], j);
            assert(col =~= c0.push(v)) by {
                assert(gargs[q - 1][j] == v);
            }
            assert(c0.push(v).drop_last() =~= c0);
            assert(vals_set(col) == vals_set(c0).insert(v));
            assert forall|i: int| 0 <= i < col.len() implies has_tag(#[trigger] col[i], kf_tag(c.kx)) && !(col[i] is Null) by {
                if i < c0.len() { assert(col[i] == c0[i]); }
            }
        } else {
            assert(col =~= c0);
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_cd_value_l(cp: CPlan, l: Seq<u32>, ks: Seq<Row>, gargs: Seq<Row>, kr: Row, g: int, ex: Expr, a: Agg,
    j: int, d: i64)
    requires
        cplan_wf(cp),
        ks.len() == l.len(),
        gargs.len() == l.len(),
        a == Agg::DistinctAgg(Box::new(Agg::Count(ex))),
        forall|r: int| 0 <= r < l.len() ==> #[trigger] row_not_distinct(ks[r], kr) == (gidx(cp.p, rt(l[r])) == g),
        forall|r: int| 0 <= r < l.len() ==> (#[trigger] gargs[r])[j] == dval(cp, rt(l[r])),
        lgood(cp, l),
        d as int == lvset(cp, l, g).len(),
        d >= 0,
    ensures
        agg_value(a, column(group_members(ks, gargs, kr), j)) == Ok::<Val, SqlError>(Val::Int(d as int)),
        agg_order_free(a, column(group_members(ks, gargs, kr), j)),
{
    let n = l.len() as int;
    let m = group_members(ks, gargs, kr);
    assert(ks.take(n) =~= ks);
    assert(gargs.take(n) =~= gargs);
    assert(l.take(n) =~= l);
    lemma_members_lvset_j(cp, l, ks, gargs, kr, g, j, n);
    let col = column(m, j);
    lemma_dvals_len(col, kf_tag(cp.kx));
    lemma_dvals_count(col);
    assert(agg_value(a, col) == agg_value(Agg::Count(ex), distinct_vals(col)));
    assert(int_in_range(IntKind::Int8, d as int));
    assert(agg_value(a, col) == Ok::<Val, SqlError>(Val::Int(d as int)));
    lemma_tagged_exact(col, kf_tag(cp.kx));
    reveal_with_fuel(agg_order_free, 2);
    assert(agg_order_free(Agg::Count(ex), col));
}

// =========================================================================================== merging and counting

proof fn lemma_lbits_zero(c: CPlan, bm: Seq<u64>)
    requires bm.len() == nbits(c) / 64 + 1, forall|w: int| 0 <= w < bm.len() ==> #[trigger] bm[w] == 0,
    ensures lbits(c, Seq::<u32>::empty(), bm),
{
    assert forall|y: int| 0 <= y < nbits(c) implies #[trigger] bit(bm, y) == hitl(c, Seq::<u32>::empty(), y) by {
        vstd::arithmetic::div_mod::lemma_div_is_ordered(y, nbits(c), 64);
        vstd::arithmetic::div_mod::lemma_mod_pos_bound(y, 64);
        lemma_bit_zero((y % 64) as u64);
    }
}

fn zero_bits(c: &CPlan, nw: usize) -> (bm: Vec<u64>)
    requires nw as int == nbits(*c) / 64 + 1,
    ensures lbits(*c, Seq::<u32>::empty(), bm@),
{
    // at least `FRESH_BYTES`: glibc maps it afresh (zero pages, no memset on the calling thread)
    let full = if nw < crate::agent::support::zeroed_buffers::FRESH_BYTES / 8 { crate::agent::support::zeroed_buffers::FRESH_BYTES / 8 } else { nw };
    let mut bm: Vec<u64> = vec![0u64; full];
    proof {
        assert forall|w: int| 0 <= w < bm@.len() implies #[trigger] bm@[w] == 0 by {
            assert(vstd::pervasive::cloned::<u64>(0u64, bm@[w]));
        }
    }
    bm.truncate(nw);
    proof {
        lemma_lbits_zero(*c, bm@);
    }
    bm
}

fn merge_l(c: &CPlan, acc: &mut Vec<u64>, o: &Vec<u64>, Ghost(a): Ghost<Seq<u32>>, Ghost(b): Ghost<Seq<u32>>)
    requires lbits(*c, a, old(acc)@), lbits(*c, b, o@),
    ensures lbits(*c, a + b, final(acc)@),
    no_unwind
{
    let nw = acc.len();
    let ghost a0 = acc@;
    let mut w: usize = 0;
    while w < nw
        invariant
            nw == a0.len(),
            acc@.len() == nw,
            o@.len() == nw,
            w <= nw,
            forall|w2: int| 0 <= w2 < w ==> #[trigger] acc@[w2] == a0[w2] | o@[w2],
            forall|w2: int| w <= w2 < nw ==> #[trigger] acc@[w2] == a0[w2],
        decreases nw - w,
    {
        let x = acc[w] | o[w];
        acc[w] = x;
        w = w + 1;
    }
    proof {
        assert forall|y: int| 0 <= y < nbits(*c) implies #[trigger] bit(acc@, y) == hitl(*c, a + b, y) by {
            vstd::arithmetic::div_mod::lemma_div_is_ordered(y, nbits(*c), 64);
            vstd::arithmetic::div_mod::lemma_mod_pos_bound(y, 64);
            let wy = y / 64;
            let j = (y % 64) as u64;
            let (p, q) = (a0[wy], o@[wy]);
            assert(acc@[wy] == p | q);
            assert((((p | q) >> j) & 1u64 == 1u64) == (((p >> j) & 1u64 == 1u64) || ((q >> j) & 1u64 == 1u64))) by (bit_vector)
                requires j < 64;
            assert(bit(a0, y) == hitl(*c, a, y));
            assert(bit(o@, y) == hitl(*c, b, y));
            lemma_hitl_cat(*c, a, b, y);
        }
    }
}

#[verifier::spinoff_prover]
fn count_l(c: &CPlan, acc: &Vec<u64>, cnt: &Vec<i64>, Ghost(s): Ghost<Seq<u32>>) -> (dcs: Vec<i64>)
    requires
        cplan_wf(*c),
        nbits(*c) <= BMAX_BITS,
        lbits(*c, s, acc@),
        lgood(*c, s),
        cnt@.len() == c.p.space,
    ensures
        dcs@.len() == c.p.space,
        forall|g: int| 0 <= g < c.p.space && #[trigger] cnt@[g] > 0 ==> dcs@[g] as int == lvset(*c, s, g).len() && dcs@[g] >= 0,
{
    let space = c.p.space;
    let xr = c.xr;
    let mut dcs: Vec<i64> = Vec::with_capacity(space);
    let mut g: usize = 0;
    while g < space
        invariant
            cplan_wf(*c),
            nbits(*c) <= BMAX_BITS,
            space == c.p.space,
            xr == c.xr,
            lbits(*c, s, acc@),
            lgood(*c, s),
            g <= space,
            dcs@.len() == g,
            cnt@.len() == space,
            forall|g2: int| 0 <= g2 < g && #[trigger] cnt@[g2] > 0 ==> dcs@[g2] as int == lvset(*c, s, g2).len() && dcs@[g2] >= 0,
        decreases space - g,
    {
        if cnt[g] <= 0 {
            dcs.push(0);
            g = g + 1;
            continue;
        }
        proof {
            assert(g * xr + xr <= nbits(*c)) by (nonlinear_arith) requires g < space, space == c.p.space, xr == c.xr, nbits(*c) == c.p.space * c.xr;
        }
        let base = g * xr;
        let mut d: i64 = 0;
        let mut x: usize = 0;
        proof {
            lemma_bset_finite(*c, acc@, g as int, 0);
        }
        while x < xr
            invariant
                cplan_wf(*c),
                nbits(*c) <= BMAX_BITS,
                xr == c.xr,
                g < space,
                space == c.p.space,
                base == g * xr,
                base + xr <= nbits(*c),
                lbits(*c, s, acc@),
                lgood(*c, s),
                x <= xr,
                0 <= d <= x,
                bset(*c, acc@, g as int, x as int).finite(),
                d as int == bset(*c, acc@, g as int, x as int).len(),
            decreases xr - x,
        {
            let y = base + x;
            proof {
                vstd::arithmetic::div_mod::lemma_div_is_ordered(y as int, nbits(*c), 64);
            }
            let wd = acc[y / 64];
            let ghost s0 = bset(*c, acc@, g as int, x as int);
            if (wd >> ((y % 64) as u64)) & 1u64 == 1u64 {
                proof {
                    assert(bit(acc@, y as int));
                    assert(bset(*c, acc@, g as int, x + 1) == s0.insert(xdec(*c, x as int)));
                    // the offset's value is new: a set offset below with that value would be this offset
                    if s0.contains(xdec(*c, x as int)) {
                        lemma_bset_wit(*c, acc@, g as int, x as int, xdec(*c, x as int));
                        let x2 = choose|x2: int| 0 <= x2 < x && bit(acc@, g * (c.xr as int) + x2) && #[trigger] xdec(*c, x2) == xdec(*c, x as int);
                        let y2 = g * xr + x2;
                        assert(0 <= y2 < nbits(*c));
                        assert(hitl(*c, s, y2));
                        lemma_hitl_wit(*c, s, y2);
                        let q2 = choose|q2: int| 0 <= q2 < s.len() && tbit(*c, rt(#[trigger] s[q2])) == y2;
                        assert(cgood(*c, rt(s[q2])));
                        lemma_tbit_dec(*c, rt(s[q2]), g as int, x2);
                        lemma_kf_rng(c.kx, rt(s[q2]));
                        assert(hitl(*c, s, y as int));
                        lemma_hitl_wit(*c, s, y as int);
                        let q1 = choose|q1: int| 0 <= q1 < s.len() && tbit(*c, rt(#[trigger] s[q1])) == y as int;
                        assert(cgood(*c, rt(s[q1])));
                        lemma_tbit_dec(*c, rt(s[q1]), g as int, x as int);
                        lemma_kf_rng(c.kx, rt(s[q1]));
                        assert(xrng(*c, x2));
                        assert(xrng(*c, x as int));
                        lemma_xdec_inj(*c, x2, x as int);
                    }
                    assert(s0.insert(xdec(*c, x as int)).len() == s0.len() + 1);
                }
                d = d + 1;
            } else {
                proof {
                    assert(!bit(acc@, y as int));
                    assert(bset(*c, acc@, g as int, x + 1) == s0);
                }
            }
            x = x + 1;
        }
        proof {
            lemma_bset_lvset(*c, s, acc@, g as int);
        }
        let ghost d0 = dcs@;
        dcs.push(d);
        proof {
            assert forall|g2: int| 0 <= g2 < g + 1 && #[trigger] cnt@[g2] > 0 implies dcs@[g2] as int == lvset(*c, s, g2).len() && dcs@[g2] >= 0 by {
                if g2 < g {
                    assert(dcs@[g2] == d0[g2]);
                }
            }
        }
        g = g + 1;
    }
    dcs
}

// =========================================================================================== the bits pass

#[verifier::spinoff_prover]
#[verifier::loop_isolation(false)]
fn bits_block(c: &CPlan, wrap: &Vec<Vec<u32>>, sl: usize, f: usize, stk: &mut Vec<i128>, sst: &mut Vec<u32>,
    gix: &mut Vec<usize>, bv: &mut Vec<i128>, bs: &mut Vec<u32>, bm: &mut Vec<u64>, Ghost(cur): Ghost<Seq<u32>>,
    Ghost(bl): Ghost<Seq<u32>>) -> (ok: bool)
    requires
        cplan_wf(*c),
        nbits(*c) <= BMAX_BITS,
        wrap@.len() == 1,
        wrap@[0]@.len() == sl,
        f <= BW,
        f <= sl,
        bl == wrap@[0]@.subrange(0, f as int),
        old(stk)@.len() == c.p.span * BW,
        old(sst)@.len() == c.p.span * BW,
        old(gix)@.len() == BW,
        old(bv)@.len() == 0,
        old(bs)@.len() == 0,
        lbits(*c, cur, old(bm)@),
        lgood(*c, cur),
    ensures
        final(stk)@.len() == old(stk)@.len(),
        final(sst)@.len() == old(sst)@.len(),
        final(gix)@.len() == BW,
        final(bv)@.len() == 0,
        final(bs)@.len() == 0,
        final(bm)@.len() == old(bm)@.len(),
        ok ==> lbits(*c, cur + bl, final(bm)@) && lgood(*c, cur + bl),
    no_unwind
{
    proof {
        assert(ids_len_ok(wrap@, sl as int));
        assert(c.p.na * BW == 0);
    }
    if !blk_plan(&c.p, wrap, sl, 0, f, stk, sst, gix, bv, bs) {
        return false;
    }
    proof {
        assert(kspan(c.kx) * f <= c.p.span * BW) by (nonlinear_arith)
            requires kspan(c.kx) <= c.p.span, f <= BW;
    }
    if !bk_eval(&c.kx, wrap, sl, 0, f, stk, 0) {
        return false;
    }
    let xr = c.xr;
    let mut i: usize = 0;
    proof {
        assert(cur + bl.take(0) =~= cur);
    }
    while i < f
        invariant
            cplan_wf(*c),
            nbits(*c) <= BMAX_BITS,
            xr == c.xr,
            wrap@.len() == 1,
            wrap@[0]@.len() == sl,
            f <= BW,
            f <= sl,
            bl == wrap@[0]@.subrange(0, f as int),
            stk@.len() == c.p.span * BW,
            gix@.len() == BW,
            blk_good(c.p, wrap@, 0, f as int, gix@),
            kslots(c.kx, wrap@, 0, f as int, stk@, 0),
            i <= f,
            bm@.len() == nbits(*c) / 64 + 1,
            lbits(*c, cur + bl.take(i as int), bm@),
            lgood(*c, cur + bl.take(i as int)),
        decreases f - i,
    {
        let ghost x = bl[i as int];
        let ghost t = rt(x);
        proof {
            assert(ids_tuple(wrap@, 0 + i) =~= t);
            assert(bt(wrap@, 0, i as int) == ids_tuple(wrap@, 0 + i));
            assert(kf_int(c.kx, t) == Some(stk@[0 + i] as int));
            assert(good(c.p, t) && gix@[i as int] as int == gidx(c.p, t) && gix@[i as int] < c.p.space);
        }
        let xv = stk[i];
        let d = match sub_ck(xv, c.xlo) {
            Some(d) => d,
            None => { return false; },
        };
        if d < 0 || d >= xr as i128 {
            return false;
        }
        let g = gix[i];
        let xd = d as usize;
        proof {
            assert(cgood(*c, t));
            assert(xof(*c, t) == xd as int);
            lemma_tbit_range(*c, t);
            assert(g * xr + xd < nbits(*c));
        }
        let y = g * xr + xd;
        proof {
            assert(y as int == tbit(*c, t));
            vstd::arithmetic::div_mod::lemma_div_is_ordered(y as int, nbits(*c), 64);
        }
        let ghost b0 = bm@;
        set_bit(bm, y);
        proof {
            let s0 = cur + bl.take(i as int);
            assert(cur + bl.take(i + 1) =~= s0.push(x));
            assert forall|z: int| 0 <= z < nbits(*c) implies #[trigger] bit(bm@, z) == hitl(*c, cur + bl.take(i + 1), z) by {
                vstd::arithmetic::div_mod::lemma_div_is_ordered(z, nbits(*c), 64);
                assert(bit(bm@, z) == (bit(b0, z) || z == y as int));
                lemma_hitl_push(*c, s0, x, z);
            }
            assert forall|q: int| 0 <= q < (cur + bl.take(i + 1)).len() implies #[trigger] cgood(*c, rt((cur + bl.take(i + 1))[q])) by {
                if q < s0.len() {
                    assert((cur + bl.take(i + 1))[q] == s0[q]);
                } else {
                    assert((cur + bl.take(i + 1))[q] == x);
                }
            }
        }
        i = i + 1;
    }
    proof {
        assert(bl.take(f as int) =~= bl);
    }
    true
}

#[verifier::spinoff_prover]
fn bits_range(c: &CPlan, kn: &Option<Kern>, rp: &RPlan, n: usize, lo: usize, hi: usize, sel: &mut Vec<u32>,
    wrap: &mut Vec<Vec<u32>>, stk: &mut Vec<i128>, sst: &mut Vec<u32>, gix: &mut Vec<usize>, bv: &mut Vec<i128>,
    bs: &mut Vec<u32>, bm: &mut Vec<u64>) -> (ok: bool)
    requires
        cplan_wf(*c),
        nbits(*c) <= BMAX_BITS,
        sel_wf(*kn, *rp, n as nat),
        lo <= hi <= n,
        n < NULL_ID,
        old(sel)@.len() >= BW,
        old(wrap)@.len() == 1,
        old(wrap)@[0]@.len() == old(sel)@.len(),
        old(stk)@.len() == c.p.span * BW,
        old(sst)@.len() == c.p.span * BW,
        old(gix)@.len() == BW,
        old(bv)@.len() == 0,
        old(bs)@.len() == 0,
        lbits(*c, Seq::<u32>::empty(), old(bm)@),
    ensures
        ok ==> lbits(*c, fsel_rows(*kn, lo as int, hi as int), final(bm)@) && lgood(*c, fsel_rows(*kn, lo as int, hi as int)),
    no_unwind
{
    let sl = sel.len();
    let mut b: usize = lo;
    proof {
        lemma_fsel_empty(*kn, lo as int);
    }
    while b < hi
        invariant
            cplan_wf(*c),
            nbits(*c) <= BMAX_BITS,
            sel_wf(*kn, *rp, n as nat),
            lo <= b <= hi,
            hi <= n,
            n < NULL_ID,
            sl >= BW,
            sel@.len() == sl,
            wrap@.len() == 1,
            wrap@[0]@.len() == sl,
            stk@.len() == c.p.span * BW,
            sst@.len() == c.p.span * BW,
            gix@.len() == BW,
            bv@.len() == 0,
            bs@.len() == 0,
            lbits(*c, fsel_rows(*kn, lo as int, b as int), bm@),
            lgood(*c, fsel_rows(*kn, lo as int, b as int)),
        decreases hi - b,
    {
        let e = if hi - b < BW { hi } else { b + BW };
        let cnt = select(kn, rp, n, b, e, sel);
        let ghost sv = sel@;
        core::mem::swap(&mut wrap[0], sel);
        let ghost cur = fsel_rows(*kn, lo as int, b as int);
        let ghost bl = fsel_rows(*kn, b as int, e as int);
        proof {
            assert(wrap@[0]@ == sv);
            lemma_fsel_split(*kn, lo as int, b as int, e as int);
            assert(wrap@[0]@.subrange(0, cnt as int) == bl);
        }
        if !bits_block(c, wrap, sl, cnt, stk, sst, gix, bv, bs, bm, Ghost(cur), Ghost(bl)) {
            return false;
        }
        b = e;
    }
    true
}

/// One bits task over rows `lo .. hi`.
pub struct CTask {
    pub plan: Arc<CPlan>,
    pub kn: Arc<Option<Kern>>,
    pub rp: Arc<RPlan>,
    pub n: usize,
    pub lo: usize,
    pub hi: usize,
    pub sel: Vec<u32>,
    pub wrap: Vec<Vec<u32>>,
    pub stk: Vec<i128>,
    pub sst: Vec<u32>,
    pub gix: Vec<usize>,
    pub bv: Vec<i128>,
    pub bs: Vec<u32>,
    pub bm: Vec<u64>,
}

impl WorkerTask for CTask {
    type Output = (Vec<u64>, bool);

    open spec fn pre(&self) -> bool {
        &&& cplan_wf(*self.plan)
        &&& nbits(*self.plan) <= BMAX_BITS
        &&& sel_wf(*self.kn, *self.rp, self.n as nat)
        &&& self.lo <= self.hi <= self.n
        &&& self.n < NULL_ID
        &&& self.sel@.len() >= BW
        &&& self.wrap@.len() == 1
        &&& self.wrap@[0]@.len() == self.sel@.len()
        &&& self.stk@.len() == self.plan.p.span * BW
        &&& self.sst@.len() == self.plan.p.span * BW
        &&& self.gix@.len() == BW
        &&& self.bv@.len() == 0
        &&& self.bs@.len() == 0
        &&& lbits(*self.plan, Seq::<u32>::empty(), self.bm@)
    }

    open spec fn post(&self, out: (Vec<u64>, bool)) -> bool {
        out.1 ==> lbits(*self.plan, fsel_rows(*self.kn, self.lo as int, self.hi as int), out.0@)
            && lgood(*self.plan, fsel_rows(*self.kn, self.lo as int, self.hi as int))
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: (Vec<u64>, bool)) {
        let CTask { plan, kn, rp, n, lo, hi, sel, wrap, stk, sst, gix, bv, bs, bm } = self;
        let mut sel = sel;
        let mut wrap = wrap;
        let mut stk = stk;
        let mut sst = sst;
        let mut gix = gix;
        let mut bv = bv;
        let mut bs = bs;
        let mut bm = bm;
        let pr: &CPlan = &*plan;
        let kr: &Option<Kern> = &*kn;
        let rr: &RPlan = &*rp;
        let ok = bits_range(pr, kr, rr, n, lo, hi, &mut sel, &mut wrap, &mut stk, &mut sst, &mut gix, &mut bv, &mut bs, &mut bm);
        (bm, ok)
    }
}

/// The bitmap of the table's selected rows (`None`: a selected row without its integers in range).
#[verifier::spinoff_prover]
pub fn run_cbits(cp: &Arc<CPlan>, kn: &Arc<Option<Kern>>, rp: &Arc<RPlan>, n: usize, workers: usize, dispatch: &mut Dispatch)
    -> (r: Option<Vec<u64>>)
    requires
        cplan_wf(**cp),
        nbits(**cp) <= BMAX_BITS,
        sel_wf(**kn, **rp, n as nat),
        n < NULL_ID,
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(bm) ==> lbits(**cp, fsel_rows(**kn, 0, n as int), bm@) && lgood(**cp, fsel_rows(**kn, 0, n as int)),
{
    let c: &CPlan = &**cp;
    let ghost gc = *c;
    let kr0: &Option<Kern> = &**kn;
    let ghost gk = *kr0;
    let nb = c.p.space * c.xr;
    let nw = nb / 64 + 1;
    let span = c.p.span;
    proof {
        assert(span * BW <= MAX_SPAN * BW) by (nonlinear_arith) requires span <= MAX_SPAN;
    }
    let sw = span * BW;
    let mut nt = n / FCHUNK;
    if nt > workers {
        nt = workers;
    }
    // at most 256 MB of task bitmaps
    if nt > 0x200_0000 / nw {
        nt = 0x200_0000 / nw;
    }
    if nt <= 1 {
        let mut sel: Vec<u32> = filled(BW, 0u32);
        let mut wrap: Vec<Vec<u32>> = Vec::new();
        wrap.push(filled(BW, 0u32));
        let mut stk: Vec<i128> = filled(sw, 0i128);
        let mut sst: Vec<u32> = filled(sw, 0u32);
        let mut gix: Vec<usize> = filled(BW, 0usize);
        let mut bv: Vec<i128> = Vec::new();
        let mut bs: Vec<u32> = Vec::new();
        let mut bm = zero_bits(c, nw);
        let rr: &RPlan = &**rp;
        if !bits_range(c, kr0, rr, n, 0, n, &mut sel, &mut wrap, &mut stk, &mut sst, &mut gix, &mut bv, &mut bs, &mut bm) {
            return None;
        }
        return Some(bm);
    }
    let size = n / nt;
    proof {
        assert(size * nt <= n) by (nonlinear_arith) requires size == n / nt, nt >= 1;
    }
    let mut tasks: Vec<CTask> = Vec::with_capacity(nt);
    let mut q: usize = 0;
    while q < nt
        invariant
            2 <= nt <= MAX_WORKERS,
            size * nt <= n,
            n < NULL_ID,
            q <= nt,
            **cp == gc,
            *c == gc,
            cplan_wf(gc),
            nbits(gc) <= BMAX_BITS,
            nw as int == nbits(gc) / 64 + 1,
            **kn == gk,
            sel_wf(gk, **rp, n as nat),
            sw == gc.p.span * BW,
            tasks@.len() == q,
            forall|t: int| 0 <= t < q ==> (#[trigger] tasks@[t]).pre() && *tasks@[t].plan == gc && *tasks@[t].kn == gk
                && tasks@[t].n == n
                && tasks@[t].lo as int == chunk_lo(t, size as int, nt as int, n as int)
                && tasks@[t].hi as int == chunk_lo(t + 1, size as int, nt as int, n as int),
        decreases nt - q,
    {
        proof {
            lemma_chunk(q as int, size as int, nt as int, n as int);
            assert((q + 1) * size == q * size + size) by (nonlinear_arith);
        }
        let lo = q * size;
        let hi = if q + 1 == nt { n } else { lo + size };
        let sel: Vec<u32> = padded(BW, 0u32);
        let mut wrap: Vec<Vec<u32>> = Vec::with_capacity(8);
        wrap.push(padded(BW, 0u32));
        let stk: Vec<i128> = padded(sw, 0i128);
        let sst: Vec<u32> = padded(sw, 0u32);
        let gix: Vec<usize> = padded(BW, 0usize);
        let bv: Vec<i128> = Vec::new();
        let bs: Vec<u32> = Vec::new();
        let bm = zero_bits(c, nw);
        tasks.push(CTask { plan: cp.clone(), kn: kn.clone(), rp: rp.clone(), n, lo, hi, sel, wrap, stk, sst, gix, bv, bs, bm });
        q = q + 1;
    }
    let ghost ts = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { return None; },
    };
    let mut acc = zero_bits(c, nw);
    proof {
        lemma_fsel_empty(gk, 0);
        assert(chunk_lo(0, size as int, nt as int, n as int) == 0);
        assert(lgood(gc, Seq::<u32>::empty()));
    }
    let mut t: usize = 0;
    while t < nt
        invariant
            2 <= nt <= MAX_WORKERS,
            size * nt <= n,
            n < NULL_ID,
            t <= nt,
            *c == gc,
            cplan_wf(gc),
            outs@.len() == nt,
            ts.len() == nt,
            forall|x: int| 0 <= x < nt ==> (#[trigger] ts[x]).post(outs@[x]) && *ts[x].plan == gc && *ts[x].kn == gk
                && ts[x].lo as int == chunk_lo(x, size as int, nt as int, n as int)
                && ts[x].hi as int == chunk_lo(x + 1, size as int, nt as int, n as int),
            lbits(gc, fsel_rows(gk, 0, chunk_lo(t as int, size as int, nt as int, n as int)), acc@),
            lgood(gc, fsel_rows(gk, 0, chunk_lo(t as int, size as int, nt as int, n as int))),
        decreases nt - t,
    {
        proof {
            lemma_chunk(t as int, size as int, nt as int, n as int);
            assert(ts[t as int].post(outs@[t as int]));
        }
        if !outs[t].1 {
            return None;
        }
        let ghost lo = chunk_lo(t as int, size as int, nt as int, n as int);
        let ghost hi = chunk_lo(t as int + 1, size as int, nt as int, n as int);
        let ghost a = fsel_rows(gk, 0, lo);
        let ghost b = fsel_rows(gk, lo, hi);
        proof {
            lemma_fsel_split(gk, 0, lo, hi);
        }
        merge_l(c, &mut acc, &outs[t].0, Ghost(a), Ghost(b));
        proof {
            assert forall|i: int| 0 <= i < (a + b).len() implies #[trigger] cgood(gc, rt((a + b)[i])) by {
                if i < a.len() {
                    assert((a + b)[i] == a[i]);
                } else {
                    assert((a + b)[i] == b[i - a.len()]);
                }
            }
        }
        t = t + 1;
    }
    proof {
        assert(chunk_lo(nt as int, size as int, nt as int, n as int) == n);
    }
    Some(acc)
}

// =========================================================================================== parallel counting

pub open spec fn orw(ao: Seq<(Vec<u64>, bool)>, t: int, w: int) -> u64
    decreases t,
{
    if t <= 0 { 0u64 } else { orw(ao, t - 1, w) | ao[t - 1].0@[w] }
}

pub open spec fn accs(ao: Seq<(Vec<u64>, bool)>, t: int, nw: int) -> Seq<u64> {
    Seq::new(nw as nat, |w: int| orw(ao, t, w))
}

/// The task bitmaps: task `t`'s of its row range `chunk_lo(t) .. chunk_lo(t + 1)`.
pub open spec fn touts_ok(c: CPlan, kn: Option<Kern>, ao: Seq<(Vec<u64>, bool)>, size: int, nt: int, n: int) -> bool {
    &&& ao.len() == nt
    &&& forall|t: int| 0 <= t < nt ==> lbits(c, fsel_rows(kn, chunk_lo(t, size, nt, n), chunk_lo(t + 1, size, nt, n)), #[trigger] ao[t].0@)
}

proof fn lemma_accs(c: CPlan, kn: Option<Kern>, ao: Seq<(Vec<u64>, bool)>, size: int, nt: int, n: int, t: int)
    requires touts_ok(c, kn, ao, size, nt, n), 0 <= t <= nt, 1 <= nt, 0 <= size, size * nt <= n,
    ensures lbits(c, fsel_rows(kn, 0, chunk_lo(t, size, nt, n)), accs(ao, t, nbits(c) / 64 + 1)),
    decreases t,
{
    let nw = nbits(c) / 64 + 1;
    if t == 0 {
        lemma_fsel_empty(kn, 0);
        assert(0 * size == 0) by (nonlinear_arith);
        assert(chunk_lo(0, size, nt, n) == 0);
        assert forall|w: int| 0 <= w < accs(ao, 0, nw).len() implies #[trigger] accs(ao, 0, nw)[w] == 0 by {}
        lemma_lbits_zero(c, accs(ao, 0, nw));
    } else {
        lemma_accs(c, kn, ao, size, nt, n, t - 1);
        lemma_chunk(t - 1, size, nt, n);
        let lo = chunk_lo(t - 1, size, nt, n);
        let hi = chunk_lo(t, size, nt, n);
        lemma_fsel_split(kn, 0, lo, hi);
        let a0 = accs(ao, t - 1, nw);
        let a1 = accs(ao, t, nw);
        let o = ao[t - 1].0@;
        assert(lbits(c, fsel_rows(kn, lo, hi), o));
        assert forall|y: int| 0 <= y < nbits(c) implies #[trigger] bit(a1, y) == hitl(c, fsel_rows(kn, 0, hi), y) by {
            vstd::arithmetic::div_mod::lemma_div_is_ordered(y, nbits(c), 64);
            vstd::arithmetic::div_mod::lemma_mod_pos_bound(y, 64);
            let wy = y / 64;
            let j = (y % 64) as u64;
            let (p, q) = (a0[wy], o[wy]);
            assert(a1[wy] == p | q);
            assert((((p | q) >> j) & 1u64 == 1u64) == (((p >> j) & 1u64 == 1u64) || ((q >> j) & 1u64 == 1u64))) by (bit_vector)
                requires j < 64;
            assert(bit(a0, y) == hitl(c, fsel_rows(kn, 0, lo), y));
            assert(bit(o, y) == hitl(c, fsel_rows(kn, lo, hi), y));
            lemma_hitl_cat(c, fsel_rows(kn, 0, lo), fsel_rows(kn, lo, hi), y);
        }
    }
}

fn or_word(ao: &Vec<(Vec<u64>, bool)>, w: usize, Ghost(nw): Ghost<int>) -> (r: u64)
    requires w < nw, forall|t: int| 0 <= t < ao@.len() ==> (#[trigger] ao@[t]).0@.len() == nw,
    ensures r == orw(ao@, ao@.len() as int, w as int),
    no_unwind
{
    let nt = ao.len();
    let mut r: u64 = 0;
    let mut t: usize = 0;
    while t < nt
        invariant
            nt == ao@.len(),
            t <= nt,
            w < nw,
            forall|t2: int| 0 <= t2 < ao@.len() ==> (#[trigger] ao@[t2]).0@.len() == nw,
            r == orw(ao@, t as int, w as int),
        decreases nt - t,
    {
        r = r | ao[t].0[w];
        t = t + 1;
    }
    r
}

/// The distinct counts of the non-empty groups `g0 .. g1` into `out[g - g0]`, over the OR of the task bitmaps.
#[verifier::spinoff_prover]
fn count_range(c: &CPlan, ao: &Vec<(Vec<u64>, bool)>, cnt: &Vec<i64>, g0: usize, g1: usize, out: &mut Vec<i64>,
    Ghost(s): Ghost<Seq<u32>>)
    requires
        cplan_wf(*c),
        nbits(*c) <= BMAX_BITS,
        lbits(*c, s, accs(ao@, ao@.len() as int, nbits(*c) / 64 + 1)),
        forall|t: int| 0 <= t < ao@.len() ==> (#[trigger] ao@[t]).0@.len() == nbits(*c) / 64 + 1,
        lgood(*c, s),
        cnt@.len() == c.p.space,
        g0 <= g1 <= c.p.space,
        old(out)@.len() == g1 - g0,
    ensures
        final(out)@.len() == g1 - g0,
        forall|g: int| g0 <= g < g1 && #[trigger] cnt@[g] > 0 ==> final(out)@[g - g0] as int == lvset(*c, s, g).len()
            && final(out)@[g - g0] >= 0,
    no_unwind
{
    let ghost nw = nbits(*c) / 64 + 1;
    let ghost acc = accs(ao@, ao@.len() as int, nw);
    let xr = c.xr;
    let mut g: usize = g0;
    while g < g1
        invariant
            cplan_wf(*c),
            nbits(*c) <= BMAX_BITS,
            xr == c.xr,
            nw == nbits(*c) / 64 + 1,
            acc == accs(ao@, ao@.len() as int, nw),
            lbits(*c, s, acc),
            forall|t: int| 0 <= t < ao@.len() ==> (#[trigger] ao@[t]).0@.len() == nw,
            lgood(*c, s),
            cnt@.len() == c.p.space,
            g0 <= g <= g1,
            g1 <= c.p.space,
            out@.len() == g1 - g0,
            forall|g2: int| g0 <= g2 < g && #[trigger] cnt@[g2] > 0 ==> out@[g2 - g0] as int == lvset(*c, s, g2).len()
                && out@[g2 - g0] >= 0,
        decreases g1 - g,
    {
        if cnt[g] > 0 {
            proof {
                assert(g * xr + xr <= nbits(*c)) by (nonlinear_arith) requires g < c.p.space, xr == c.xr, nbits(*c) == c.p.space * c.xr;
            }
            let base = g * xr;
            let mut d: i64 = 0;
            let mut x: usize = 0;
            let mut cwi: usize = usize::MAX;
            let mut cw: u64 = 0;
            proof {
                lemma_bset_finite(*c, acc, g as int, 0);
            }
            while x < xr
                invariant
                    cplan_wf(*c),
                    nbits(*c) <= BMAX_BITS,
                    xr == c.xr,
                    g < c.p.space,
                    base == g * xr,
                    base + xr <= nbits(*c),
                    nw == nbits(*c) / 64 + 1,
                    acc == accs(ao@, ao@.len() as int, nw),
                    lbits(*c, s, acc),
                    forall|t: int| 0 <= t < ao@.len() ==> (#[trigger] ao@[t]).0@.len() == nw,
                    lgood(*c, s),
                    cwi != usize::MAX ==> cwi < nw && cw == acc[cwi as int],
                    x <= xr,
                    0 <= d <= x,
                    bset(*c, acc, g as int, x as int).finite(),
                    d as int == bset(*c, acc, g as int, x as int).len(),
                decreases xr - x,
            {
                let y = base + x;
                proof {
                    vstd::arithmetic::div_mod::lemma_div_is_ordered(y as int, nbits(*c), 64);
                }
                let wi = y / 64;
                if wi != cwi {
                    cw = or_word(ao, wi, Ghost(nw));
                    cwi = wi;
                }
                let wd = cw;
                proof {
                    assert(wd == acc[(y / 64) as int]);
                }
                let ghost s0 = bset(*c, acc, g as int, x as int);
                if (wd >> ((y % 64) as u64)) & 1u64 == 1u64 {
                    proof {
                        assert(bit(acc, y as int));
                        assert(bset(*c, acc, g as int, x + 1) == s0.insert(xdec(*c, x as int)));
                        if s0.contains(xdec(*c, x as int)) {
                            lemma_bset_wit(*c, acc, g as int, x as int, xdec(*c, x as int));
                            let x2 = choose|x2: int| 0 <= x2 < x && bit(acc, g * (c.xr as int) + x2) && #[trigger] xdec(*c, x2) == xdec(*c, x as int);
                            let y2 = g * xr + x2;
                            assert(0 <= y2 < nbits(*c));
                            assert(hitl(*c, s, y2));
                            lemma_hitl_wit(*c, s, y2);
                            let q2 = choose|q2: int| 0 <= q2 < s.len() && tbit(*c, rt(#[trigger] s[q2])) == y2;
                            assert(cgood(*c, rt(s[q2])));
                            lemma_tbit_dec(*c, rt(s[q2]), g as int, x2);
                            lemma_kf_rng(c.kx, rt(s[q2]));
                            assert(hitl(*c, s, y as int));
                            lemma_hitl_wit(*c, s, y as int);
                            let q1 = choose|q1: int| 0 <= q1 < s.len() && tbit(*c, rt(#[trigger] s[q1])) == y as int;
                            assert(cgood(*c, rt(s[q1])));
                            lemma_tbit_dec(*c, rt(s[q1]), g as int, x as int);
                            lemma_kf_rng(c.kx, rt(s[q1]));
                            assert(xrng(*c, x2));
                            assert(xrng(*c, x as int));
                            lemma_xdec_inj(*c, x2, x as int);
                        }
                        assert(s0.insert(xdec(*c, x as int)).len() == s0.len() + 1);
                    }
                    d = d + 1;
                } else {
                    proof {
                        assert(!bit(acc, y as int));
                        assert(bset(*c, acc, g as int, x + 1) == s0);
                    }
                }
                x = x + 1;
            }
            proof {
                lemma_bset_lvset(*c, s, acc, g as int);
            }
            let ghost o0 = out@;
            out[g - g0] = d;
            proof {
                assert forall|g2: int| g0 <= g2 < g + 1 && #[trigger] cnt@[g2] > 0 implies out@[g2 - g0] as int == lvset(*c, s, g2).len()
                    && out@[g2 - g0] >= 0 by {
                    if g2 < g {
                        assert(out@[g2 - g0] == o0[g2 - g0]);
                    }
                }
            }
        }
        g = g + 1;
    }
}

/// One counting task: the distinct counts of the groups `g0 .. g1`.
pub struct KTask {
    pub plan: Arc<CPlan>,
    pub ao: Arc<Vec<(Vec<u64>, bool)>>,
    pub cnt: Arc<Vec<i64>>,
    pub g0: usize,
    pub g1: usize,
    pub out: Vec<i64>,
    pub sel: Ghost<Seq<u32>>,
}

impl WorkerTask for KTask {
    type Output = Vec<i64>;

    open spec fn pre(&self) -> bool {
        &&& cplan_wf(*self.plan)
        &&& nbits(*self.plan) <= BMAX_BITS
        &&& lbits(*self.plan, self.sel@, accs((*self.ao)@, (*self.ao)@.len() as int, nbits(*self.plan) / 64 + 1))
        &&& forall|t: int| 0 <= t < (*self.ao)@.len() ==> (#[trigger] (*self.ao)@[t]).0@.len() == nbits(*self.plan) / 64 + 1
        &&& lgood(*self.plan, self.sel@)
        &&& (*self.cnt)@.len() == self.plan.p.space
        &&& self.g0 <= self.g1 <= self.plan.p.space
        &&& self.out@.len() == self.g1 - self.g0
    }

    open spec fn post(&self, out: Vec<i64>) -> bool {
        &&& out@.len() == self.g1 - self.g0
        &&& forall|g: int| self.g0 <= g < self.g1 && #[trigger] (*self.cnt)@[g] > 0 ==>
                out@[g - self.g0] as int == lvset(*self.plan, self.sel@, g).len() && out@[g - self.g0] >= 0
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.g0 as u64, self.g1 as u64)
    }

    fn run(self) -> (r: Vec<i64>) {
        let KTask { plan, ao, cnt, g0, g1, out, sel } = self;
        let mut out = out;
        let pr: &CPlan = &*plan;
        count_range(pr, &*ao, &*cnt, g0, g1, &mut out, sel);
        out
    }
}

/// The distinct count of every non-empty group of the table's selection (`None`: a selected row without its
/// integers in range): task bitmaps, then the groups counted on tasks over the OR of the bitmaps.
#[verifier::spinoff_prover]
pub fn cd_counts(cp: &Arc<CPlan>, kn: &Arc<Option<Kern>>, rp: &Arc<RPlan>, n: usize, cnt: &Arc<Vec<i64>>, workers: usize,
    dispatch: &mut Dispatch) -> (r: Option<Vec<i64>>)
    requires
        cplan_wf(**cp),
        nbits(**cp) <= BMAX_BITS,
        sel_wf(**kn, **rp, n as nat),
        n < NULL_ID,
        1 <= workers <= MAX_WORKERS,
        (**cnt)@.len() == cp.p.space,
    ensures
        r matches Some(dcs) ==> dcs@.len() == cp.p.space && lgood(**cp, fsel_rows(**kn, 0, n as int))
            && forall|g: int| 0 <= g < cp.p.space && #[trigger] (**cnt)@[g] > 0 ==>
                dcs@[g] as int == lvset(**cp, fsel_rows(**kn, 0, n as int), g).len() && dcs@[g] >= 0,
{
    let c: &CPlan = &**cp;
    let ghost gc = *c;
    let kr0: &Option<Kern> = &**kn;
    let ghost gk = *kr0;
    let ghost l = fsel_rows(gk, 0, n as int);
    let space = c.p.space;
    let nb = c.p.space * c.xr;
    let nw = nb / 64 + 1;
    let span = c.p.span;
    proof {
        assert(span * BW <= MAX_SPAN * BW) by (nonlinear_arith) requires span <= MAX_SPAN;
    }
    let sw = span * BW;
    let mut nt = n / FCHUNK;
    if nt > workers {
        nt = workers;
    }
    // at most 256 MB of task bitmaps
    if nt > 0x200_0000 / nw {
        nt = 0x200_0000 / nw;
    }
    if nt <= 1 {
        let bm = run_cbits(cp, kn, rp, n, workers, dispatch)?;
        let dcs = count_l(c, &bm, &**cnt, Ghost(l));
        return Some(dcs);
    }
    let size = n / nt;
    proof {
        assert(size * nt <= n) by (nonlinear_arith) requires size == n / nt, nt >= 1;
    }
    let mut tasks: Vec<CTask> = Vec::with_capacity(nt);
    let mut q: usize = 0;
    while q < nt
        invariant
            2 <= nt <= MAX_WORKERS,
            size * nt <= n,
            n < NULL_ID,
            q <= nt,
            **cp == gc,
            *c == gc,
            cplan_wf(gc),
            nbits(gc) <= BMAX_BITS,
            nw as int == nbits(gc) / 64 + 1,
            **kn == gk,
            sel_wf(gk, **rp, n as nat),
            sw == gc.p.span * BW,
            tasks@.len() == q,
            forall|t: int| 0 <= t < q ==> (#[trigger] tasks@[t]).pre() && *tasks@[t].plan == gc && *tasks@[t].kn == gk
                && tasks@[t].n == n
                && tasks@[t].lo as int == chunk_lo(t, size as int, nt as int, n as int)
                && tasks@[t].hi as int == chunk_lo(t + 1, size as int, nt as int, n as int),
        decreases nt - q,
    {
        proof {
            lemma_chunk(q as int, size as int, nt as int, n as int);
            assert((q + 1) * size == q * size + size) by (nonlinear_arith);
        }
        let lo = q * size;
        let hi = if q + 1 == nt { n } else { lo + size };
        let sel: Vec<u32> = padded(BW, 0u32);
        let mut wrap: Vec<Vec<u32>> = Vec::with_capacity(8);
        wrap.push(padded(BW, 0u32));
        let stk: Vec<i128> = padded(sw, 0i128);
        let sst: Vec<u32> = padded(sw, 0u32);
        let gix: Vec<usize> = padded(BW, 0usize);
        let bv: Vec<i128> = Vec::new();
        let bs: Vec<u32> = Vec::new();
        let bm = zero_bits(c, nw);
        tasks.push(CTask { plan: cp.clone(), kn: kn.clone(), rp: rp.clone(), n, lo, hi, sel, wrap, stk, sst, gix, bv, bs, bm });
        q = q + 1;
    }
    let ghost ts = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { return None; },
    };
    let mut t: usize = 0;
    while t < nt
        invariant
            t <= nt,
            outs@.len() == nt,
            ts.len() == nt,
            forall|x: int| 0 <= x < t ==> (#[trigger] outs@[x]).1,
        decreases nt - t,
    {
        if !outs[t].1 {
            return None;
        }
        t = t + 1;
    }
    proof {
        assert forall|x: int| 0 <= x < nt implies lbits(gc, fsel_rows(gk, chunk_lo(x, size as int, nt as int, n as int),
            chunk_lo(x + 1, size as int, nt as int, n as int)), #[trigger] outs@[x].0@)
            && lgood(gc, fsel_rows(gk, chunk_lo(x, size as int, nt as int, n as int), chunk_lo(x + 1, size as int, nt as int, n as int))) by {
            assert(ts[x].post(outs@[x]));
            assert(outs@[x].1);
        }
        assert(touts_ok(gc, gk, outs@, size as int, nt as int, n as int));
        assert forall|x: int| 0 <= x < nt implies #[trigger] lgood(gc, fsel_rows(gk, chunk_lo(x, size as int, nt as int, n as int),
            chunk_lo(x + 1, size as int, nt as int, n as int))) by {
            assert(ts[x].post(outs@[x]));
            assert(outs@[x].1);
        }
        lemma_accs(gc, gk, outs@, size as int, nt as int, n as int, nt as int);
        assert(chunk_lo(nt as int, size as int, nt as int, n as int) == n);
        // every selected row good: the task ranges tile the table
        lemma_lgood_tasks(gc, gk, size as int, nt as int, n as int, nt as int);
    }
    let ao = Arc::new(outs);
    // the counting tasks: contiguous group ranges
    let mut kt = workers;
    if kt > space {
        kt = space;
    }
    if kt < 1 {
        kt = 1;
    }
    let gs = space / kt;
    proof {
        assert(gs * kt <= space) by (nonlinear_arith) requires gs == space / kt, kt >= 1;
    }
    let mut ktasks: Vec<KTask> = Vec::with_capacity(kt);
    let mut z: usize = 0;
    while z < kt
        invariant
            1 <= kt <= MAX_WORKERS,
            gs * kt <= space,
            space == gc.p.space,
            z <= kt,
            **cp == gc,
            cplan_wf(gc),
            nbits(gc) <= BMAX_BITS,
            lbits(gc, l, accs((*ao)@, (*ao)@.len() as int, nbits(gc) / 64 + 1)),
            forall|t2: int| 0 <= t2 < (*ao)@.len() ==> (#[trigger] (*ao)@[t2]).0@.len() == nbits(gc) / 64 + 1,
            lgood(gc, l),
            (**cnt)@.len() == space,
            ktasks@.len() == z,
            forall|t2: int| 0 <= t2 < z ==> (#[trigger] ktasks@[t2]).pre() && *ktasks@[t2].plan == gc
                && *ktasks@[t2].cnt == **cnt && ktasks@[t2].sel@ == l
                && ktasks@[t2].g0 as int == chunk_lo(t2, gs as int, kt as int, space as int)
                && ktasks@[t2].g1 as int == chunk_lo(t2 + 1, gs as int, kt as int, space as int),
        decreases kt - z,
    {
        proof {
            lemma_chunk(z as int, gs as int, kt as int, space as int);
            assert((z + 1) * gs == z * gs + gs) by (nonlinear_arith);
        }
        let g0 = z * gs;
        let g1 = if z + 1 == kt { space } else { g0 + gs };
        let out: Vec<i64> = padded(g1 - g0, 0i64);
        ktasks.push(KTask { plan: cp.clone(), ao: ao.clone(), cnt: cnt.clone(), g0, g1, out, sel: Ghost(l) });
        z = z + 1;
    }
    let ghost kts = ktasks@;
    let kouts = match fork_join(dispatch, ktasks) {
        Ok(o) => o,
        Err(_) => { return None; },
    };
    let mut dcs: Vec<i64> = Vec::with_capacity(space);
    let mut u: usize = 0;
    while u < kt
        invariant
            1 <= kt <= MAX_WORKERS,
            gs * kt <= space,
            space == gc.p.space,
            u <= kt,
            kouts@.len() == kt,
            kts.len() == kt,
            forall|x: int| 0 <= x < kt ==> (#[trigger] kts[x]).post(kouts@[x]) && *kts[x].cnt == **cnt && kts[x].sel@ == l
                && *kts[x].plan == gc
                && kts[x].g0 as int == chunk_lo(x, gs as int, kt as int, space as int)
                && kts[x].g1 as int == chunk_lo(x + 1, gs as int, kt as int, space as int),
            dcs@.len() == chunk_lo(u as int, gs as int, kt as int, space as int),
            forall|g: int| 0 <= g < dcs@.len() && #[trigger] (**cnt)@[g] > 0 ==> dcs@[g] as int == lvset(gc, l, g).len() && dcs@[g] >= 0,
        decreases kt - u,
    {
        proof {
            lemma_chunk(u as int, gs as int, kt as int, space as int);
            assert(kts[u as int].post(kouts@[u as int]));
        }
        let ko = &kouts[u];
        let m = ko.len();
        let mut i: usize = 0;
        let ghost d0 = dcs@;
        let ghost a = chunk_lo(u as int, gs as int, kt as int, space as int);
        while i < m
            invariant
                m == ko@.len(),
                i <= m,
                a == d0.len(),
                a + m <= space,
                dcs@.len() == a + i,
                forall|g: int| 0 <= g < a ==> #[trigger] dcs@[g] == d0[g],
                forall|g: int| a <= g < a + i ==> #[trigger] dcs@[g] == ko@[g - a],
            decreases m - i,
        {
            dcs.push(ko[i]);
            i = i + 1;
        }
        proof {
            let b = chunk_lo(u as int + 1, gs as int, kt as int, space as int);
            assert(m == b - a);
            assert forall|g: int| 0 <= g < dcs@.len() && #[trigger] (**cnt)@[g] > 0 implies dcs@[g] as int == lvset(gc, l, g).len() && dcs@[g] >= 0 by {
                if g < a {
                    assert(dcs@[g] == d0[g]);
                } else {
                    assert(dcs@[g] == ko@[g - a]);
                    assert(kts[u as int].g0 <= g < kts[u as int].g1);
                }
            }
        }
        u = u + 1;
    }
    proof {
        assert(chunk_lo(kt as int, gs as int, kt as int, space as int) == space);
    }
    Some(dcs)
}

proof fn lemma_lgood_tasks(c: CPlan, kn: Option<Kern>, size: int, nt: int, n: int, t: int)
    requires
        0 <= t <= nt, 1 <= nt, 0 <= size, size * nt <= n,
        forall|x: int| 0 <= x < nt ==> #[trigger] lgood(c, fsel_rows(kn, chunk_lo(x, size, nt, n), chunk_lo(x + 1, size, nt, n))),
    ensures lgood(c, fsel_rows(kn, 0, chunk_lo(t, size, nt, n))),
    decreases t,
{
    if t == 0 {
        lemma_fsel_empty(kn, 0);
        assert(0 * size == 0) by (nonlinear_arith);
        assert(chunk_lo(0, size, nt, n) == 0);
    } else {
        lemma_lgood_tasks(c, kn, size, nt, n, t - 1);
        lemma_chunk(t - 1, size, nt, n);
        let lo = chunk_lo(t - 1, size, nt, n);
        let hi = chunk_lo(t, size, nt, n);
        lemma_fsel_split(kn, 0, lo, hi);
        let a = fsel_rows(kn, 0, lo);
        let b = fsel_rows(kn, lo, hi);
        assert(lgood(c, fsel_rows(kn, chunk_lo(t - 1, size, nt, n), chunk_lo(t - 1 + 1, size, nt, n))));
        assert(lgood(c, b));
        assert forall|i: int| 0 <= i < (a + b).len() implies #[trigger] cgood(c, rt((a + b)[i])) by {
            if i < a.len() {
                assert((a + b)[i] == a[i]);
            } else {
                assert((a + b)[i] == b[i - a.len()]);
            }
        }
    }
}

// =========================================================================================== plans

/// The accumulation plan (distinct slot `jd` a COUNT(*) placeholder) and the distinct plan with the same keys, over
/// dictionary keys and argument whose code ranges need no pass (`None`: another key or argument, or too many groups).
fn cd_plans<'a>(kfs: Vec<KFn>, aggs: &Vec<EAgg>, jd: usize, e: &EExpr, lv: &Vec<VLeaf<'a>>, Ghost(db): Ghost<Database>,
    Ghost(dom): Ghost<spec_fn(Seq<u32>) -> bool>, Ghost(rowf): Ghost<spec_fn(Seq<u32>) -> Row>) -> (r: Option<(GPlan, CPlan)>)
    requires
        leaves_ok(dom, rowf, lv@),
        jd < aggs@.len(),
        aggs@.len() < 0x1000,
        kfs@.len() < 0x1000,
        forall|i: int| 0 <= i < kfs@.len() ==> kf_wf(#[trigger] kfs@[i]),
    ensures
        r matches Some((p, cp)) ==> {
            &&& plan_wf(p)
            &&& cplan_wf(cp)
            &&& p.nk == kfs@.len() && p.keys@ == kfs@ && p.na == aggs@.len() && p.checks@.len() == 0
            &&& cp.p.nk == p.nk && cp.p.keys@ == p.keys@ && cp.p.lo@ == p.lo@ && cp.p.rad@ == p.rad@ && cp.p.space == p.space
            &&& cp.p.checks@.len() == 0
            &&& kcompiled(db, dom, rowf, view_expr(*e), cp.kx)
            &&& p.ops@[jd as int] == 0
            &&& forall|j: int| 0 <= j < p.na && j != jd ==> #[trigger] agg_op(view_agg(aggs@[j]), p.ops@[j])
            &&& forall|j: int| 0 <= j < p.na && j != jd && p.ops@[j] != 0 ==>
                    #[trigger] acompiled(db, dom, rowf, agg_expr(view_agg(aggs@[j])), p.args@[j])
        },
{
    let nk = kfs.len();
    let na = aggs.len();
    let kx = compile_key(e, lv, Ghost(db), Ghost(dom), Ghost(rowf))?;
    let (ops, args, sc) = compile_mixed(aggs, jd, lv, Ghost(db), Ghost(dom), Ghost(rowf))?;
    let mut all = kfs_clone(&kfs);
    let ghost a0 = all@;
    all.push(kf_clone(&kx));
    proof {
        assert forall|i: int| 0 <= i < all@.len() implies kf_wf(#[trigger] all@[i]) by {
            if i < nk { assert(all@[i] == a0[i]); }
        }
    }
    let (mn, mx) = dict_bounds(&all)?;
    let mut mnk: Vec<i128> = Vec::with_capacity(nk);
    let mut mxk: Vec<i128> = Vec::with_capacity(nk);
    let mut i: usize = 0;
    while i < nk
        invariant
            nk + 1 == mn@.len(),
            nk + 1 == mx@.len(),
            i <= nk,
            mnk@.len() == i,
            mxk@.len() == i,
        decreases nk - i,
    {
        mnk.push(mn[i]);
        mxk.push(mx[i]);
        i = i + 1;
    }
    let xlo = mn[nk];
    let xhi = mx[nk];
    if xhi < xlo || xlo < -0x1_0000_0000_0000_0000i128 || xhi > 0x1_0000_0000_0000_0000i128 {
        return None;
    }
    if xhi - xlo >= XMAX as i128 {
        return None;
    }
    let xr = (xhi - xlo + 1) as usize;
    if !kx_nn_exec(&kx, xlo, xr) {
        return None;
    }
    let (lo, rad, space) = make_radices(&mnk, &mxk)?;
    if space > 0x1000_0000 / (na + 1) {
        return None;
    }
    proof {
        assert(space * (na + 1) <= 0x1000_0000) by (nonlinear_arith) requires space as int <= 0x1000_0000int / (na as int + 1), na >= 0;
        assert(space * (0 + 1) <= 0x1000_0000) by (nonlinear_arith) requires space * (na + 1) <= 0x1000_0000, na >= 0, space >= 0;
        assert(radseq(rad@, nk as nat) == radseq(rad@, mnk@.len()));
    }
    let kfs0 = kfs_clone(&kfs);
    let lo0 = crate::agent::aggregation::count_distinct::count_distinct_with_aggregates::i128s_clone(&lo);
    let rad0 = crate::agent::aggregation::count_distinct::count_distinct_with_aggregates::usizes_clone(&rad);
    let p = build_plan(nk, kfs, lo, rad, space, na, ops, args, sc, Vec::new())?;
    let p0 = build_plan(nk, kfs0, lo0, rad0, space, 0, Vec::new(), Vec::new(), Vec::new(), Vec::new())?;
    let kspn = kf_span(&kx)?;
    if kspn > p0.span {
        return None;
    }
    let cp = CPlan { p: p0, kx, xlo, xr };
    Some((p, cp))
}

proof fn lemma_rows_sem_m<'a, 'b>(db: Database, env: &Env<'a, 'b>, t: usize, p: GPlan, kv: Seq<Expr>, av: Seq<Agg>,
    jd: int, cp: CPlan, ex: Expr, l: Seq<u32>, rows: Seq<Row>)
    requires
        one_env(db, env, t),
        plan_wf(p),
        mbinds(db, env_dom(db, env), env_rowf(db, env), p, kv, av, jd, cp, ex),
        hgood(p, l),
        lgood(cp, l),
        forall|q: int| 0 <= q < l.len() ==> (#[trigger] l[q] as int) < db.tables[t as int].len(),
        rows == trows(db, t as int, l),
    ensures
        keys_of(db, svals_view(env.ctx@), rows, kv, av).len() == l.len(),
        gargs_of(db, svals_view(env.ctx@), rows, kv, av).len() == l.len(),
        forall|q: int| 0 <= q < l.len() ==> #[trigger] group_input(db, svals_view(env.ctx@) + rows[q], kv, av)
            == Ok::<(Row, Row), SqlError>((krow(p, rt(l[q])), mrow(p, cp, jd, rt(l[q])))),
        forall|q: int| 0 <= q < l.len() ==> #[trigger] keys_of(db, svals_view(env.ctx@), rows, kv, av)[q] == krow(p, rt(l[q])),
        forall|q: int| 0 <= q < l.len() ==> #[trigger] gargs_of(db, svals_view(env.ctx@), rows, kv, av)[q] == mrow(p, cp, jd, rt(l[q])),
{
    hide(group_input);
    hide(agg_args);
    let c = svals_view(env.ctx@);
    let dom = env_dom(db, env);
    let rowf = env_rowf(db, env);
    assert forall|q: int| #![trigger l[q]] 0 <= q < l.len() implies group_input(db, c + rows[q], kv, av)
        == Ok::<(Row, Row), SqlError>((krow(p, rt(l[q])), mrow(p, cp, jd, rt(l[q]))))
        && keys_of(db, c, rows, kv, av)[q] == krow(p, rt(l[q]))
        && gargs_of(db, c, rows, kv, av)[q] == mrow(p, cp, jd, rt(l[q])) by {
        let x = l[q];
        lemma_one_row(db, env, t, x);
        assert(dom(rt(x)));
        assert(good(p, rt(l[q])));
        assert(cgood(cp, rt(l[q])));
        lemma_mrow_sem(db, dom, rowf, p, kv, av, jd, cp, ex, rt(x));
        assert(rowf(rt(x)) == c + rows[q]);
        assert(keys_of(db, c, rows, kv, av)[q] == crate::engine_link::congruence::group_key(db, c, kv, av)(rows[q]));
        assert(gargs_of(db, c, rows, kv, av)[q] == crate::engine_link::congruence::group_args(db, c, kv, av)(rows[q]));
    }
}

// =========================================================================================== output rows

/// One row per non-empty group of the selection `l` (rows `rows`), in dense index order, slot `jd` the group's
/// distinct count `dcs[g]` (`None`: a value outside the representation).
#[verifier::spinoff_prover]
fn group_out_cd<'a, 'b>(p: &GPlan, cp: &CPlan, jd: usize, env: &Env<'a, 'b>, t: usize, keys: &'a Vec<EExpr>, aggs: &Vec<EAgg>,
    cnt: &Vec<i64>, rep: &Vec<u32>, sum: &Vec<i128>, msc: &Vec<u32>, dcs: &Vec<i64>, Ghost(ex): Ghost<Expr>,
    Ghost(db): Ghost<Database>, Ghost(c): Ghost<Row>, Ghost(l): Ghost<Seq<u32>>, Ghost(rows): Ghost<Seq<Row>>,
    Ghost(input): Ghost<Query>) -> (r: Option<MRel<'a>>)
    requires
        one_env(db, env, t),
        c == svals_view(env.ctx@),
        rows == trows(db, t as int, l),
        forall|q: int| 0 <= q < l.len() ==> (#[trigger] l[q] as int) < db.tables[t as int].len(),
        forall|i: int| 0 <= i < p.nk ==> #[trigger] kcompiled(db, env_dom(db, env), env_rowf(db, env), view_expr(keys@[i]), p.keys@[i]),
        plan_wf(*p),
        cplan_wf(*cp),
        cp.p.nk == p.nk && cp.p.keys@ == p.keys@ && cp.p.lo@ == p.lo@ && cp.p.rad@ == p.rad@,
        hacc_ok(*p, l, cnt@, rep@, sum@, msc@),
        hgood(*p, l),
        lgood(*cp, l),
        dcs@.len() == p.space,
        forall|g: int| 0 <= g < p.space && #[trigger] cnt@[g] > 0 ==> dcs@[g] as int == lvset(*cp, l, g).len() && dcs@[g] >= 0,
        l.len() < NULL_ID,
        rows.len() == l.len(),
        p.nk == keys@.len(),
        p.na == aggs@.len(),
        jd < p.na,
        view_agg(aggs@[jd as int]) == Agg::DistinctAgg(Box::new(Agg::Count(ex))),
        forall|j: int| 0 <= j < p.na && j != jd ==> #[trigger] agg_op(view_agg(aggs@[j]), p.ops@[j]),
        forall|q: int| 0 <= q < l.len() ==> #[trigger] group_input(db, c + rows[q], view_exprs(keys@), view_aggs(aggs@))
            == Ok::<(Row, Row), SqlError>((krow(*p, rt(l[q])), mrow(*p, *cp, jd as int, rt(l[q])))),
        keys_of(db, c, rows, view_exprs(keys@), view_aggs(aggs@)).len() == l.len(),
        gargs_of(db, c, rows, view_exprs(keys@), view_aggs(aggs@)).len() == l.len(),
        forall|q: int| 0 <= q < l.len() ==> #[trigger] keys_of(db, c, rows, view_exprs(keys@), view_aggs(aggs@))[q] == krow(*p, rt(l[q])),
        forall|q: int| 0 <= q < l.len() ==> #[trigger] gargs_of(db, c, rows, view_exprs(keys@), view_aggs(aggs@))[q]
            == mrow(*p, *cp, jd as int, rt(l[q])),
    ensures
        r matches Some(m) ==> {
            &&& mrel_wf(&m)
            &&& m.width == keys@.len() + aggs@.len()
            &&& bag_ok(db, c, input, rows) ==> bag_ok(db, c, Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@),
                    input: Box::new(input) }, mrel_rows(&m))
        },
{
    let ghost kv = view_exprs(keys@);
    let ghost av = view_aggs(aggs@);
    let ghost gp = *p;
    let ghost gc = *cp;
    let ghost n = l.len();
    proof {
        lemma_view_exprs_index(keys@);
        lemma_view_aggs_index(aggs@);
    }
    let ghost ks = keys_of(db, c, rows, kv, av);
    let ghost gargs = gargs_of(db, c, rows, kv, av);
    let space = p.space;
    let nk = p.nk;
    let na = p.na;
    proof {
        assert(space * na <= 0x1000_0000) by (nonlinear_arith) requires space * (na + 1) <= 0x1000_0000, space >= 1, na >= 0;
    }
    let mut tup: Vec<u32> = filled(1, 0u32);
    let w = nk + na;
    let mut ne: usize = 0;
    let mut g0: usize = 0;
    while g0 < space
        invariant g0 <= space, ne <= g0, cnt@.len() == space,
        decreases space - g0,
    {
        if cnt[g0] > 0 {
            ne = ne + 1;
        }
        g0 = g0 + 1;
    }
    let mut cols: Vec<Vec<SVal<'a>>> = Vec::with_capacity(w);
    let mut x0: usize = 0;
    while x0 < w
        invariant x0 <= w, cols@.len() == x0, forall|x: int| 0 <= x < x0 ==> (#[trigger] cols@[x])@.len() == 0,
        decreases w - x0,
    {
        cols.push(Vec::with_capacity(ne));
        x0 = x0 + 1;
    }
    let mut row: Vec<SVal<'a>> = Vec::with_capacity(w);
    let mut dg: Vec<i128> = filled(nk, 0i128);
    let mut no: usize = 0;
    let ghost mut pos: Seq<int> = Seq::empty();
    let ghost mut outkeys: Seq<Row> = Seq::empty();
    let ghost mut aggrows: Seq<Row> = Seq::empty();
    let ghost mut outs: Seq<Row> = Seq::empty();
    let mut g: usize = 0;
    while g < space
        invariant
            plan_wf(gp),
            cplan_wf(gc),
            *cp == gc,
            gc.p.nk == gp.nk && gc.p.keys@ == gp.keys@ && gc.p.lo@ == gp.lo@ && gc.p.rad@ == gp.rad@,
            dg@.len() == nk,
            *p == gp,
            space == gp.space,
            nk == gp.nk,
            na == gp.na,
            w == nk + na,
            na == aggs@.len(),
            nk == keys@.len(),
            jd < na,
            n < NULL_ID,
            n == l.len(),
            tup@.len() == 1,
            g <= space,
            hacc_ok(gp, l, cnt@, rep@, sum@, msc@),
            hgood(gp, l),
            lgood(gc, l),
            dcs@.len() == space,
            forall|g2: int| 0 <= g2 < space && #[trigger] cnt@[g2] > 0 ==> dcs@[g2] as int == lvset(gc, l, g2).len() && dcs@[g2] >= 0,
            space * na <= 0x1000_0000,
            ks.len() == n,
            gargs.len() == n,
            forall|q: int| 0 <= q < n ==> #[trigger] ks[q] == krow(gp, rt(l[q])),
            forall|q: int| 0 <= q < n ==> #[trigger] gargs[q] == mrow(gp, gc, jd as int, rt(l[q])),
            forall|j: int| 0 <= j < na ==> #[trigger] av[j] == view_agg(aggs@[j]),
            av[jd as int] == Agg::DistinctAgg(Box::new(Agg::Count(ex))),
            forall|j: int| 0 <= j < na && j != jd ==> #[trigger] agg_op(view_agg(aggs@[j]), gp.ops@[j]),
            av.len() == na,
            one_env(db, env, t),
            rows == trows(db, t as int, l),
            forall|q: int| 0 <= q < l.len() ==> (#[trigger] l[q] as int) < db.tables[t as int].len(),
            forall|i: int| 0 <= i < nk ==> #[trigger] kcompiled(db, env_dom(db, env), env_rowf(db, env), view_expr(keys@[i]), gp.keys@[i]),
            cols@.len() == w,
            no == pos.len(),
            forall|x: int| 0 <= x < w ==> (#[trigger] cols@[x])@.len() == pos.len(),
            outkeys.len() == pos.len(),
            aggrows.len() == pos.len(),
            outs.len() == pos.len(),
            pos.len() < NULL_ID,
            pos.len() <= g,
            forall|o: int| 0 <= o < pos.len() ==> 0 <= #[trigger] pos[o] < g && cnt@[pos[o]] > 0,
            forall|o1: int, o2: int| 0 <= o1 < o2 < pos.len() ==> #[trigger] pos[o1] < #[trigger] pos[o2],
            forall|g2: int| 0 <= g2 < g && cnt@[g2] > 0 ==> exists|o: int| 0 <= o < pos.len() && #[trigger] pos[o] == g2,
            forall|o: int| 0 <= o < pos.len() ==> #[trigger] outkeys[o] == krow(gp, rt(rep@[pos[o]])),
            forall|o: int| 0 <= o < pos.len() ==> (#[trigger] outs[o]).len() == w,
            forall|o: int, x: int| 0 <= o < pos.len() && 0 <= x < w ==> sval_ok(#[trigger] cols@[x]@[o])
                && cols@[x]@[o]@ == outs[o][x],
            forall|o: int| 0 <= o < pos.len() ==> #[trigger] outs[o] == outkeys[o] + aggrows[o],
            forall|o: int| 0 <= o < pos.len() ==> #[trigger] agg_row(av, group_members(ks, gargs, outkeys[o]))
                == Ok::<Row, SqlError>(aggrows[o]),
            forall|o: int| 0 <= o < pos.len() ==> #[trigger] aggs_order_free(av, group_members(ks, gargs, outkeys[o])),
        decreases space - g,
    {
        if cnt[g] > 0 {
            let x = rep[g];
            proof {
                assert(l.contains(rep@[g as int]) && hing(gp, g as int, rep@[g as int]));
            }
            tup.set(0, x);
            let ghost rt0 = tup@;
            proof {
                assert(rt0 =~= rt(x));
            }
            let ghost kr = krow(gp, rt0);
            row.clear();
            let okd = group_keys(p, g, &mut dg, Ghost(rt0));
            let mut i: usize = 0;
            while i < nk
                invariant
                    plan_wf(gp),
                    dg@.len() == nk,
                    okd ==> forall|y: int| 0 <= y < nk ==> kf_int(gp.keys@[y], rt0) == Some(#[trigger] dg@[y] as int),
                    *p == gp,
                    nk == gp.nk,
                    tup@ == rt0,
                    good(gp, rt0),
                    kr == krow(gp, rt0),
                    i <= nk,
                    row@.len() == i,
                    svals_ok(row@),
                    forall|y: int| 0 <= y < i ==> (#[trigger] row@[y])@ == kr[y],
                    one_env(db, env, t),
                    rt0 == rt(x),
                    (x as int) < db.tables[t as int].len(),
                    nk == keys@.len(),
                    forall|i2: int| 0 <= i2 < nk ==> #[trigger] kcompiled(db, env_dom(db, env), env_rowf(db, env), view_expr(keys@[i2]), gp.keys@[i2]),
                decreases nk - i,
            {
                let xk = if okd {
                    dg[i]
                } else {
                    match kf_eval(&p.keys[i], &tup) {
                        Some(v) => v,
                        None => { return None; },
                    }
                };
                proof {
                    lemma_kf_rng(gp.keys@[i as int], rt0);
                }
                let v: SVal<'a> = match kf_value(&p.keys[i], xk, &tup) {
                    Some(v) => v,
                    None => {
                        proof {
                            lemma_one_row(db, env, t, x);
                            assert(env_dom(db, env)(rt0));
                            assert(keys_good(gp, rt0));
                            assert(kf_int(gp.keys@[i as int], rt0) is Some);
                            assert(kcompiled(db, env_dom(db, env), env_rowf(db, env), view_expr(keys@[i as int]), gp.keys@[i as int]));
                            assert(env_rowf(db, env)(rt0) == env_row(db, env, tup@));
                        }
                        match crate::agent::expressions::row_evaluation::ev_expr(&keys[i], env, &tup, Ghost(db)) {
                            Some(v) => v,
                            None => { return None; },
                        }
                    },
                };
                let ghost before = row@;
                row.push(v);
                proof {
                    assert forall|y: int| 0 <= y < row@.len() implies sval_ok(#[trigger] row@[y]) by {
                        if y < i { assert(row@[y] == before[y]); }
                    }
                }
                i = i + 1;
            }
            // the members of this group: exactly the selected rows of its dense index, in both plans
            proof {
                assert forall|q: int| 0 <= q < ks.len() implies
                    #[trigger] row_not_distinct(ks[q], kr) == (gidx(gp, rt(l[q])) == g as int) by {
                    assert(good(gp, rt(l[q])));
                    lemma_key_match(gp, rt(l[q]), rt0);
                }
                assert forall|q: int| 0 <= q < ks.len() implies
                    #[trigger] row_not_distinct(ks[q], kr) == (gidx(gc.p, rt(l[q])) == g as int) by {
                    lemma_gidx_same(gc.p, gp, rt(l[q]));
                }
            }
            let mut j: usize = 0;
            while j < na
                invariant
                    plan_wf(gp),
                    cplan_wf(gc),
                    *p == gp,
                    nk == gp.nk,
                    na == gp.na,
                    w == nk + na,
                    jd < na,
                    g < space,
                    space == gp.space,
                    n == l.len(),
                    hacc_ok(gp, l, cnt@, rep@, sum@, msc@),
                    hgood(gp, l),
                    lgood(gc, l),
                    dcs@.len() == space,
                    forall|g2: int| 0 <= g2 < space && #[trigger] cnt@[g2] > 0 ==> dcs@[g2] as int == lvset(gc, l, g2).len() && dcs@[g2] >= 0,
                    space * na <= 0x1000_0000,
                    ks.len() == n,
                    gargs.len() == n,
                    forall|q: int| 0 <= q < n ==> #[trigger] gargs[q] == mrow(gp, gc, jd as int, rt(l[q])),
                    forall|q: int| 0 <= q < ks.len() ==> #[trigger] row_not_distinct(ks[q], kr) == (gidx(gp, rt(l[q])) == g as int),
                    forall|q: int| 0 <= q < ks.len() ==> #[trigger] row_not_distinct(ks[q], kr) == (gidx(gc.p, rt(l[q])) == g as int),
                    forall|jj: int| 0 <= jj < na ==> #[trigger] av[jj] == view_agg(aggs@[jj]),
                    av[jd as int] == Agg::DistinctAgg(Box::new(Agg::Count(ex))),
                    forall|jj: int| 0 <= jj < na && jj != jd ==> #[trigger] agg_op(view_agg(aggs@[jj]), gp.ops@[jj]),
                    av.len() == na,
                    na == aggs@.len(),
                    j <= na,
                    cnt@[g as int] > 0,
                    row@.len() == nk + j,
                    svals_ok(row@),
                    forall|y: int| 0 <= y < nk ==> (#[trigger] row@[y])@ == kr[y],
                    forall|jj: int| 0 <= jj < j ==> agg_value(av[jj], column(group_members(ks, gargs, kr), jj))
                        == Ok::<Val, SqlError>((#[trigger] row@[nk + jj])@),
                    forall|jj: int| 0 <= jj < j ==> #[trigger] agg_order_free(av[jj], column(group_members(ks, gargs, kr), jj)),
                decreases na - j,
            {
                let v = if j == jd {
                    let d = dcs[g];
                    proof {
                        assert(dcs@[g as int] as int == lvset(gc, l, g as int).len() && dcs@[g as int] >= 0);
                        assert forall|q: int| 0 <= q < n implies (#[trigger] gargs[q])[jd as int] == dval(gc, rt(l[q])) by {
                            assert(gargs[q] == mrow(gp, gc, jd as int, rt(l[q])));
                        }
                        lemma_cd_value_l(gc, l, ks, gargs, kr, g as int, ex, av[jd as int], jd as int, d);
                    }
                    SVal::Int(d)
                } else {
                    proof {
                        lemma_grid(g as int, j as int, na as int, space as int);
                        assert forall|q: int| 0 <= q < ks.len() implies (#[trigger] gargs[q])[j as int] == aval(gp, j as int, rt(l[q])) by {
                            assert(gargs[q] == mrow(gp, gc, jd as int, rt(l[q])));
                            assert(arow(gp, rt(l[q]))[j as int] == aval(gp, j as int, rt(l[q])));
                        }
                        lemma_hcell_prefix(gp, l, g as int, j as int, ks, gargs, kr, n as int);
                        assert(ks.take(n as int) =~= ks);
                        assert(gargs.take(n as int) =~= gargs);
                        assert(l.take(n as int) =~= l);
                        lemma_hcnt_bound(gp, l, g as int);
                        assert(cnt@[g as int] as int == hcnt(gp, l, g as int));
                        assert(sum@[cix(g as int, j as int, na as int)] as int == hsum(gp, l, g as int, j as int));
                        assert(msc@[cix(g as int, j as int, na as int)] as int == hmsc(gp, l, g as int, j as int));
                        assert(agg_op(av[j as int], gp.ops@[j as int]));
                    }
                    let y = g * na + j;
                    match fin_value(&aggs[j], p.ops[j], cnt[g], sum[y], msc[y], p.sc[j], &p.pw,
                        Ghost(column(group_members(ks, gargs, kr), j as int))) {
                        Some(v) => v,
                        None => { return None; },
                    }
                };
                let ghost before = row@;
                row.push(v);
                proof {
                    assert forall|yy: int| 0 <= yy < row@.len() implies sval_ok(#[trigger] row@[yy]) by {
                        if yy < nk + j { assert(row@[yy] == before[yy]); }
                    }
                    assert forall|jj: int| 0 <= jj < j + 1 implies agg_value(av[jj], column(group_members(ks, gargs, kr), jj))
                        == Ok::<Val, SqlError>((#[trigger] row@[nk + jj])@) by {
                        if jj < j { assert(row@[nk + jj] == before[nk + jj]); }
                    }
                    if j != jd {
                        assert(agg_op(av[j as int], gp.ops@[j as int]));
                        assert(agg_order_free(av[j as int], column(group_members(ks, gargs, kr), j as int)));
                    }
                    assert forall|jj: int| 0 <= jj < j + 1 implies #[trigger] agg_order_free(av[jj], column(group_members(ks, gargs, kr), jj)) by {
                    }
                }
                j = j + 1;
            }
            let ghost arow_o = Seq::new(na as nat, |jj: int| row@[nk + jj]@);
            proof {
                let vr = agg_value_results(av, group_members(ks, gargs, kr));
                assert forall|jj: int| 0 <= jj < vr.len() implies #[trigger] vr[jj] == Ok::<Val, SqlError>(arow_o[jj]) by {}
                lemma_collect_all(vr, arow_o);
                crate::bridge::collect::lemma_collect_pointwise::<Val>();
                assert(agg_row(av, group_members(ks, gargs, kr)) == collect(vr));
                assert(svals_view(row@) =~= kr + arow_o);
                assert forall|jj: int| 0 <= jj < av.len() implies #[trigger] agg_order_free(av[jj], column(group_members(ks, gargs, kr), jj)) by {}
                assert(aggs_order_free(av, group_members(ks, gargs, kr)));
            }
            let ghost op = pos;
            let ghost c0 = cols@;
            let mut x: usize = 0;
            while x < w
                invariant
                    cols@.len() == w,
                    c0.len() == w,
                    row@.len() == w,
                    x <= w,
                    forall|x2: int| 0 <= x2 < x ==> (#[trigger] cols@[x2])@ == c0[x2]@.push(row@[x2]),
                    forall|x2: int| x <= x2 < w ==> #[trigger] cols@[x2] == c0[x2],
                decreases w - x,
            {
                let v = row[x];
                cols[x].push(v);
                proof {
                    assert forall|x2: int| 0 <= x2 < x + 1 implies (#[trigger] cols@[x2])@ == c0[x2]@.push(row@[x2]) by {}
                }
                x = x + 1;
            }
            no = no + 1;
            proof {
                let ghost newrow = kr + arow_o;
                assert(svals_view(row@) == newrow);
                assert forall|o: int, x2: int| 0 <= o < op.len() + 1 && 0 <= x2 < w implies sval_ok(#[trigger] cols@[x2]@[o])
                    && cols@[x2]@[o]@ == outs.push(newrow)[o][x2] by {
                    assert(cols@[x2]@ == c0[x2]@.push(row@[x2]));
                    if o < op.len() {
                        assert(cols@[x2]@[o] == c0[x2]@[o]);
                    } else {
                        assert(cols@[x2]@[o] == row@[x2]);
                        assert(row@[x2]@ == svals_view(row@)[x2]);
                    }
                }
            }
            proof {
                pos = pos.push(g as int);
                outkeys = outkeys.push(kr);
                aggrows = aggrows.push(arow_o);
                outs = outs.push(kr + arow_o);
                assert forall|g2: int| 0 <= g2 < g + 1 && cnt@[g2] > 0 implies exists|o: int| 0 <= o < pos.len() && #[trigger] pos[o] == g2 by {
                    if g2 < g {
                        let o = choose|o: int| 0 <= o < op.len() && #[trigger] op[o] == g2;
                        assert(pos[o] == g2);
                    } else {
                        assert(pos[op.len() as int] == g2);
                    }
                }
            }
        }
        g = g + 1;
    }
    let ghost np = pos.len();
    let m = MRel { width: w, len: no, cols };
    proof {
        assert(mrel_wf(&m));
        assert(mrel_rows(&m) =~= outs) by {
            assert forall|o: int| 0 <= o < np implies #[trigger] mrel_rows(&m)[o] == outs[o] by {
                assert(mrel_row(&m, o) =~= outs[o]) by {
                    assert forall|x2: int| 0 <= x2 < w implies #[trigger] mrel_row(&m, o)[x2] == outs[o][x2] by {
                        assert(sval_ok(m.cols@[x2]@[o]) && m.cols@[x2]@[o]@ == outs[o][x2]);
                    }
                }
            }
        }
    }
    proof {
        assert forall|o: int| 0 <= o < np implies #[trigger] mrel_rows(&m)[o] == outkeys[o] + aggrows[o] by {}
        assert forall|q: int| 0 <= q < n implies outkeys.contains(#[trigger] ks[q]) by {
            let tq = rt(l[q]);
            assert(good(gp, tq));
            lemma_digs_ok(gp, tq);
            let gq = gidx(gp, tq);
            assert(hing(gp, gq, l[q]));
            lemma_hcnt_pos(gp, l, gq, q);
            assert(cnt@[gq] > 0);
            let o = choose|o: int| 0 <= o < pos.len() && #[trigger] pos[o] == gq;
            let rt2 = rt(rep@[gq]);
            assert(hing(gp, gq, rep@[gq]));
            lemma_key_match(gp, tq, rt2);
            assert(outkeys[o] == ks[q]);
        }
        assert forall|o: int| 0 <= o < np implies ks.contains(#[trigger] outkeys[o]) by {
            let x = rep@[pos[o]];
            assert(l.contains(x));
            let q = choose|q: int| 0 <= q < l.len() && l[q] == x;
            assert(ks[q] == outkeys[o]);
        }
        assert forall|o1: int, o2: int| 0 <= o1 < np && 0 <= o2 < np && o1 != o2 implies outkeys[o1] != outkeys[o2] by {
            let t1 = rt(rep@[pos[o1]]);
            let t2 = rt(rep@[pos[o2]]);
            assert(hing(gp, pos[o1], rep@[pos[o1]]));
            assert(hing(gp, pos[o2], rep@[pos[o2]]));
            lemma_key_match(gp, t1, t2);
            if o1 < o2 { assert(pos[o1] < pos[o2]); } else { assert(pos[o2] < pos[o1]); }
        }
        let tags = Seq::new(nk as nat, |i: int| kf_tag(gp.keys@[i]));
        assert(rows_tagged(ks, n as int, tags)) by {
            assert forall|q: int, i: int| 0 <= q < n && 0 <= i < tags.len() implies has_tag(#[trigger] ks[q][i], tags[i]) by {
                let tq = rt(l[q]);
                assert(good(gp, tq));
                assert(kf_int(gp.keys@[i], tq) is Some);
                lemma_kf_rng(gp.keys@[i], tq);
                lemma_kf_tag(gp.keys@[i], kf_int(gp.keys@[i], tq)->Some_0);
            }
        }
        if bag_ok(db, c, input, rows) {
            assert forall|q: int| 0 <= q < rows.len() implies #[trigger] group_input(db, c + rows[q], kv, av) is Ok by {}
            lemma_group_link(db, c, rows, input, kv, av, tags, outkeys, aggrows, mrel_rows(&m));
        }
    }
    Some(m)
}

// =========================================================================================== the path

/// Fused GROUP BY with one `COUNT(DISTINCT e)` over a base table with an optional WHERE (`None`: not this path).
pub fn fscan_cd<'a>(input: &'a EQuery, ctx: &Vec<SVal<'a>>, tabs: &Tables, keys: &'a Vec<EExpr>, aggs: &'a Vec<EAgg>,
    workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>) -> (r: Option<MRel<'a>>)
    requires
        1 <= workers <= MAX_WORKERS,
        tables_ok(tabs, db),
        svals_ok(ctx@),
    ensures
        r matches Some(m) ==> mrel_wf(&m) && m.width == keys@.len() + aggs@.len()
            && bag_ok(db, svals_view(ctx@), Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@),
                input: Box::new(view_query(*input)) }, mrel_rows(&m)),
{
    match input {
        EQuery::Filter { pred, input: inner } => match &**inner {
            EQuery::Table(t) => {
                proof {
                    assert(view_query(**inner) == Query::Table(*t as nat));
                    assert(in_shape(view_query(*input), Some(pred), *t));
                }
                fscan_cd_t(input, Some(pred), *t, ctx, tabs, keys, aggs, workers, dispatch, Ghost(db))
            },
            _ => None,
        },
        EQuery::Table(t) => {
            proof {
                assert(in_shape(view_query(*input), None, *t));
            }
            fscan_cd_t(input, None, *t, ctx, tabs, keys, aggs, workers, dispatch, Ghost(db))
        },
        _ => None,
    }
}

#[verifier::spinoff_prover]
fn fscan_cd_t<'a>(input: &'a EQuery, pred_opt: Option<&'a EPred>, t: usize, ctx: &Vec<SVal<'a>>, tabs: &Tables,
    keys: &'a Vec<EExpr>, aggs: &'a Vec<EAgg>, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>)
    -> (r: Option<MRel<'a>>)
    requires
        1 <= workers <= MAX_WORKERS,
        tables_ok(tabs, db),
        svals_ok(ctx@),
        in_shape(view_query(*input), pred_opt, t),
    ensures
        r matches Some(m) ==> mrel_wf(&m) && m.width == keys@.len() + aggs@.len()
            && bag_ok(db, svals_view(ctx@), Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@),
                input: Box::new(view_query(*input)) }, mrel_rows(&m)),
{
    if t >= crate::flat_tables::TABLE_COUNT {
        return None;
    }
    proof {
        assert(table_ok(tabs, db, t as int));
    }
    let n = tabs.rows[t];
    if n == 0 || n >= NULL_ID as usize {
        return None;
    }
    let na = aggs.len();
    let nk = keys.len();
    if na >= 0x1000 || nk >= 0x1000 || nk == 0 {
        return None;
    }
    let (jd, e) = distinct_slot(aggs)?;
    let ghost ex = view_expr(*e);
    let mut inputs: Vec<Input<'a>> = Vec::new();
    inputs.push(Input::Base(t));
    proof {
        assert(inputs_wf(db, inputs@)) by {
            assert forall|k: int| 0 <= k < inputs@.len() implies input_wf(db, #[trigger] &inputs@[k]) by {
                assert(k == 0);
            }
        }
    }
    let posmap = crate::agent::relations::from_block_shape::make_posmap(&inputs, tabs, Ghost(db));
    let env = Env { ctx, tabs, inputs: &inputs, posmap: &posmap };
    let ghost c = svals_view(ctx@);
    proof {
        assert(one_env(db, &env, t));
    }
    let mut conjs: Vec<&'a EPred> = Vec::new();
    match pred_opt {
        Some(pr) => {
            crate::agent::relations::from_block_shape::collect_conjs(pr, &mut conjs);
            proof {
                assert(conj_views(Seq::<&'a EPred>::empty()) =~= Seq::<Pred>::empty());
                assert(conj_views(conjs@) =~= and_conjs(view_pred(*pr)));
            }
        },
        None => {},
    }
    let cls = crate::agent::planning::conjunct_totality::env_classes(&env, Ghost(db))?;
    let subs = crate::agent::planning::subquery_conjunct_plans::plain_subs(&env, &conjs, Ghost(db));
    if !crate::agent::planning::conjunct_totality::check_total(&env, &conjs, &subs, &cls, Ghost(db)) {
        return None;
    }
    let kn = where_kernel(&env, &conjs, n, Ghost(db), Ghost(t))?;
    let rp = sel_plan(&kn, Ghost(n as nat));
    let ghost dom = env_dom(db, &env);
    let ghost rowf = env_rowf(db, &env);
    let lv = env_leaves(&env, Ghost(db));
    let kfs = compile_keys(keys, &lv, Ghost(db), Ghost(dom), Ghost(rowf))?;
    let ghost gk0 = kfs@;
    let (plan, cp) = cd_plans(kfs, aggs, jd, e, &lv, Ghost(db), Ghost(dom), Ghost(rowf))?;
    let ghost p = plan;
    let ghost gc = cp;
    let ghost kv = view_exprs(keys@);
    let ghost av = view_aggs(aggs@);
    proof {
        lemma_view_exprs_index(keys@);
        lemma_view_aggs_index(aggs@);
        assert(av[jd as int] == view_agg(aggs@[jd as int]));
        assert forall|i: int| 0 <= i < p.nk implies #[trigger] kcompiled(db, dom, rowf, kv[i], p.keys@[i]) by {
            assert(kcompiled(db, dom, rowf, view_expr(keys@[i]), gk0[i]));
        }
        assert(mbinds(db, dom, rowf, p, kv, av, jd as int, gc, ex));
    }
    let space = cp.p.space;
    let xr = cp.xr;
    if xr > BMAX_BITS || space > BMAX_BITS / xr {
        return None;
    }
    proof {
        assert(space * xr <= BMAX_BITS) by (nonlinear_arith) requires space <= BMAX_BITS as int / xr as int, xr >= 1;
        assert(nbits(gc) <= BMAX_BITS);
    }
    let xj: Vec<usize> = Vec::new();
    let xm: Vec<bool> = Vec::new();
    proof {
        assert(p.space * (0 + 1) <= 0x1000_0000) by (nonlinear_arith) requires p.space * (p.na + 1) <= 0x1000_0000, p.na >= 0, p.space >= 0;
        assert(xplan_ok(p, xj@, xm@));
    }
    let ap = Arc::new(plan);
    let aca = Arc::new(cp);
    let akn = Arc::new(kn);
    let arp = Arc::new(rp);
    let axj = Arc::new(xj);
    let axm = Arc::new(xm);
    let (cnt0, rep, sum, msc, _ext) = run_scan(&ap, &akn, &arp, n, workers, dispatch, &axj, &axm)?;
    let acnt = Arc::new(cnt0);
    let dcs = cd_counts(&aca, &akn, &arp, n, &acnt, workers, dispatch)?;
    let cnt: &Vec<i64> = &*acnt;
    let kr: &Option<Kern> = &*akn;
    let ghost gk = *kr;
    let ghost l = fsel_rows(gk, 0, n as int);
    let pr: &GPlan = &*ap;
    let cr: &CPlan = &*aca;
    let ghost rows = trows(db, t as int, l);
    let ghost q_in = view_query(*input);
    proof {
        lemma_fsel_props(gk, 0, n as int);
        rng(0, n as int).lemma_filter_len(fpass(gk));
        assert forall|q: int| 0 <= q < l.len() implies (#[trigger] l[q] as int) < db.tables[t as int].len() by {}
        lemma_rows_sem_m(db, &env, t, p, kv, av, jd as int, gc, ex, l, rows);
        match pred_opt {
            Some(pr0) => {
                assert(conj_views(conjs@) == and_conjs(view_pred(*pr0)));
            },
            None => {},
        }
        lemma_input_ok(db, &env, t, q_in, conj_views(conjs@), gk);
        assert(bag_ok(db, c, q_in, rows));
        assert forall|i: int| 0 <= i < p.nk implies #[trigger] kcompiled(db, env_dom(db, &env), env_rowf(db, &env),
            view_expr(keys@[i]), p.keys@[i]) by {
            assert(kcompiled(db, dom, rowf, kv[i], p.keys@[i]));
        }
        assert forall|j: int| 0 <= j < p.na && j != jd implies #[trigger] agg_op(view_agg(aggs@[j]), p.ops@[j]) by {}
    }
    let m = group_out_cd(pr, cr, jd, &env, t, keys, aggs, cnt, &rep, &sum, &msc, &dcs, Ghost(ex), Ghost(db), Ghost(c),
        Ghost(l), Ghost(rows), Ghost(q_in))?;
    Some(m)
}

} // verus!
