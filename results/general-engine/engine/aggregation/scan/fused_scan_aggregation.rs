//! Fused scan / filter / GROUP BY (or aggregation) over one base table: `GroupBy(keys, aggs, Filter(p, Table t))`,
//! `Aggregate(aggs, Filter(p, Table t))` and the same without WHERE, without materializing the filtered row list.
//!
//! The WHERE conjuncts compile into one kernel (`scan_kernels::kernel_conj`: every conjunct must have one and none may be
//! a LIKE / SUBSTRING leaf); keys and aggregate arguments compile over the table's column leaves exactly as in
//! `computed_key_group_by` (`GPlan`: dense group index from key digits, exact sums aligned to one scale). Each worker task scans
//! a contiguous row range block by block (`block_selection::select`: integer-range passes, then the kernel), evaluates the
//! keys and arguments of the selected rows of the block column-at-a-time (`computed_key_group_by::blk_plan` over a one-input id
//! list held in a task-local buffer), and accumulates into task-local dense arrays (padded, preallocated on the
//! calling thread). The calling thread merges the tasks in row order and builds one row per non-empty group
//! (straight into the output columns). Survivors of several row blocks are gathered before they are evaluated
//! (sparse selections), arguments evaluate in place, few groups accumulate through `interleaved_lane_sums`'s interleaved lanes, and
//! many groups (fast path) go through `partitioned_accumulation`'s partitions instead of task-local dense arrays.
//!
//! Meaning: the selected rows of `[lo, hi)` are `block_selection::fsel_rows(kn, lo, hi)` (a ghost row-id sequence); the
//! accumulators of a sequence of rows are `hcnt`, `hsum`, `hmsc` (as `computed_key_group_by`'s `gcnt`, `gsum`, `gmsc` over the
//! one-row tuples `rt(x)`), and adjacent ranges merge (`lemma_hmerge`). The rows of the whole table's selection are
//! the canonical outcome of the filter itself (`lemma_filter_rows`: SQLSpec keeps the table rows on which the
//! condition is `True`, in order), so `computed_key_group_by`'s output link (`lemma_group_link`, `general_group_by::lemma_aggregate_out`)
//! finishes the proof.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::spec::relation::*;
use crate::spec::equality::*;
use crate::spec::numeric::pow10;
use crate::exec::ast::*;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::work::{filled, put};
use crate::agent::values::sql_values::*;
use crate::agent::storage_access::base_tables::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::expressions::compiled_expressions::{
    AExpr, NExpr, NTy, ax_spec, nx_wf, nx_spec, env_dom, env_rowf, lemma_ax_typed, env_leaves
};
use crate::agent::filters::scan_kernels::{Kern, kv, kern_wf, has_like, RPlan, rng};
use crate::agent::filters::block_selection::{
    sel_wf, select, fsel_rows, lemma_fsel_empty, lemma_fsel_split, fpass, lemma_fsel_props, sel_plan
};
use crate::agent::expressions::block_evaluation::{BW, padded, zeros_i64, zeros_u32};
use crate::agent::aggregation::dense::computed_key_group_by::{
    GPlan, good, gidx, aadd, asc, plan_wf, al, blk_good, vok, lemma_digs_ok, blk_keys, keys_good, nonull, checks_good,
    args_good, blk_plan, merge_cells, binds, krow, arow, lemma_row_sem, aval, dcell, lemma_dcell_empty,
    lemma_dcell_step, kcompiled, agg_op, xview, group_keys, kf_eval, lemma_kf_rng, kf_value, lemma_key_match, fin_value,
    kf_tag, lemma_kf_tag, digs, lemma_members_all, compile_aggs, compile_keys_x, kf_dec, make_radices, radseq,
    build_plan, prodr, rads
};
use crate::agent::aggregation::general_group_by::{lemma_grid, keys_of, gargs_of};
use crate::agent::aggregation::aggregation_routing::{group_query, kviews, klen};
use crate::link::join::keep;
use crate::exec::relational::domain::agg_value_results;
use crate::bridge::collect::lemma_collect_all;
use crate::agent::aggregation::scan::min_max_accumulators::*;
use crate::agent::aggregation::dense::dense_group_by::{lemma_group_link, cix};
use crate::agent::support::chunk_bounds::{chunk_lo, lemma_chunk};
use crate::agent::support::checked_arithmetic::add_ck;
use crate::agent::relations::tuple_lists::{ids_tuple, ids_len_ok, rt};
use crate::agent::expressions::bounded_block_evaluation::MAX_SPAN;
use crate::agent::expressions::key_expressions::{KFn, kf_int, kf_wf};
use crate::agent::filters::single_table_filter::{
    FCHUNK, lemma_input_ok, lemma_one_row, one_env, trows, where_kernel
};

verus! {

/// Largest number of accumulator cells of all tasks together.
pub const FMAX_CELLS: usize = 0x200_0000;
/// A task with a large group space gets at least one selected row per this many of its cells (sampled estimate).
pub const FCELL_ROWS: usize = 2;
/// Rows a task scans at most when tasks are cut down for a large group space.
pub const FSCAN_ROWS: usize = 0x40_0000;
/// Row blocks sampled for the selection estimate.
pub const SAMPLE_BLOCKS: usize = 256;

/// An estimate of the number of selected rows of `[0, n)`: `SAMPLE_BLOCKS` blocks of `BW` rows spread evenly,
/// scaled (a cost estimate only; `n` itself for small inputs).
pub fn est_selected(kn: &Option<Kern>, rp: &RPlan, n: usize) -> (r: usize)
    requires sel_wf(*kn, *rp, n as nat), n < NULL_ID,
{
    if n <= SAMPLE_BLOCKS * BW {
        return n;
    }
    let mut sel: Vec<u32> = filled(BW, 0u32);
    let step = n / SAMPLE_BLOCKS;
    proof {
        assert(step >= BW) by (nonlinear_arith) requires step == n / SAMPLE_BLOCKS, n > SAMPLE_BLOCKS * BW;
        assert(step * SAMPLE_BLOCKS <= n) by (nonlinear_arith) requires step == n / SAMPLE_BLOCKS;
    }
    let mut hits: usize = 0;
    let mut i: usize = 0;
    while i < SAMPLE_BLOCKS
        invariant
            i <= SAMPLE_BLOCKS,
            hits <= i * BW,
            sel@.len() == BW,
            sel_wf(*kn, *rp, n as nat),
            n < NULL_ID,
            step >= BW,
            step * SAMPLE_BLOCKS <= n,
        decreases SAMPLE_BLOCKS - i,
    {
        proof {
            assert(i * step + step <= SAMPLE_BLOCKS * step) by (nonlinear_arith) requires i < SAMPLE_BLOCKS, step >= 0;
        }
        let b = i * step;
        let c = select(kn, rp, n, b, b + BW, &mut sel);
        hits = hits + c;
        i = i + 1;
    }
    proof {
        assert(hits <= 0x1_0000);
        assert((n as int) < 0x1_0000_0000);
        assert((hits as int) * (n as int) <= 0x1_0000 * 0x1_0000_0000) by (nonlinear_arith)
            requires 0 <= hits <= 0x1_0000, 0 <= (n as int) <= 0x1_0000_0000;
    }
    let est: u128 = hits as u128 * n as u128 / (SAMPLE_BLOCKS * BW) as u128;
    if est >= n as u128 { n } else { est as usize }
}

// =========================================================================================== accumulators of row lists

pub open spec fn hing(p: GPlan, g: int, x: u32) -> bool {
    good(p, rt(x)) && gidx(p, rt(x)) == g
}

pub open spec fn hcnt(p: GPlan, s: Seq<u32>, g: int) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { hcnt(p, s.drop_last(), g) + if hing(p, g, s.last()) { 1int } else { 0int } }
}

/// The sum of the aligned arguments of aggregate `j` over the rows of `s` in group `g`.
pub open spec fn hsum(p: GPlan, s: Seq<u32>, g: int, j: int) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        hsum(p, s.drop_last(), g, j) + if hing(p, g, s.last()) { aadd(p, j, rt(s.last())) } else { 0int }
    }
}

/// The largest argument scale of aggregate `j` over the rows of `s` in group `g` (0 for none).
pub open spec fn hmsc(p: GPlan, s: Seq<u32>, g: int, j: int) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        let m = hmsc(p, s.drop_last(), g, j);
        if hing(p, g, s.last()) && asc(p, j, rt(s.last())) > m { asc(p, j, rt(s.last())) } else { m }
    }
}

/// The accumulators of the rows `s`: per group its count and a representative row of `s`, per group and aggregate
/// the sum and the largest scale.
pub open spec fn hacc_ok(p: GPlan, s: Seq<u32>, cnt: Seq<i64>, rep: Seq<u32>, sum: Seq<i128>, msc: Seq<u32>) -> bool {
    &&& cnt.len() == p.space
    &&& rep.len() == p.space
    &&& sum.len() == p.space * p.na
    &&& msc.len() == p.space * p.na
    &&& forall|g: int| 0 <= g < p.space ==> #[trigger] cnt[g] as int == hcnt(p, s, g)
    &&& forall|g: int| 0 <= g < p.space && cnt[g] > 0 ==> s.contains(#[trigger] rep[g]) && hing(p, g, rep[g])
    &&& forall|g: int, j: int| #![trigger sum[cix(g, j, p.na as int)]] #![trigger msc[cix(g, j, p.na as int)]] 0 <= g < p.space && 0 <= j < p.na ==>
            sum[cix(g, j, p.na as int)] as int == hsum(p, s, g, j)
            && msc[cix(g, j, p.na as int)] as int == hmsc(p, s, g, j)
}

pub open spec fn hgood(p: GPlan, s: Seq<u32>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> #[trigger] good(p, rt(s[i]))
}

pub proof fn lemma_hcnt_bound(p: GPlan, s: Seq<u32>, g: int)
    ensures 0 <= hcnt(p, s, g) <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_hcnt_bound(p, s.drop_last(), g);
    }
}

pub proof fn lemma_hmsc_nonneg(p: GPlan, s: Seq<u32>, g: int, j: int)
    ensures 0 <= hmsc(p, s, g, j),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_hmsc_nonneg(p, s.drop_last(), g, j);
    }
}

pub proof fn lemma_hpush(p: GPlan, s: Seq<u32>, x: u32, g: int, j: int)
    ensures
        hcnt(p, s.push(x), g) == hcnt(p, s, g) + if hing(p, g, x) { 1int } else { 0int },
        hsum(p, s.push(x), g, j) == hsum(p, s, g, j) + if hing(p, g, x) { aadd(p, j, rt(x)) } else { 0int },
        hmsc(p, s.push(x), g, j) == if hing(p, g, x) && asc(p, j, rt(x)) > hmsc(p, s, g, j) { asc(p, j, rt(x)) } else { hmsc(p, s, g, j) },
{
    assert(s.push(x).drop_last() =~= s);
    assert(s.push(x).last() == x);
}

pub proof fn lemma_hmerge(p: GPlan, a: Seq<u32>, b: Seq<u32>, g: int, j: int)
    ensures
        hcnt(p, a + b, g) == hcnt(p, a, g) + hcnt(p, b, g),
        hsum(p, a + b, g, j) == hsum(p, a, g, j) + hsum(p, b, g, j),
        hmsc(p, a + b, g, j) == if hmsc(p, a, g, j) >= hmsc(p, b, g, j) { hmsc(p, a, g, j) } else { hmsc(p, b, g, j) },
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        lemma_hmsc_nonneg(p, a, g, j);
    } else {
        let d = b.drop_last();
        let x = b.last();
        assert(a + b =~= (a + d).push(x));
        assert(b =~= d.push(x));
        lemma_hmerge(p, a, d, g, j);
        lemma_hpush(p, a + d, x, g, j);
        lemma_hpush(p, d, x, g, j);
        lemma_hmsc_nonneg(p, a, g, j);
        lemma_hmsc_nonneg(p, d, g, j);
    }
}

pub proof fn lemma_hacc_empty(p: GPlan, cnt: Seq<i64>, rep: Seq<u32>, sum: Seq<i128>, msc: Seq<u32>)
    requires
        plan_wf(p),
        cnt == Seq::new(p.space as nat, |_i: int| 0i64),
        rep.len() == p.space,
        sum == Seq::new((p.space * p.na) as nat, |_i: int| 0i128),
        msc == Seq::new((p.space * p.na) as nat, |_i: int| 0u32),
    ensures hacc_ok(p, Seq::<u32>::empty(), cnt, rep, sum, msc),
{
    assert forall|g: int, j: int| 0 <= g < p.space && 0 <= j < p.na implies
        #[trigger] sum[cix(g, j, p.na as int)] as int == hsum(p, Seq::<u32>::empty(), g, j)
        && msc[cix(g, j, p.na as int)] as int == hmsc(p, Seq::<u32>::empty(), g, j) by {
        lemma_grid(g, j, p.na as int, p.space as int);
    }
}

pub proof fn lemma_hcnt_pos(p: GPlan, s: Seq<u32>, g: int, q: int)
    requires 0 <= q < s.len(), hing(p, g, s[q]),
    ensures hcnt(p, s, g) >= 1,
    decreases s.len(),
{
    let d = s.drop_last();
    if q < s.len() - 1 {
        assert(d[q] == s[q]);
        lemma_hcnt_pos(p, d, g, q);
    } else {
        lemma_hcnt_bound(p, d, g);
    }
}

// =========================================================================================== accumulation

pub proof fn lemma_hcol_noop(p: GPlan, s: Seq<u32>, g: int, j: int)
    requires p.ops@[j] < 2,
    ensures hsum(p, s, g, j) == 0, hmsc(p, s, g, j) == 0,
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_hcol_noop(p, s.drop_last(), g, j);
    }
}

/// What the block evaluation gives for the selected rows `bl` of a block: each row good, its dense group, and
/// every summed argument aligned with its scale.
pub open spec fn blk_rows(p: GPlan, bl: Seq<u32>, gix: Seq<usize>, bv: Seq<i128>, bs: Seq<u32>) -> bool {
    &&& bl.len() <= BW
    &&& gix.len() == BW
    &&& bv.len() == p.na * BW
    &&& bs.len() == p.na * BW
    &&& forall|i: int| 0 <= i < bl.len() ==> (#[trigger] gix[i]) < p.space && hing(p, gix[i] as int, bl[i])
    &&& forall|i: int, j: int| 0 <= i < bl.len() && 0 <= j < p.na && p.ops@[j] >= 2 ==>
            #[trigger] bv[j * BW + i] as int == al(p, j, rt(bl[i])) && bs[j * BW + i] as int == asc(p, j, rt(bl[i]))
}

pub open spec fn blk_hing(p: GPlan, bl: Seq<u32>, gix: Seq<usize>) -> bool {
    &&& bl.len() <= BW
    &&& gix.len() == BW
    &&& forall|i: int| 0 <= i < bl.len() ==> (#[trigger] gix[i]) < p.space && hing(p, gix[i] as int, bl[i])
}

proof fn lemma_blk_rows(p: GPlan, iv: Seq<Vec<u32>>, c: int, bl: Seq<u32>, gix: Seq<usize>, bv: Seq<i128>, bs: Seq<u32>)
    requires
        plan_wf(p),
        iv.len() == 1,
        0 <= c <= BW,
        c <= iv[0]@.len(),
        bl == iv[0]@.subrange(0, c),
        gix.len() == BW,
        bv.len() == p.na * BW,
        bs.len() == p.na * BW,
        blk_good(p, iv, 0, c, gix),
        forall|i2: int, j: int| 0 <= i2 < c && 0 <= j < p.na && p.ops@[j] != 0 ==> #[trigger] vok(p, iv, 0, bv, bs, i2, j),
    ensures blk_rows(p, bl, gix, bv, bs),
{
    assert forall|i: int| 0 <= i < c implies ids_tuple(iv, 0 + i) == rt(#[trigger] bl[i]) by {
        assert(ids_tuple(iv, 0 + i) =~= rt(bl[i]));
    }
    assert forall|i: int| 0 <= i < bl.len() implies (#[trigger] gix[i]) < p.space && hing(p, gix[i] as int, bl[i]) by {
        assert(ids_tuple(iv, 0 + i) == rt(bl[i]));
    }
    assert forall|i: int, j: int| 0 <= i < bl.len() && 0 <= j < p.na && p.ops@[j] >= 2 implies
        #[trigger] bv[j * BW + i] as int == al(p, j, rt(bl[i])) && bs[j * BW + i] as int == asc(p, j, rt(bl[i])) by {
        assert(vok(p, iv, 0, bv, bs, i, j));
        assert(ids_tuple(iv, 0 + i) == rt(bl[i]));
    }
}

#[verifier::loop_isolation(false)]
#[verifier::spinoff_prover]
pub fn acc_counts(p: &GPlan, gix: &Vec<usize>, xs: &Vec<u32>, c: usize, cnt: &mut Vec<i64>, rep: &mut Vec<u32>,
    Ghost(cur): Ghost<Seq<u32>>, Ghost(bl): Ghost<Seq<u32>>)
    requires
        plan_wf(*p),
        blk_hing(*p, bl, gix@),
        bl.len() == c,
        c <= xs@.len(),
        bl == xs@.subrange(0, c as int),
        cur.len() + c < 0x1_0000_0000,
        old(cnt)@.len() == p.space,
        old(rep)@.len() == p.space,
        forall|g: int| 0 <= g < p.space ==> #[trigger] old(cnt)@[g] as int == hcnt(*p, cur, g),
        forall|g: int| 0 <= g < p.space && old(cnt)@[g] > 0 ==> cur.contains(#[trigger] old(rep)@[g]) && hing(*p, g, old(rep)@[g]),
    ensures
        final(cnt)@.len() == p.space,
        final(rep)@.len() == p.space,
        forall|g: int| 0 <= g < p.space ==> #[trigger] final(cnt)@[g] as int == hcnt(*p, cur + bl, g),
        forall|g: int| 0 <= g < p.space && final(cnt)@[g] > 0 ==> (cur + bl).contains(#[trigger] final(rep)@[g])
            && hing(*p, g, final(rep)@[g]),
    no_unwind
{
    let mut i: usize = 0;
    while i < c
        invariant
            plan_wf(*p),
            blk_hing(*p, bl, gix@),
            bl.len() == c,
            c <= xs@.len(),
            bl == xs@.subrange(0, c as int),
            cur.len() + c < 0x1_0000_0000,
            i <= c,
            cnt@.len() == p.space,
            rep@.len() == p.space,
            forall|g: int| 0 <= g < p.space ==> #[trigger] cnt@[g] as int == hcnt(*p, cur + bl.take(i as int), g),
            forall|g: int| 0 <= g < p.space && cnt@[g] > 0 ==> (cur + bl.take(i as int)).contains(#[trigger] rep@[g])
                && hing(*p, g, rep@[g]),
        decreases c - i,
    {
        let g = gix[i];
        let x = xs[i];
        let ghost s = cur + bl.take(i as int);
        let ghost s2 = cur + bl.take(i + 1);
        let ghost c0 = cnt@;
        let ghost r0 = rep@;
        proof {
            assert(x == bl[i as int]);
            assert(s.push(x) =~= s2);
            assert(hing(*p, g as int, x));
            lemma_hcnt_bound(*p, s, g as int);
            assert(s.len() == cur.len() + i);
        }
        let cg = cnt[g];
        if cg == 0 {
            rep[g] = x;
        }
        cnt[g] = cg + 1;
        proof {
            assert forall|g2: int| 0 <= g2 < p.space implies #[trigger] cnt@[g2] as int == hcnt(*p, s2, g2) by {
                lemma_hpush(*p, s, x, g2, 0);
                lemma_digs_ok(*p, rt(x));
                assert(hing(*p, g2, x) == (g2 == g));
            }
            assert forall|g2: int| 0 <= g2 < p.space && cnt@[g2] > 0 implies s2.contains(#[trigger] rep@[g2]) && hing(*p, g2, rep@[g2]) by {
                if g2 != g || cg != 0 {
                    assert(c0[g2] > 0);
                    let q = choose|q: int| 0 <= q < s.len() && s[q] == r0[g2];
                    assert(s2[q] == s[q]);
                } else {
                    assert(s2[s.len() as int] == x);
                }
            }
        }
        i = i + 1;
    }
    proof {
        assert(bl.take(c as int) =~= bl);
    }
}

pub open spec fn col_ok(p: GPlan, j: int, s: Seq<u32>, sum: Seq<i128>, msc: Seq<u32>) -> bool {
    forall|g: int| #![trigger sum[cix(g, j, p.na as int)]] #![trigger msc[cix(g, j, p.na as int)]] 0 <= g < p.space ==> sum[cix(g, j, p.na as int)] as int == hsum(p, s, g, j)
        && msc[cix(g, j, p.na as int)] as int == hmsc(p, s, g, j)
}

pub proof fn lemma_col_at(p: GPlan, j: int, s: Seq<u32>, sum: Seq<i128>, msc: Seq<u32>, g: int)
    requires col_ok(p, j, s, sum, msc), 0 <= g < p.space,
    ensures sum[cix(g, j, p.na as int)] as int == hsum(p, s, g, j), msc[cix(g, j, p.na as int)] as int == hmsc(p, s, g, j),
{
}

pub open spec fn col_frame(p: GPlan, j: int, s1: Seq<i128>, s2: Seq<i128>, m1: Seq<u32>, m2: Seq<u32>) -> bool {
    forall|g: int, j2: int| #![trigger s2[cix(g, j2, p.na as int)]] #![trigger m2[cix(g, j2, p.na as int)]] 0 <= g < p.space && 0 <= j2 < p.na && j2 != j ==>
        s2[cix(g, j2, p.na as int)] == s1[cix(g, j2, p.na as int)]
        && m2[cix(g, j2, p.na as int)] == m1[cix(g, j2, p.na as int)]
}

pub proof fn lemma_frame_at(p: GPlan, j: int, s1: Seq<i128>, s2: Seq<i128>, m1: Seq<u32>, m2: Seq<u32>, g: int, j2: int)
    requires col_frame(p, j, s1, s2, m1, m2), 0 <= g < p.space, 0 <= j2 < p.na, j2 != j,
    ensures s2[cix(g, j2, p.na as int)] == s1[cix(g, j2, p.na as int)], m2[cix(g, j2, p.na as int)] == m1[cix(g, j2, p.na as int)],
{
}

/// The sums and largest scales of aggregate `j` (a sum) over the block's selected rows `bl`, added to those of
/// `cur`; the other aggregates' cells are untouched (`false`: a sum outside `i128`).
#[verifier::spinoff_prover]
fn acc_col(p: &GPlan, j: usize, gix: &Vec<usize>, bv: &Vec<i128>, bs: &Vec<u32>, c: usize, sum: &mut Vec<i128>,
    msc: &mut Vec<u32>, Ghost(cur): Ghost<Seq<u32>>, Ghost(bl): Ghost<Seq<u32>>) -> (ok: bool)
    requires
        plan_wf(*p),
        j < p.na,
        p.ops@[j as int] >= 2,
        blk_rows(*p, bl, gix@, bv@, bs@),
        bl.len() == c,
        old(sum)@.len() == p.space * p.na,
        old(msc)@.len() == p.space * p.na,
        col_ok(*p, j as int, cur, old(sum)@, old(msc)@),
    ensures
        final(sum)@.len() == p.space * p.na,
        final(msc)@.len() == p.space * p.na,
        ok ==> col_ok(*p, j as int, cur + bl, final(sum)@, final(msc)@),
        col_frame(*p, j as int, old(sum)@, final(sum)@, old(msc)@, final(msc)@),
    no_unwind
{
    let na = p.na;
    let ghost s0 = sum@;
    let ghost m0 = msc@;
    proof {
        assert(p.space * na <= 0x1000_0000) by (nonlinear_arith) requires p.space * (na + 1) <= 0x1000_0000, p.space >= 1, na >= 0;
        assert(na * BW < 0x1000_0000) by (nonlinear_arith) requires na < 0x1000;
    }
    let base = j * BW;
    proof {
        assert(j * BW + BW <= na * BW) by (nonlinear_arith) requires j < na;
        assert(cur + bl.take(0) =~= cur);
    }
    let mut i: usize = 0;
    while i < c
        invariant
            plan_wf(*p),
            na == p.na,
            j < na,
            p.ops@[j as int] >= 2,
            base == j * BW,
            base + BW <= na * BW,
            p.space * na <= 0x1000_0000,
            blk_rows(*p, bl, gix@, bv@, bs@),
            bl.len() == c,
            i <= c,
            sum@.len() == p.space * p.na,
            msc@.len() == p.space * p.na,
            forall|g: int| #![trigger sum@[cix(g, j as int, na as int)]] #![trigger msc@[cix(g, j as int, na as int)]] 0 <= g < p.space ==> sum@[cix(g, j as int, na as int)] as int == hsum(*p, cur + bl.take(i as int), g, j as int)
                && msc@[cix(g, j as int, na as int)] as int == hmsc(*p, cur + bl.take(i as int), g, j as int),
            forall|g: int, j2: int| #![trigger sum@[cix(g, j2, na as int)]] #![trigger msc@[cix(g, j2, na as int)]] 0 <= g < p.space && 0 <= j2 < na && j2 != j ==>
                sum@[cix(g, j2, na as int)] == s0[cix(g, j2, na as int)]
                && msc@[cix(g, j2, na as int)] == m0[cix(g, j2, na as int)],
            s0 == old(sum)@,
            m0 == old(msc)@,
        decreases c - i,
    {
        let g = gix[i];
        let ghost x = bl[i as int];
        let ghost s = cur + bl.take(i as int);
        let ghost s2 = cur + bl.take(i + 1);
        proof {
            assert(s.push(x) =~= s2);
            assert(hing(*p, g as int, x));
            lemma_grid(g as int, j as int, na as int, p.space as int);
            assert(bv@[j * BW + i] as int == al(*p, j as int, rt(x)));
        }
        let y = g * na + j;
        let v = bv[base + i];
        let sc = bs[base + i];
        let ns = match add_ck(sum[y], v) {
            Some(z) => z,
            None => {
                proof {
                    assert(col_frame(*p, j as int, old(sum)@, sum@, old(msc)@, msc@)) by {
                        assert forall|g2: int, j2: int| 0 <= g2 < p.space && 0 <= j2 < p.na && j2 != j implies
                            #[trigger] sum@[cix(g2, j2, p.na as int)] == old(sum)@[cix(g2, j2, p.na as int)]
                            && msc@[cix(g2, j2, p.na as int)] == old(msc)@[cix(g2, j2, p.na as int)] by {
                            assert(sum@[cix(g2, j2, na as int)] == s0[cix(g2, j2, na as int)]);
                            assert(msc@[cix(g2, j2, na as int)] == m0[cix(g2, j2, na as int)]);
                        }
                    }
                }
                return false;
            },
        };
        let ghost sb = sum@;
        let ghost mb = msc@;
        sum[y] = ns;
        if sc > msc[y] {
            msc[y] = sc;
        }
        proof {
            assert forall|g2: int| #![trigger sum@[cix(g2, j as int, na as int)]] #![trigger msc@[cix(g2, j as int, na as int)]] 0 <= g2 < p.space implies sum@[cix(g2, j as int, na as int)] as int == hsum(*p, s2, g2, j as int)
                && msc@[cix(g2, j as int, na as int)] as int == hmsc(*p, s2, g2, j as int) by {
                lemma_hpush(*p, s, x, g2, j as int);
                lemma_digs_ok(*p, rt(x));
                assert(hing(*p, g2, x) == (g2 == g));
                lemma_grid(g2, j as int, na as int, p.space as int);
                if g2 != g {
                    if cix(g2, j as int, na as int) == y {
                        crate::agent::aggregation::general_group_by::lemma_grid_inj(g2, j as int, g as int, j as int, na as int);
                    }
                    assert(sum@[cix(g2, j as int, na as int)] == sb[cix(g2, j as int, na as int)]);
                } else {
                    assert(cix(g2, j as int, na as int) == y);
                    lemma_hmsc_nonneg(*p, s, g2, j as int);
                }
            }
            assert forall|g2: int, j2: int| 0 <= g2 < p.space && 0 <= j2 < na && j2 != j implies
                #[trigger] sum@[cix(g2, j2, na as int)] == s0[cix(g2, j2, na as int)]
                && msc@[cix(g2, j2, na as int)] == m0[cix(g2, j2, na as int)] by {
                lemma_grid(g2, j2, na as int, p.space as int);
                if cix(g2, j2, na as int) == y {
                    crate::agent::aggregation::general_group_by::lemma_grid_inj(g2, j2, g as int, j as int, na as int);
                }
                assert(sum@[cix(g2, j2, na as int)] == sb[cix(g2, j2, na as int)]);
            }
        }
        i = i + 1;
    }
    proof {
        assert(bl.take(c as int) =~= bl);
        assert(na == p.na);
        assert(col_frame(*p, j as int, old(sum)@, sum@, old(msc)@, msc@)) by {
            assert forall|g: int, j2: int| 0 <= g < p.space && 0 <= j2 < p.na && j2 != j implies
                #[trigger] sum@[cix(g, j2, p.na as int)] == old(sum)@[cix(g, j2, p.na as int)]
                && msc@[cix(g, j2, p.na as int)] == old(msc)@[cix(g, j2, p.na as int)] by {
                assert(sum@[cix(g, j2, na as int)] == s0[cix(g, j2, na as int)]);
                assert(msc@[cix(g, j2, na as int)] == m0[cix(g, j2, na as int)]);
            }
        }
        assert(col_ok(*p, j as int, cur + bl, sum@, msc@)) by {
            assert forall|g: int| 0 <= g < p.space implies #[trigger] sum@[cix(g, j as int, p.na as int)] as int == hsum(*p, cur + bl, g, j as int)
                && msc@[cix(g, j as int, p.na as int)] as int == hmsc(*p, cur + bl, g, j as int) by {
                assert(sum@[cix(g, j as int, na as int)] as int == hsum(*p, cur + bl.take(c as int), g, j as int));
                assert(msc@[cix(g, j as int, na as int)] as int == hmsc(*p, cur + bl.take(c as int), g, j as int));
            }
        }
    }
    true
}

/// The block's selected rows accumulated: counts, then one pass per summed aggregate.
#[verifier::spinoff_prover]
fn acc_block(p: &GPlan, gix: &Vec<usize>, xs: &Vec<u32>, bv: &Vec<i128>, bs: &Vec<u32>, c: usize, cnt: &mut Vec<i64>,
    rep: &mut Vec<u32>, sum: &mut Vec<i128>, msc: &mut Vec<u32>, Ghost(cur): Ghost<Seq<u32>>, Ghost(bl): Ghost<Seq<u32>>) -> (ok: bool)
    requires
        plan_wf(*p),
        blk_rows(*p, bl, gix@, bv@, bs@),
        bl.len() == c,
        c <= xs@.len(),
        bl == xs@.subrange(0, c as int),
        cur.len() + c < 0x1_0000_0000,
        hacc_ok(*p, cur, old(cnt)@, old(rep)@, old(sum)@, old(msc)@),
    ensures
        final(cnt)@.len() == p.space,
        final(rep)@.len() == p.space,
        final(sum)@.len() == p.space * p.na,
        final(msc)@.len() == p.space * p.na,
        ok ==> hacc_ok(*p, cur + bl, final(cnt)@, final(rep)@, final(sum)@, final(msc)@),
    no_unwind
{
    acc_counts(p, gix, xs, c, cnt, rep, Ghost(cur), Ghost(bl));
    let na = p.na;
    let mut j: usize = 0;
    while j < na
        invariant
            plan_wf(*p),
            na == p.na,
            blk_rows(*p, bl, gix@, bv@, bs@),
            bl.len() == c,
            j <= na,
            cnt@.len() == p.space,
            rep@.len() == p.space,
            forall|g: int| 0 <= g < p.space ==> #[trigger] cnt@[g] as int == hcnt(*p, cur + bl, g),
            forall|g: int| 0 <= g < p.space && cnt@[g] > 0 ==> (cur + bl).contains(#[trigger] rep@[g]) && hing(*p, g, rep@[g]),
            sum@.len() == p.space * p.na,
            msc@.len() == p.space * p.na,
            forall|g: int, j2: int| #![trigger sum@[cix(g, j2, p.na as int)]] #![trigger msc@[cix(g, j2, p.na as int)]] 0 <= g < p.space && 0 <= j2 < j ==>
                sum@[cix(g, j2, p.na as int)] as int == hsum(*p, cur + bl, g, j2)
                && msc@[cix(g, j2, p.na as int)] as int == hmsc(*p, cur + bl, g, j2),
            forall|g: int, j2: int| #![trigger sum@[cix(g, j2, p.na as int)]] #![trigger msc@[cix(g, j2, p.na as int)]] 0 <= g < p.space && j <= j2 < p.na ==>
                sum@[cix(g, j2, p.na as int)] as int == hsum(*p, cur, g, j2)
                && msc@[cix(g, j2, p.na as int)] as int == hmsc(*p, cur, g, j2),
        decreases na - j,
    {
        if p.ops[j] >= 2 {
            let ghost sb = sum@;
            let ghost mb = msc@;
            proof {
                assert(col_ok(*p, j as int, cur, sum@, msc@)) by {
                    assert forall|g: int| 0 <= g < p.space implies #[trigger] sum@[cix(g, j as int, p.na as int)] as int == hsum(*p, cur, g, j as int)
                        && msc@[cix(g, j as int, p.na as int)] as int == hmsc(*p, cur, g, j as int) by {
                    }
                }
            }
            if !acc_col(p, j, gix, bv, bs, c, sum, msc, Ghost(cur), Ghost(bl)) {
                return false;
            }
            proof {
                assert(col_frame(*p, j as int, sb, sum@, mb, msc@));
                assert(col_ok(*p, j as int, cur + bl, sum@, msc@));
                assert forall|g: int, j2: int| 0 <= g < p.space && 0 <= j2 < j + 1 implies
                    #[trigger] sum@[cix(g, j2, p.na as int)] as int == hsum(*p, cur + bl, g, j2)
                    && msc@[cix(g, j2, p.na as int)] as int == hmsc(*p, cur + bl, g, j2) by {
                    if j2 < j {
                        lemma_frame_at(*p, j as int, sb, sum@, mb, msc@, g, j2);
                        assert(sb[cix(g, j2, p.na as int)] as int == hsum(*p, cur + bl, g, j2));
                        assert(mb[cix(g, j2, p.na as int)] as int == hmsc(*p, cur + bl, g, j2));
                    } else {
                        assert(j2 == j);
                        lemma_col_at(*p, j as int, cur + bl, sum@, msc@, g);
                    }
                }
                assert forall|g: int, j2: int| 0 <= g < p.space && j + 1 <= j2 < p.na implies
                    #[trigger] sum@[cix(g, j2, p.na as int)] as int == hsum(*p, cur, g, j2)
                    && msc@[cix(g, j2, p.na as int)] as int == hmsc(*p, cur, g, j2) by {
                    lemma_frame_at(*p, j as int, sb, sum@, mb, msc@, g, j2);
                    assert(sb[cix(g, j2, p.na as int)] as int == hsum(*p, cur, g, j2));
                    assert(mb[cix(g, j2, p.na as int)] as int == hmsc(*p, cur, g, j2));
                }
            }
        } else {
            proof {
                assert forall|g: int| 0 <= g < p.space implies hsum(*p, cur + bl, g, j as int) == hsum(*p, cur, g, j as int)
                    && hmsc(*p, cur + bl, g, j as int) == hmsc(*p, cur, g, j as int) by {
                    lemma_hmerge(*p, cur, bl, g, j as int);
                    lemma_hcol_noop(*p, bl, g, j as int);
                    lemma_hmsc_nonneg(*p, cur, g, j as int);
                }
                assert forall|g: int, j2: int| 0 <= g < p.space && 0 <= j2 < j + 1 implies
                    #[trigger] sum@[cix(g, j2, p.na as int)] as int == hsum(*p, cur + bl, g, j2)
                    && msc@[cix(g, j2, p.na as int)] as int == hmsc(*p, cur + bl, g, j2) by {
                    if j2 == j {
                        assert(sum@[cix(g, j as int, p.na as int)] as int == hsum(*p, cur, g, j as int));
                        assert(msc@[cix(g, j as int, p.na as int)] as int == hmsc(*p, cur, g, j as int));
                        assert(hsum(*p, cur + bl, g, j as int) == hsum(*p, cur, g, j as int));
                        assert(hmsc(*p, cur + bl, g, j as int) == hmsc(*p, cur, g, j as int));
                    }
                }
            }
        }
        j = j + 1;
    }
    true
}


// ------------------------------------------------------------------------------------------- the i64 fast path



pub open spec fn arg_ne(a: AExpr) -> NExpr {
    match a {
        AExpr::N(ne, ty) => ne,
        _ => NExpr::Const(0),
    }
}

/// Aggregate `j` needs no alignment: COUNT(*), or a plain argument whose values are its accumulation's integers.
pub open spec fn afast(p: GPlan, j: int) -> bool {
    p.ops@[j] == 0 || match p.args@[j] {
        AExpr::N(ne, ty) => p.ops@[j] == 1 || (p.ops@[j] == 2 && ty == NTy::Int)
            || (p.ops@[j] == 3 && ty == NTy::Num(p.sc@[j])),
        _ => false,
    }
}

/// Every aggregate is `afast`, no projection check, and every argument's `i64` block evaluation fits `sw` slots.
pub open spec fn plan_fast(p: GPlan, sw: int) -> bool {
    &&& p.checks@.len() == 0
    &&& forall|j: int| 0 <= j < p.na ==> #[trigger] afast(p, j)
    &&& forall|j: int| 0 <= j < p.na && p.ops@[j] != 0 ==> crate::agent::expressions::bounded_block_evaluation::nx_span(arg_ne(#[trigger] p.args@[j])) <= sw
}

/// The largest scale of aggregate `j`'s values (constant on the fast path).
pub open spec fn ascale(p: GPlan, j: int) -> int {
    if p.ops@[j] == 3 { p.sc@[j] as int } else { 0 }
}

/// The selected rows `bl`: good, their dense groups in `gix`, every summed argument in `bv` (one row of `BW` per
/// aggregate) with the aggregate's constant scale.
pub open spec fn blk_rows64(p: GPlan, bl: Seq<u32>, gix: Seq<usize>, bv: Seq<i64>) -> bool {
    &&& blk_hing(p, bl, gix)
    &&& bv.len() >= p.na * BW
    &&& forall|i: int, j: int| 0 <= i < bl.len() && 0 <= j < p.na && p.ops@[j] >= 2 ==>
            #[trigger] bv[j * BW + i] as int == al(p, j, rt(bl[i])) && asc(p, j, rt(bl[i])) == ascale(p, j)
}

/// The `i64` stack need of the fast path (`None`: some aggregate is not `afast`, a projection check, or a deep tree).
pub fn fast_span(p: &GPlan) -> (r: Option<usize>)
    requires plan_wf(*p),
    ensures r matches Some(sw) ==> plan_fast(*p, sw as int) && sw <= crate::agent::aggregation::dense::dense_group_by::SPAN_CAP,
{
    if p.checks.len() != 0 {
        return None;
    }
    let na = p.na;
    let mut sw: usize = 0;
    let mut j: usize = 0;
    while j < na
        invariant
            plan_wf(*p),
            na == p.na,
            p.checks@.len() == 0,
            j <= na,
            sw <= crate::agent::aggregation::dense::dense_group_by::SPAN_CAP,
            forall|q: int| 0 <= q < j ==> #[trigger] afast(*p, q),
            forall|q: int| 0 <= q < j && p.ops@[q] != 0 ==> crate::agent::expressions::bounded_block_evaluation::nx_span(arg_ne(#[trigger] p.args@[q])) <= sw,
        decreases na - j,
    {
        let op = p.ops[j];
        if op != 0 {
            match &p.args[j] {
                AExpr::N(ne, ty) => {
                    let okty = match ty {
                        NTy::Int => op == 1 || op == 2,
                        NTy::Num(s) => op == 1 || (op == 3 && *s == p.sc[j]),
                    };
                    if !okty {
                        return None;
                    }
                    let sp = crate::agent::aggregation::dense::dense_group_by::span_of(ne);
                    if sp >= crate::agent::aggregation::dense::dense_group_by::SPAN_CAP {
                        return None;
                    }
                    if sp > sw {
                        sw = sp;
                    }
                },
                _ => { return None; },
            }
        }
        j = j + 1;
    }
    Some(sw)
}

/// Keys and summed arguments of the block's selected rows `bl = wrap[0][0 .. c]`: the dense groups by
/// `computed_key_group_by::blk_keys`, each argument `j` column-wise in `i64` (`dense_group_by::blk_eval`) straight into its row
/// `bv[j * BW ..]` (the evaluation's intermediate slots lie above it; `sw` slots of room after the last row)
/// (`false`: a key out of range or an argument without a value).
#[verifier::spinoff_prover]
pub fn fast_eval(p: &GPlan, wrap: &Vec<Vec<u32>>, sl: usize, c: usize, stk: &mut Vec<i128>, gix: &mut Vec<usize>,
    sw: usize, bv: &mut Vec<i64>, Ghost(bl): Ghost<Seq<u32>>) -> (ok: bool)
    requires
        plan_wf(*p),
        plan_fast(*p, sw as int),
        wrap@.len() == 1,
        wrap@[0]@.len() == sl,
        c <= BW,
        c <= sl,
        bl == wrap@[0]@.subrange(0, c as int),
        forall|i: int| 0 <= i < c ==> #[trigger] bl[i] != NULL_ID,
        old(stk)@.len() == p.span * BW,
        old(gix)@.len() == BW,
        old(bv)@.len() == p.na * BW + sw,
    ensures
        final(stk)@.len() == old(stk)@.len(),
        final(gix)@.len() == BW,
        final(bv)@.len() == old(bv)@.len(),
        ok ==> blk_rows64(*p, bl, final(gix)@, final(bv)@),
        ok ==> forall|i: int, j: int| 0 <= i < c && 0 <= j < p.na && p.ops@[j] == 1 ==>
            #[trigger] final(bv)@[j * BW + i] as int == ax_spec(p.args@[j], rt(#[trigger] bl[i]))->Some_0.0,
    no_unwind
{
    let ghost iv = wrap@;
    proof {
        assert(ids_len_ok(iv, sl as int));
        assert forall|i: int| 0 <= i < c implies ids_tuple(iv, 0 + i) == rt(#[trigger] bl[i])
            && crate::agent::aggregation::dense::dense_group_by::rtup(crate::agent::aggregation::dense::dense_group_by::idv(iv), 0 + i) == rt(bl[i]) by {
            assert(ids_tuple(iv, 0 + i) =~= rt(bl[i]));
            assert(crate::agent::aggregation::dense::dense_group_by::rtup(crate::agent::aggregation::dense::dense_group_by::idv(iv), 0 + i) =~= rt(bl[i]));
        }
        assert(crate::agent::aggregation::dense::dense_group_by::ids_ok(crate::agent::aggregation::dense::dense_group_by::idv(iv), sl as int));
    }
    if !blk_keys(p, wrap, sl, 0, c, stk, gix) {
        return false;
    }
    let na = p.na;
    let ghost blen = bv@.len();
    proof {
        assert(na * BW < 0x1000_0000) by (nonlinear_arith) requires na < 0x1000;
    }
    let mut j: usize = 0;
    while j < na
        invariant
            plan_wf(*p),
            na == p.na,
            na * BW < 0x1000_0000,
            plan_fast(*p, sw as int),
            iv == wrap@,
            iv.len() == 1,
            iv[0]@.len() == sl,
            c <= BW,
            c <= sl,
            bl == iv[0]@.subrange(0, c as int),
            crate::agent::aggregation::dense::dense_group_by::ids_ok(crate::agent::aggregation::dense::dense_group_by::idv(iv), sl as int),
            forall|i: int| 0 <= i < c ==> crate::agent::aggregation::dense::dense_group_by::rtup(crate::agent::aggregation::dense::dense_group_by::idv(iv), 0 + i) == rt(#[trigger] bl[i]),
            blen == p.na * BW + sw,
            blen == old(bv)@.len(),
            bv@.len() == blen,
            stk@.len() == old(stk)@.len(),
            gix@.len() == BW,
            j <= na,
            forall|i: int, q: int| 0 <= i < c && 0 <= q < j && p.ops@[q] != 0 ==> #[trigger] ax_spec(p.args@[q], rt(bl[i])) is Some,
            forall|i: int, q: int| 0 <= i < c && 0 <= q < j && p.ops@[q] >= 2 ==>
                #[trigger] bv@[q * BW + i] as int == al(*p, q, rt(bl[i])) && asc(*p, q, rt(bl[i])) == ascale(*p, q),
            forall|i: int, q: int| 0 <= i < c && 0 <= q < j && p.ops@[q] == 1 ==>
                #[trigger] bv@[q * BW + i] as int == ax_spec(p.args@[q], rt(#[trigger] bl[i]))->Some_0.0,
        decreases na - j,
    {
        if p.ops[j] != 0 {
            proof {
                assert(afast(*p, j as int));
            }
            match &p.args[j] {
                AExpr::N(ne, ty) => {
                    proof {
                        assert(crate::agent::expressions::bounded_block_evaluation::nx_span(arg_ne(p.args@[j as int])) <= sw);
                        assert(nx_wf(*ne));
                        crate::agent::expressions::bounded_block_evaluation::lemma_span_ge(*ne);
                        assert(j * BW + BW <= na * BW) by (nonlinear_arith) requires j < na;
                    }
                    let base = j * BW;
                    let ghost b0v = bv@;
                    if !crate::agent::expressions::bounded_block_evaluation::eval_rows(ne, &wrap[0], c, bv, base) {
                        return false;
                    }
                    proof {
                        assert forall|i: int| 0 <= i < c implies #[trigger] nx_spec(*ne, rt(bl[i])) == Some(bv@[base + i] as int) by {
                            assert(iv[0]@[i] == bl[i]);
                        }
                    }
                    proof {
                        assert forall|i2: int, q: int| 0 <= i2 < c && 0 <= q < j + 1 && p.ops@[q] != 0 implies
                            #[trigger] ax_spec(p.args@[q], rt(bl[i2])) is Some by {
                            if q == j {
                                assert(nx_spec(*ne, rt(bl[i2])) is Some);
                            }
                        }
                        assert forall|i2: int, q: int| 0 <= i2 < c && 0 <= q < j + 1 && p.ops@[q] >= 2 implies
                            #[trigger] bv@[q * BW + i2] as int == al(*p, q, rt(bl[i2])) && asc(*p, q, rt(bl[i2])) == ascale(*p, q) by {
                            if q < j {
                                assert(q * BW + BW <= j * BW) by (nonlinear_arith) requires q < j;
                                assert(bv@[q * BW + i2] == b0v[q * BW + i2]);
                            } else {
                                assert(nx_spec(*ne, rt(bl[i2])) == Some(bv@[base + i2] as int));
                                if p.ops@[q] == 3 {
                                    assert(*ty == NTy::Num(p.sc@[q]));
                                    assert(pow10(0) == 1) by (compute);
                                } else {
                                    assert(*ty == NTy::Int);
                                }
                            }
                        }
                        assert forall|i2: int, q: int| 0 <= i2 < c && 0 <= q < j + 1 && p.ops@[q] == 1 implies
                            #[trigger] bv@[q * BW + i2] as int == ax_spec(p.args@[q], rt(#[trigger] bl[i2]))->Some_0.0 by {
                            if q < j {
                                assert(q * BW + BW <= j * BW) by (nonlinear_arith) requires q < j;
                                assert(bv@[q * BW + i2] == b0v[q * BW + i2]);
                            } else {
                                assert(nx_spec(*ne, rt(bl[i2])) == Some(bv@[base + i2] as int));
                            }
                        }
                        assert(bv@.len() == blen);
                    }
                },
                _ => { return false; },
            }
        } else {
            proof {
                assert forall|i2: int, q: int| 0 <= i2 < c && 0 <= q < j + 1 && p.ops@[q] >= 2 implies
                    #[trigger] bv@[q * BW + i2] as int == al(*p, q, rt(bl[i2])) && asc(*p, q, rt(bl[i2])) == ascale(*p, q) by {
                    assert(q != j);
                }
                assert forall|i2: int, q: int| 0 <= i2 < c && 0 <= q < j + 1 && p.ops@[q] != 0 implies
                    #[trigger] ax_spec(p.args@[q], rt(bl[i2])) is Some by {
                    assert(q != j);
                }
                assert forall|i2: int, q: int| 0 <= i2 < c && 0 <= q < j + 1 && p.ops@[q] == 1 implies
                    #[trigger] bv@[q * BW + i2] as int == ax_spec(p.args@[q], rt(#[trigger] bl[i2]))->Some_0.0 by {
                    assert(q != j);
                }
            }
        }
        j = j + 1;
    }
    proof {
        assert forall|i: int| 0 <= i < bl.len() implies (#[trigger] gix@[i]) < p.space && hing(*p, gix@[i] as int, bl[i]) by {
            let t = rt(bl[i]);
            assert(ids_tuple(iv, 0 + i) == t);
            assert(keys_good(*p, t) && gix@[i] as int == gidx(*p, t));
            assert(nonull(t)) by {
                assert forall|k: int| 0 <= k < t.len() implies #[trigger] t[k] != NULL_ID by {
                    assert(k == 0);
                }
            }
            assert(checks_good(*p, t));
            assert(args_good(*p, t)) by {
                assert forall|q: int| 0 <= q < p.na && p.ops@[q] != 0 implies #[trigger] ax_spec(p.args@[q], t) is Some by {
                    assert(ax_spec(p.args@[q], rt(bl[i])) is Some);
                }
            }
        }
    }
    true
}

/// `acc_col` over `i64` values of the constant scale `ascale(p, j)`.
#[verifier::spinoff_prover]
fn acc_col64(p: &GPlan, j: usize, gix: &Vec<usize>, bv: &Vec<i64>, c: usize, sum: &mut Vec<i128>, msc: &mut Vec<u32>,
    Ghost(cur): Ghost<Seq<u32>>, Ghost(bl): Ghost<Seq<u32>>) -> (ok: bool)
    requires
        plan_wf(*p),
        j < p.na,
        p.ops@[j as int] >= 2,
        blk_rows64(*p, bl, gix@, bv@),
        bl.len() == c,
        old(sum)@.len() == p.space * p.na,
        old(msc)@.len() == p.space * p.na,
        col_ok(*p, j as int, cur, old(sum)@, old(msc)@),
    ensures
        final(sum)@.len() == p.space * p.na,
        final(msc)@.len() == p.space * p.na,
        ok ==> col_ok(*p, j as int, cur + bl, final(sum)@, final(msc)@),
        col_frame(*p, j as int, old(sum)@, final(sum)@, old(msc)@, final(msc)@),
    no_unwind
{
    let na = p.na;
    let ghost s0 = sum@;
    let ghost m0 = msc@;
    proof {
        assert(p.space * na <= 0x1000_0000) by (nonlinear_arith) requires p.space * (na + 1) <= 0x1000_0000, p.space >= 1, na >= 0;
        assert(na * BW < 0x1000_0000) by (nonlinear_arith) requires na < 0x1000;
    }
    let sc: u32 = if p.ops[j] == 3 { p.sc[j] } else { 0 };
    let base = j * BW;
    proof {
        assert(j * BW + BW <= na * BW) by (nonlinear_arith) requires j < na;
        assert(cur + bl.take(0) =~= cur);
        assert(sc as int == ascale(*p, j as int));
    }
    let mut i: usize = 0;
    while i < c
        invariant
            plan_wf(*p),
            na == p.na,
            j < na,
            p.ops@[j as int] >= 2,
            sc as int == ascale(*p, j as int),
            base == j * BW,
            base + BW <= na * BW,
            p.space * na <= 0x1000_0000,
            blk_rows64(*p, bl, gix@, bv@),
            bl.len() == c,
            i <= c,
            sum@.len() == p.space * p.na,
            msc@.len() == p.space * p.na,
            s0 == old(sum)@,
            m0 == old(msc)@,
            forall|g: int| #![trigger sum@[cix(g, j as int, na as int)]] #![trigger msc@[cix(g, j as int, na as int)]] 0 <= g < p.space ==> sum@[cix(g, j as int, na as int)] as int == hsum(*p, cur + bl.take(i as int), g, j as int)
                && msc@[cix(g, j as int, na as int)] as int == hmsc(*p, cur + bl.take(i as int), g, j as int),
            forall|g: int, j2: int| #![trigger sum@[cix(g, j2, na as int)]] #![trigger msc@[cix(g, j2, na as int)]] 0 <= g < p.space && 0 <= j2 < na && j2 != j ==>
                sum@[cix(g, j2, na as int)] == s0[cix(g, j2, na as int)]
                && msc@[cix(g, j2, na as int)] == m0[cix(g, j2, na as int)],
        decreases c - i,
    {
        let g = gix[i];
        let ghost x = bl[i as int];
        let ghost s = cur + bl.take(i as int);
        let ghost s2 = cur + bl.take(i + 1);
        proof {
            assert(s.push(x) =~= s2);
            assert(hing(*p, g as int, x));
            lemma_grid(g as int, j as int, na as int, p.space as int);
            assert(bv@[j * BW + i] as int == al(*p, j as int, rt(x)));
        }
        let y = g * na + j;
        let v = bv[base + i] as i128;
        let ns = match add_ck(sum[y], v) {
            Some(z) => z,
            None => {
                proof {
                    assert(col_frame(*p, j as int, old(sum)@, sum@, old(msc)@, msc@)) by {
                        assert forall|g2: int, j2: int| 0 <= g2 < p.space && 0 <= j2 < p.na && j2 != j implies
                            #[trigger] sum@[cix(g2, j2, p.na as int)] == old(sum)@[cix(g2, j2, p.na as int)]
                            && msc@[cix(g2, j2, p.na as int)] == old(msc)@[cix(g2, j2, p.na as int)] by {
                            assert(sum@[cix(g2, j2, na as int)] == s0[cix(g2, j2, na as int)]);
                            assert(msc@[cix(g2, j2, na as int)] == m0[cix(g2, j2, na as int)]);
                        }
                    }
                }
                return false;
            },
        };
        let ghost sb = sum@;
        let ghost mb = msc@;
        sum[y] = ns;
        if sc > msc[y] {
            msc[y] = sc;
        }
        proof {
            assert forall|g2: int| #![trigger sum@[cix(g2, j as int, na as int)]] #![trigger msc@[cix(g2, j as int, na as int)]] 0 <= g2 < p.space implies sum@[cix(g2, j as int, na as int)] as int == hsum(*p, s2, g2, j as int)
                && msc@[cix(g2, j as int, na as int)] as int == hmsc(*p, s2, g2, j as int) by {
                lemma_hpush(*p, s, x, g2, j as int);
                lemma_digs_ok(*p, rt(x));
                assert(hing(*p, g2, x) == (g2 == g));
                lemma_grid(g2, j as int, na as int, p.space as int);
                if g2 != g {
                    if cix(g2, j as int, na as int) == y {
                        crate::agent::aggregation::general_group_by::lemma_grid_inj(g2, j as int, g as int, j as int, na as int);
                    }
                    assert(sum@[cix(g2, j as int, na as int)] == sb[cix(g2, j as int, na as int)]);
                } else {
                    assert(cix(g2, j as int, na as int) == y);
                    assert(asc(*p, j as int, rt(x)) == sc as int);
                    lemma_hmsc_nonneg(*p, s, g2, j as int);
                }
            }
            assert forall|g2: int, j2: int| 0 <= g2 < p.space && 0 <= j2 < na && j2 != j implies
                #[trigger] sum@[cix(g2, j2, na as int)] == s0[cix(g2, j2, na as int)]
                && msc@[cix(g2, j2, na as int)] == m0[cix(g2, j2, na as int)] by {
                lemma_grid(g2, j2, na as int, p.space as int);
                if cix(g2, j2, na as int) == y {
                    crate::agent::aggregation::general_group_by::lemma_grid_inj(g2, j2, g as int, j as int, na as int);
                }
                assert(sum@[cix(g2, j2, na as int)] == sb[cix(g2, j2, na as int)]);
            }
        }
        i = i + 1;
    }
    proof {
        assert(bl.take(c as int) =~= bl);
        assert(na == p.na);
        assert(col_frame(*p, j as int, old(sum)@, sum@, old(msc)@, msc@)) by {
            assert forall|g: int, j2: int| 0 <= g < p.space && 0 <= j2 < p.na && j2 != j implies
                #[trigger] sum@[cix(g, j2, p.na as int)] == old(sum)@[cix(g, j2, p.na as int)]
                && msc@[cix(g, j2, p.na as int)] == old(msc)@[cix(g, j2, p.na as int)] by {
                assert(sum@[cix(g, j2, na as int)] == s0[cix(g, j2, na as int)]);
                assert(msc@[cix(g, j2, na as int)] == m0[cix(g, j2, na as int)]);
            }
        }
        assert(col_ok(*p, j as int, cur + bl, sum@, msc@)) by {
            assert forall|g: int| 0 <= g < p.space implies #[trigger] sum@[cix(g, j as int, p.na as int)] as int == hsum(*p, cur + bl, g, j as int)
                && msc@[cix(g, j as int, p.na as int)] as int == hmsc(*p, cur + bl, g, j as int) by {
                assert(sum@[cix(g, j as int, na as int)] as int == hsum(*p, cur + bl.take(c as int), g, j as int));
                assert(msc@[cix(g, j as int, na as int)] as int == hmsc(*p, cur + bl.take(c as int), g, j as int));
            }
        }
    }
    true
}

/// `acc_block` over the fast path's `i64` argument rows.
#[verifier::spinoff_prover]
fn acc_block64(p: &GPlan, gix: &Vec<usize>, xs: &Vec<u32>, bv: &Vec<i64>, c: usize, cnt: &mut Vec<i64>,
    rep: &mut Vec<u32>, sum: &mut Vec<i128>, msc: &mut Vec<u32>, lanes: &mut Vec<i64>, Ghost(cur): Ghost<Seq<u32>>,
    Ghost(bl): Ghost<Seq<u32>>) -> (ok: bool)
    requires
        old(lanes)@.len() == crate::agent::aggregation::scan::interleaved_lane_sums::LBUF,
        plan_wf(*p),
        forall|j: int| 0 <= j < p.na ==> #[trigger] afast(*p, j),
        hgood(*p, cur),
        blk_rows64(*p, bl, gix@, bv@),
        bl.len() == c,
        c <= xs@.len(),
        bl == xs@.subrange(0, c as int),
        cur.len() + c < 0x1_0000_0000,
        hacc_ok(*p, cur, old(cnt)@, old(rep)@, old(sum)@, old(msc)@),
    ensures
        final(cnt)@.len() == p.space,
        final(rep)@.len() == p.space,
        final(sum)@.len() == p.space * p.na,
        final(msc)@.len() == p.space * p.na,
        final(lanes)@.len() == crate::agent::aggregation::scan::interleaved_lane_sums::LBUF,
        ok ==> hacc_ok(*p, cur + bl, final(cnt)@, final(rep)@, final(sum)@, final(msc)@),
    no_unwind
{
    acc_counts(p, gix, xs, c, cnt, rep, Ghost(cur), Ghost(bl));
    let na = p.na;
    let mut j: usize = 0;
    while j < na
        invariant
            plan_wf(*p),
            na == p.na,
            blk_rows64(*p, bl, gix@, bv@),
            bl.len() == c,
            j <= na,
            forall|j2: int| 0 <= j2 < p.na ==> #[trigger] afast(*p, j2),
            hgood(*p, cur),
            lanes@.len() == crate::agent::aggregation::scan::interleaved_lane_sums::LBUF,
            cnt@.len() == p.space,
            rep@.len() == p.space,
            forall|g: int| 0 <= g < p.space ==> #[trigger] cnt@[g] as int == hcnt(*p, cur + bl, g),
            forall|g: int| 0 <= g < p.space && cnt@[g] > 0 ==> (cur + bl).contains(#[trigger] rep@[g]) && hing(*p, g, rep@[g]),
            sum@.len() == p.space * p.na,
            msc@.len() == p.space * p.na,
            forall|g: int, j2: int| #![trigger sum@[cix(g, j2, p.na as int)]] #![trigger msc@[cix(g, j2, p.na as int)]] 0 <= g < p.space && 0 <= j2 < j ==>
                sum@[cix(g, j2, p.na as int)] as int == hsum(*p, cur + bl, g, j2)
                && msc@[cix(g, j2, p.na as int)] as int == hmsc(*p, cur + bl, g, j2),
            forall|g: int, j2: int| #![trigger sum@[cix(g, j2, p.na as int)]] #![trigger msc@[cix(g, j2, p.na as int)]] 0 <= g < p.space && j <= j2 < p.na ==>
                sum@[cix(g, j2, p.na as int)] as int == hsum(*p, cur, g, j2)
                && msc@[cix(g, j2, p.na as int)] as int == hmsc(*p, cur, g, j2),
        decreases na - j,
    {
        if p.ops[j] >= 2 {
            let ghost sb = sum@;
            let ghost mb = msc@;
            proof {
                assert(col_ok(*p, j as int, cur, sum@, msc@)) by {
                    assert forall|g: int| 0 <= g < p.space implies #[trigger] sum@[cix(g, j as int, p.na as int)] as int == hsum(*p, cur, g, j as int)
                        && msc@[cix(g, j as int, p.na as int)] as int == hmsc(*p, cur, g, j as int) by {
                    }
                }
            }
            // few groups: interleaved i64 lanes per block (a value beyond their bound: the i128 path)
            let mut done = false;
            if p.space <= crate::agent::aggregation::scan::interleaved_lane_sums::LSPACE {
                proof {
                    assert(crate::agent::aggregation::scan::interleaved_lane_sums::const_scale(*p, j as int, cur + bl)) by {
                        assert forall|i: int| 0 <= i < (cur + bl).len() implies
                            asc(*p, j as int, rt(#[trigger] (cur + bl)[i])) == ascale(*p, j as int) by {
                            if i < cur.len() {
                                assert((cur + bl)[i] == cur[i]);
                                assert(good(*p, rt(cur[i])));
                                crate::agent::aggregation::scan::interleaved_lane_sums::lemma_fast_scale(*p, j as int, cur[i]);
                            } else {
                                assert((cur + bl)[i] == bl[i - cur.len()]);
                                assert(hing(*p, gix@[i - cur.len()] as int, bl[i - cur.len()]));
                                crate::agent::aggregation::scan::interleaved_lane_sums::lemma_fast_scale(*p, j as int, bl[i - cur.len()]);
                            }
                        }
                    }
                }
                let r = crate::agent::aggregation::scan::interleaved_lane_sums::acc_col_lanes(p, j, gix, bv, c, lanes, cnt, sum, msc, Ghost(cur), Ghost(bl));
                if r == 0 {
                    return false;
                }
                done = r == 1;
            }
            if !done {
                proof {
                    assert(sum@ == sb && msc@ == mb);
                    assert(col_ok(*p, j as int, cur, sum@, msc@));
                }
                if !acc_col64(p, j, gix, bv, c, sum, msc, Ghost(cur), Ghost(bl)) {
                    return false;
                }
            }
            proof {
                assert(col_frame(*p, j as int, sb, sum@, mb, msc@));
                assert(col_ok(*p, j as int, cur + bl, sum@, msc@));
                assert forall|g: int, j2: int| 0 <= g < p.space && 0 <= j2 < j + 1 implies
                    #[trigger] sum@[cix(g, j2, p.na as int)] as int == hsum(*p, cur + bl, g, j2)
                    && msc@[cix(g, j2, p.na as int)] as int == hmsc(*p, cur + bl, g, j2) by {
                    if j2 < j {
                        lemma_frame_at(*p, j as int, sb, sum@, mb, msc@, g, j2);
                        assert(sb[cix(g, j2, p.na as int)] as int == hsum(*p, cur + bl, g, j2));
                        assert(mb[cix(g, j2, p.na as int)] as int == hmsc(*p, cur + bl, g, j2));
                    } else {
                        assert(j2 == j);
                        lemma_col_at(*p, j as int, cur + bl, sum@, msc@, g);
                    }
                }
                assert forall|g: int, j2: int| 0 <= g < p.space && j + 1 <= j2 < p.na implies
                    #[trigger] sum@[cix(g, j2, p.na as int)] as int == hsum(*p, cur, g, j2)
                    && msc@[cix(g, j2, p.na as int)] as int == hmsc(*p, cur, g, j2) by {
                    lemma_frame_at(*p, j as int, sb, sum@, mb, msc@, g, j2);
                    assert(sb[cix(g, j2, p.na as int)] as int == hsum(*p, cur, g, j2));
                    assert(mb[cix(g, j2, p.na as int)] as int == hmsc(*p, cur, g, j2));
                }
            }
        } else {
            proof {
                assert forall|g: int| 0 <= g < p.space implies hsum(*p, cur + bl, g, j as int) == hsum(*p, cur, g, j as int)
                    && hmsc(*p, cur + bl, g, j as int) == hmsc(*p, cur, g, j as int) by {
                    lemma_hmerge(*p, cur, bl, g, j as int);
                    lemma_hcol_noop(*p, bl, g, j as int);
                    lemma_hmsc_nonneg(*p, cur, g, j as int);
                }
                assert forall|g: int, j2: int| 0 <= g < p.space && 0 <= j2 < j + 1 implies
                    #[trigger] sum@[cix(g, j2, p.na as int)] as int == hsum(*p, cur + bl, g, j2)
                    && msc@[cix(g, j2, p.na as int)] as int == hmsc(*p, cur + bl, g, j2) by {
                    if j2 == j {
                        assert(sum@[cix(g, j as int, p.na as int)] as int == hsum(*p, cur, g, j as int));
                        assert(msc@[cix(g, j as int, p.na as int)] as int == hmsc(*p, cur, g, j as int));
                        assert(hsum(*p, cur + bl, g, j as int) == hsum(*p, cur, g, j as int));
                        assert(hmsc(*p, cur + bl, g, j as int) == hmsc(*p, cur, g, j as int));
                    }
                }
            }
        }
        j = j + 1;
    }
    true
}



/// Zeros of a large `i128` buffer in one zeroed allocation (small buffers are `padded`).
pub fn zeros_i128(n: usize) -> (v: Vec<i128>)
    ensures v@ == Seq::new(n as nat, |_i: int| 0i128),
{
    if n < 0x1000 {
        return padded(n, 0i128);
    }
    let v: Vec<i128> = vec![0i128; n];
    proof {
        assert forall|i: int| 0 <= i < n implies v@[i] == 0i128 by {
            assert(vstd::pervasive::cloned::<i128>(0i128, v@[i]));
        }
        assert(v@ =~= Seq::new(n as nat, |_i: int| 0i128));
    }
    v
}

/// The pending selected rows `bl = wrap[0][0 .. f]` evaluated and accumulated onto the accumulators of `cur`
/// (`false`: a row that is not good, or a value outside the representation).
#[verifier::spinoff_prover]
fn acc_pending(p: &GPlan, wrap: &Vec<Vec<u32>>, sl: usize, f: usize, stk: &mut Vec<i128>, sst: &mut Vec<u32>,
    gix: &mut Vec<usize>, bv: &mut Vec<i128>, bs: &mut Vec<u32>, fast: bool, sw64: usize, bv64: &mut Vec<i64>,
    cnt: &mut Vec<i64>, rep: &mut Vec<u32>, sum: &mut Vec<i128>, msc: &mut Vec<u32>, lanes: &mut Vec<i64>,
    xj: &Vec<usize>, xm: &Vec<bool>, ext: &mut Vec<i128>,
    Ghost(cur): Ghost<Seq<u32>>, Ghost(bl): Ghost<Seq<u32>>) -> (ok: bool)
    requires
        xplan_ok(*p, xj@, xm@),
        xok(*p, xj@, xm@, cur, old(ext)@),
        old(lanes)@.len() == crate::agent::aggregation::scan::interleaved_lane_sums::LBUF,
        fast ==> plan_fast(*p, sw64 as int),
        old(bv64)@.len() == p.na * BW + sw64,
        plan_wf(*p),
        wrap@.len() == 1,
        wrap@[0]@.len() == sl,
        f <= BW,
        f <= sl,
        bl == wrap@[0]@.subrange(0, f as int),
        forall|i: int| 0 <= i < f ==> #[trigger] bl[i] != NULL_ID,
        cur.len() + f < 0x1_0000_0000,
        old(stk)@.len() == p.span * BW,
        old(sst)@.len() == p.span * BW,
        old(gix)@.len() == BW,
        old(bv)@.len() == p.na * BW,
        old(bs)@.len() == p.na * BW,
        hacc_ok(*p, cur, old(cnt)@, old(rep)@, old(sum)@, old(msc)@),
        hgood(*p, cur),
    ensures
        final(stk)@.len() == p.span * BW,
        final(sst)@.len() == p.span * BW,
        final(gix)@.len() == BW,
        final(bv)@.len() == p.na * BW,
        final(bs)@.len() == p.na * BW,
        final(bv64)@.len() == old(bv64)@.len(),
        final(cnt)@.len() == p.space,
        final(rep)@.len() == p.space,
        final(sum)@.len() == p.space * p.na,
        final(msc)@.len() == p.space * p.na,
        final(lanes)@.len() == crate::agent::aggregation::scan::interleaved_lane_sums::LBUF,
        final(ext)@.len() == old(ext)@.len(),
        ok ==> hacc_ok(*p, cur + bl, final(cnt)@, final(rep)@, final(sum)@, final(msc)@) && hgood(*p, cur + bl),
        ok ==> xok(*p, xj@, xm@, cur + bl, final(ext)@),
    no_unwind
{
    proof {
        assert(ids_len_ok(wrap@, sl as int));
    }
    let nx = xj.len();
    // the i64 path when it applies to the rows (an i64 overflow retries them in i128)
    let mut done = false;
    if fast {
        if fast_eval(p, wrap, sl, f, stk, gix, sw64, bv64, Ghost(bl)) {
            if !acc_block64(p, gix, &wrap[0], bv64, f, cnt, rep, sum, msc, lanes, Ghost(cur), Ghost(bl)) {
                return false;
            }
            if nx > 0 {
                proof {
                    assert forall|i: int, e: int| 0 <= i < f && 0 <= e < xj@.len() implies
                        #[trigger] bv64@[xj@[e] * BW + i] as int == xc(*p, xj@[e] as int, #[trigger] bl[i]) by {
                        assert(p.ops@[xj@[e] as int] == 1);
                        assert(bv64@[xj@[e] * BW + i] as int == ax_spec(p.args@[xj@[e] as int], rt(bl[i]))->Some_0.0);
                    }
                }
                ext_block64(p, xj, xm, gix, bv64, f, ext, Ghost(cur), Ghost(bl));
            }
            done = true;
        }
    }
    if !done {
        if !blk_plan(p, wrap, sl, 0, f, stk, sst, gix, bv, bs) {
            return false;
        }
        proof {
            lemma_blk_rows(*p, wrap@, f as int, bl, gix@, bv@, bs@);
        }
        if !acc_block(p, gix, &wrap[0], bv, bs, f, cnt, rep, sum, msc, Ghost(cur), Ghost(bl)) {
            return false;
        }
        if nx > 0 {
            proof {
                assert forall|i: int, e: int| 0 <= i < f && 0 <= e < xj@.len() implies
                    #[trigger] bv@[xj@[e] * BW + i] as int == xc(*p, xj@[e] as int, #[trigger] bl[i]) by {
                    let j = xj@[e] as int;
                    assert(vok(*p, wrap@, 0, bv@, bs@, i, j));
                    assert(ids_tuple(wrap@, 0 + i) =~= rt(bl[i]));
                    assert(hing(*p, gix@[i] as int, bl[i]));
                    lemma_xval(*p, xj@, xm@, e, bl[i]);
                }
            }
            ext_block(p, xj, xm, gix, bv, f, ext, Ghost(cur), Ghost(bl));
        }
    }
    proof {
        if nx == 0 {
            assert(xok(*p, xj@, xm@, cur + bl, ext@));
        }
        let s2 = cur + bl;
        assert forall|q: int| 0 <= q < s2.len() implies #[trigger] good(*p, rt(s2[q])) by {
            if q < cur.len() {
                assert(s2[q] == cur[q]);
            } else {
                assert(s2[q] == bl[q - cur.len()]);
                assert(hing(*p, gix@[q - cur.len()] as int, bl[q - cur.len()]));
            }
        }
    }
    true
}

/// The selected rows of `[lo, hi)` accumulated: blocks of rows are selected into `sel` and their survivors gathered
/// in `wrap[0]` until a block would overflow it (`BW` rows), then evaluated and accumulated together (`false`: a
/// selected row that is not good, or a value outside the representation).
#[verifier::spinoff_prover]
fn scan_range(p: &GPlan, kn: &Option<Kern>, rp: &RPlan, n: usize, lo: usize, hi: usize, sel: &mut Vec<u32>,
    wrap: &mut Vec<Vec<u32>>, stk: &mut Vec<i128>, sst: &mut Vec<u32>, gix: &mut Vec<usize>, bv: &mut Vec<i128>,
    bs: &mut Vec<u32>, fast: bool, sw64: usize, bv64: &mut Vec<i64>, cnt: &mut Vec<i64>, rep: &mut Vec<u32>,
    sum: &mut Vec<i128>, msc: &mut Vec<u32>, lanes: &mut Vec<i64>, xj: &Vec<usize>, xm: &Vec<bool>, ext: &mut Vec<i128>)
    -> (ok: bool)
    requires
        xplan_ok(*p, xj@, xm@),
        xok(*p, xj@, xm@, Seq::<u32>::empty(), old(ext)@),
        old(lanes)@.len() == crate::agent::aggregation::scan::interleaved_lane_sums::LBUF,
        fast ==> plan_fast(*p, sw64 as int),
        old(bv64)@.len() == p.na * BW + sw64,
        plan_wf(*p),
        sel_wf(*kn, *rp, n as nat),
        lo <= hi <= n,
        n < NULL_ID,
        old(sel)@.len() >= BW,
        old(wrap)@.len() == 1,
        old(wrap)@[0]@.len() == old(sel)@.len(),
        old(stk)@.len() == p.span * BW,
        old(sst)@.len() == p.span * BW,
        old(gix)@.len() == BW,
        old(bv)@.len() == p.na * BW,
        old(bs)@.len() == p.na * BW,
        hacc_ok(*p, Seq::<u32>::empty(), old(cnt)@, old(rep)@, old(sum)@, old(msc)@),
    ensures
        final(cnt)@.len() == p.space,
        final(rep)@.len() == p.space,
        final(sum)@.len() == p.space * p.na,
        final(msc)@.len() == p.space * p.na,
        ok ==> hacc_ok(*p, fsel_rows(*kn, lo as int, hi as int), final(cnt)@, final(rep)@, final(sum)@, final(msc)@)
            && hgood(*p, fsel_rows(*kn, lo as int, hi as int)),
        ok ==> xok(*p, xj@, xm@, fsel_rows(*kn, lo as int, hi as int), final(ext)@),
    no_unwind
{
    let sl = sel.len();
    let nx = xj.len();
    let mut b: usize = lo;
    // the pending survivors wrap[0][0 .. f] are the selected rows of [fb, b)
    let mut f: usize = 0;
    let ghost mut fb: int = lo as int;
    proof {
        lemma_fsel_empty(*kn, lo as int);
        assert(wrap@[0]@.subrange(0, 0) =~= Seq::<u32>::empty());
    }
    while b < hi
        invariant
            plan_wf(*p),
            sel_wf(*kn, *rp, n as nat),
            lo <= fb <= b <= hi,
            hi <= n,
            n < NULL_ID,
            sl >= BW,
            sel@.len() == sl,
            wrap@.len() == 1,
            wrap@[0]@.len() == sl,
            f <= BW,
            wrap@[0]@.subrange(0, f as int) == fsel_rows(*kn, fb, b as int),
            stk@.len() == p.span * BW,
            sst@.len() == p.span * BW,
            gix@.len() == BW,
            bv@.len() == p.na * BW,
            bs@.len() == p.na * BW,
            fast ==> plan_fast(*p, sw64 as int),
            bv64@.len() == p.na * BW + sw64,
            lanes@.len() == crate::agent::aggregation::scan::interleaved_lane_sums::LBUF,
            cnt@.len() == p.space,
            hacc_ok(*p, fsel_rows(*kn, lo as int, fb), cnt@, rep@, sum@, msc@),
            hgood(*p, fsel_rows(*kn, lo as int, fb)),
            nx == xj@.len(),
            xplan_ok(*p, xj@, xm@),
            xok(*p, xj@, xm@, fsel_rows(*kn, lo as int, fb), ext@),
        decreases hi - b,
    {
        let e = if hi - b < BW { hi } else { b + BW };
        let c = select(kn, rp, n, b, e, sel);
        proof {
            lemma_fsel_split(*kn, fb, b as int, e as int);
            lemma_fsel_split(*kn, lo as int, fb, b as int);
            rng(lo as int, b as int).lemma_filter_len(fpass(*kn));
        }
        if fast && nx == 0 && p.space <= crate::agent::aggregation::scan::dense_block_accumulation::DSPACE && c > 0 && 4 * c >= 3 * (e - b) {
            // a dense block: the pending rows first, then the block's rows evaluated over all of [b, e)
            if f > 0 {
                let ghost cur = fsel_rows(*kn, lo as int, fb);
                let ghost bl = fsel_rows(*kn, fb, b as int);
                proof {
                    lemma_fsel_props(*kn, fb, b as int);
                    assert forall|i: int| 0 <= i < f implies #[trigger] bl[i] != NULL_ID by {
                        assert(bl[i] < b);
                    }
                    assert(cur + bl == fsel_rows(*kn, lo as int, b as int));
                }
                if !acc_pending(p, wrap, sl, f, stk, sst, gix, bv, bs, fast, sw64, bv64, cnt, rep, sum, msc, lanes, xj, xm, ext,
                    Ghost(cur), Ghost(bl)) {
                    return false;
                }
            } else {
                proof {
                    assert(fsel_rows(*kn, fb, b as int) =~= Seq::<u32>::empty());
                    assert(fsel_rows(*kn, lo as int, b as int) =~= fsel_rows(*kn, lo as int, fb));
                }
            }
            proof {
                fb = b as int;
            }
            let ghost sv = sel@;
            core::mem::swap(&mut wrap[0], sel);
            let ghost cur = fsel_rows(*kn, lo as int, b as int);
            let ghost bl = fsel_rows(*kn, b as int, e as int);
            proof {
                assert(wrap@[0]@ == sv);
                lemma_fsel_props(*kn, b as int, e as int);
                lemma_fsel_split(*kn, lo as int, b as int, e as int);
                rng(lo as int, e as int).lemma_filter_len(fpass(*kn));
                assert forall|i: int| 0 <= i < c implies #[trigger] bl[i] != NULL_ID by {
                    assert(bl[i] < e);
                }
                assert(cur + bl == fsel_rows(*kn, lo as int, e as int));
            }
            // dense accumulation (2: it does not apply, nothing changed: the rows go the general way)
            let r = crate::agent::aggregation::scan::dense_block_accumulation::acc_dense(p, wrap, sl, c, b, e, stk, gix, sw64, bv64, cnt, rep, sum, msc,
                lanes, Ghost(*kn), Ghost(cur), Ghost(bl));
            if r == 0 {
                return false;
            }
            if r == 2 {
                if !acc_pending(p, wrap, sl, c, stk, sst, gix, bv, bs, fast, sw64, bv64, cnt, rep, sum, msc, lanes, xj, xm, ext,
                    Ghost(cur), Ghost(bl)) {
                    return false;
                }
            }
            f = 0;
            proof {
                fb = e as int;
                lemma_fsel_empty(*kn, e as int);
                assert(wrap@[0]@.subrange(0, 0) =~= Seq::<u32>::empty());
                assert(xok(*p, xj@, xm@, fsel_rows(*kn, lo as int, fb), ext@));
            }
        } else {
            if f + c > BW {
                let ghost cur = fsel_rows(*kn, lo as int, fb);
                let ghost bl = fsel_rows(*kn, fb, b as int);
                proof {
                    lemma_fsel_props(*kn, fb, b as int);
                    assert forall|i: int| 0 <= i < f implies #[trigger] bl[i] != NULL_ID by {
                        assert(bl[i] < b);
                    }
                    assert(cur + bl == fsel_rows(*kn, lo as int, b as int));
                }
                if !acc_pending(p, wrap, sl, f, stk, sst, gix, bv, bs, fast, sw64, bv64, cnt, rep, sum, msc, lanes, xj, xm, ext,
                    Ghost(cur), Ghost(bl)) {
                    return false;
                }
                f = 0;
                proof {
                    fb = b as int;
                    lemma_fsel_empty(*kn, b as int);
                    assert(wrap@[0]@.subrange(0, 0) =~= Seq::<u32>::empty());
                }
            }
            let ghost pend = wrap@[0]@;
            let ghost sv = sel@;
            if f == 0 {
                core::mem::swap(&mut wrap[0], sel);
                proof {
                    assert(wrap@[0]@ == sv);
                    assert(fsel_rows(*kn, fb, b as int) =~= Seq::<u32>::empty());
                    assert(fsel_rows(*kn, fb, e as int) == sv.subrange(0, c as int));
                }
                f = c;
            } else {
                let mut i: usize = 0;
                while i < c
                    invariant
                        c <= BW,
                        f + c <= BW,
                        BW <= sl,
                        i <= c,
                        sel@ == sv,
                        sv.len() == sl,
                        wrap@.len() == 1,
                        wrap@[0]@.len() == sl,
                        wrap@[0]@.subrange(0, (f + i) as int) == pend.subrange(0, f as int) + sv.subrange(0, i as int),
                    decreases c - i,
                {
                    let x = sel[i];
                    let ghost w0 = wrap@[0]@;
                    put(&mut wrap[0], f + i, x);
                    proof {
                        assert(wrap@[0]@ == w0.update((f + i) as int, x));
                        assert(wrap@[0]@.subrange(0, (f + i + 1) as int) =~= w0.subrange(0, (f + i) as int).push(x));
                        assert(sv.subrange(0, (i + 1) as int) =~= sv.subrange(0, i as int).push(x));
                        assert(pend.subrange(0, f as int) + sv.subrange(0, (i + 1) as int)
                            =~= (pend.subrange(0, f as int) + sv.subrange(0, i as int)).push(x));
                    }
                    i = i + 1;
                }
                proof {
                    assert(wrap@[0]@.subrange(0, (f + c) as int) == fsel_rows(*kn, fb, e as int));
                }
                f = f + c;
            }
        }
        b = e;
    }
    let ghost cur = fsel_rows(*kn, lo as int, fb);
    let ghost bl = fsel_rows(*kn, fb, hi as int);
    proof {
        lemma_fsel_split(*kn, lo as int, fb, hi as int);
        lemma_fsel_props(*kn, fb, hi as int);
        rng(lo as int, hi as int).lemma_filter_len(fpass(*kn));
        assert forall|i: int| 0 <= i < f implies #[trigger] bl[i] != NULL_ID by {
            assert(bl[i] < hi);
        }
    }
    if !acc_pending(p, wrap, sl, f, stk, sst, gix, bv, bs, fast, sw64, bv64, cnt, rep, sum, msc, lanes, xj, xm, ext,
        Ghost(cur), Ghost(bl)) {
        return false;
    }
    true
}

// =========================================================================================== tasks

/// One scan task over rows `lo .. hi`.
pub struct FTask {
    pub plan: Arc<GPlan>,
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
    pub fast: bool,
    pub sw64: usize,
    pub bv64: Vec<i64>,
    pub cnt: Vec<i64>,
    pub rep: Vec<u32>,
    pub sum: Vec<i128>,
    pub msc: Vec<u32>,
    pub lanes: Vec<i64>,
    pub xj: Arc<Vec<usize>>,
    pub xm: Arc<Vec<bool>>,
    pub ext: Vec<i128>,
}

impl WorkerTask for FTask {
    type Output = (Vec<i64>, Vec<u32>, Vec<i128>, Vec<u32>, Vec<i128>, bool);

    open spec fn pre(&self) -> bool {
        &&& plan_wf(*self.plan)
        &&& sel_wf(*self.kn, *self.rp, self.n as nat)
        &&& self.lo <= self.hi <= self.n
        &&& self.n < NULL_ID
        &&& self.sel@.len() >= BW
        &&& self.wrap@.len() == 1
        &&& self.wrap@[0]@.len() == self.sel@.len()
        &&& self.stk@.len() == self.plan.span * BW
        &&& self.sst@.len() == self.plan.span * BW
        &&& self.gix@.len() == BW
        &&& self.bv@.len() == self.plan.na * BW
        &&& self.bs@.len() == self.plan.na * BW
        &&& self.fast ==> plan_fast(*self.plan, self.sw64 as int)
        &&& self.bv64@.len() == self.plan.na * BW + self.sw64
        &&& self.lanes@.len() == crate::agent::aggregation::scan::interleaved_lane_sums::LBUF
        &&& self.cnt@.len() == self.plan.space
        &&& self.rep@.len() == self.plan.space
        &&& self.sum@.len() == self.plan.space * self.plan.na
        &&& self.msc@.len() == self.plan.space * self.plan.na
        &&& xplan_ok(*self.plan, (*self.xj)@, (*self.xm)@)
        &&& self.ext@.len() == self.plan.space * (*self.xj)@.len()
    }

    open spec fn post(&self, out: (Vec<i64>, Vec<u32>, Vec<i128>, Vec<u32>, Vec<i128>, bool)) -> bool {
        out.5 ==> hacc_ok(*self.plan, fsel_rows(*self.kn, self.lo as int, self.hi as int), out.0@, out.1@, out.2@, out.3@)
            && hgood(*self.plan, fsel_rows(*self.kn, self.lo as int, self.hi as int))
            && xok(*self.plan, (*self.xj)@, (*self.xm)@, fsel_rows(*self.kn, self.lo as int, self.hi as int), out.4@)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: (Vec<i64>, Vec<u32>, Vec<i128>, Vec<u32>, Vec<i128>, bool)) {
        let FTask { plan, kn, rp, n, lo, hi, sel, wrap, stk, sst, gix, bv, bs, fast, sw64, bv64, cnt, rep, sum, msc, lanes,
            xj, xm, ext } = self;
        let mut ext = ext;
        let mut lanes = lanes;
        let mut sel = sel;
        let mut wrap = wrap;
        let mut stk = stk;
        let mut sst = sst;
        let mut gix = gix;
        let mut bv = bv;
        let mut bs = bs;
        let mut bv64 = bv64;
        let mut cnt = cnt;
        let mut rep = rep;
        let mut sum = sum;
        let mut msc = msc;
        let pr: &GPlan = &*plan;
        let kr: &Option<Kern> = &*kn;
        let rr: &RPlan = &*rp;
        // the task's own fresh arrays: zeros and sentinels written here, not on the calling thread
        crate::agent::aggregation::scan::accumulator_tree_merge::acc_clear(pr, &mut cnt, &mut sum, &mut msc, &*xm, &mut ext, Ghost((*xj)@));
        proof {
            lemma_hacc_empty(*pr, cnt@, rep@, sum@, msc@);
        }
        let ok = scan_range(pr, kr, rr, n, lo, hi, &mut sel, &mut wrap, &mut stk, &mut sst, &mut gix, &mut bv, &mut bs,
            fast, sw64, &mut bv64, &mut cnt, &mut rep, &mut sum, &mut msc, &mut lanes, &*xj, &*xm, &mut ext);
        (cnt, rep, sum, msc, ext, ok)
    }
}

#[verifier::spinoff_prover]
pub fn merge_counts_h(p: &GPlan, tc: &mut Vec<i64>, trep: &mut Vec<u32>, c: &Vec<i64>, rp: &Vec<u32>, Ghost(a): Ghost<Seq<u32>>,
    Ghost(b): Ghost<Seq<u32>>)
    requires
        plan_wf(*p),
        a.len() + b.len() < 0x1_0000_0000,
        old(tc)@.len() == p.space,
        old(trep)@.len() == p.space,
        c@.len() == p.space,
        rp@.len() == p.space,
        forall|g: int| 0 <= g < p.space ==> #[trigger] old(tc)@[g] as int == hcnt(*p, a, g),
        forall|g: int| 0 <= g < p.space && old(tc)@[g] > 0 ==> a.contains(#[trigger] old(trep)@[g]) && hing(*p, g, old(trep)@[g]),
        forall|g: int| 0 <= g < p.space ==> #[trigger] c@[g] as int == hcnt(*p, b, g),
        forall|g: int| 0 <= g < p.space && c@[g] > 0 ==> b.contains(#[trigger] rp@[g]) && hing(*p, g, rp@[g]),
    ensures
        final(tc)@.len() == p.space,
        final(trep)@.len() == p.space,
        forall|g: int| 0 <= g < p.space ==> #[trigger] final(tc)@[g] as int == hcnt(*p, a + b, g),
        forall|g: int| 0 <= g < p.space && final(tc)@[g] > 0 ==> (a + b).contains(#[trigger] final(trep)@[g])
            && hing(*p, g, final(trep)@[g]),
    no_unwind
{
    let ghost c0 = tc@;
    let ghost r0 = trep@;
    let space = p.space;
    let mut g: usize = 0;
    while g < space
        invariant
            space == p.space,
            a.len() + b.len() < 0x1_0000_0000,
            g <= space,
            c@.len() == space,
            rp@.len() == space,
            c0.len() == space,
            r0.len() == space,
            tc@.len() == space,
            trep@.len() == space,
            forall|g2: int| 0 <= g2 < space ==> #[trigger] c0[g2] as int == hcnt(*p, a, g2),
            forall|g2: int| 0 <= g2 < space && c0[g2] > 0 ==> a.contains(#[trigger] r0[g2]) && hing(*p, g2, r0[g2]),
            forall|g2: int| 0 <= g2 < space ==> #[trigger] c@[g2] as int == hcnt(*p, b, g2),
            forall|g2: int| 0 <= g2 < space && c@[g2] > 0 ==> b.contains(#[trigger] rp@[g2]) && hing(*p, g2, rp@[g2]),
            forall|g2: int| g <= g2 < space ==> #[trigger] tc@[g2] == c0[g2],
            forall|g2: int| g <= g2 < space ==> #[trigger] trep@[g2] == r0[g2],
            forall|g2: int| 0 <= g2 < g ==> #[trigger] tc@[g2] as int == hcnt(*p, a + b, g2),
            forall|g2: int| 0 <= g2 < g && tc@[g2] > 0 ==> (a + b).contains(#[trigger] trep@[g2]) && hing(*p, g2, trep@[g2]),
        decreases space - g,
    {
        proof {
            lemma_hmerge(*p, a, b, g as int, 0);
            lemma_hcnt_bound(*p, a + b, g as int);
            lemma_hcnt_bound(*p, a, g as int);
            lemma_hcnt_bound(*p, b, g as int);
            assert(c0[g as int] as int == hcnt(*p, a, g as int));
            assert(c@[g as int] as int == hcnt(*p, b, g as int));
            assert(tc@[g as int] == c0[g as int]);
        }
        let cg = c[g];
        if cg > 0 {
            if tc[g] == 0 {
                trep[g] = rp[g];
                proof {
                    let i = choose|i: int| 0 <= i < b.len() && b[i] == rp@[g as int];
                    assert((a + b)[a.len() + i] == b[i]);
                }
            } else {
                proof {
                    let i = choose|i: int| 0 <= i < a.len() && a[i] == r0[g as int];
                    assert((a + b)[i] == a[i]);
                }
            }
            tc[g] = tc[g] + cg;
        } else {
            proof {
                if c0[g as int] > 0 {
                    let i = choose|i: int| 0 <= i < a.len() && a[i] == r0[g as int];
                    assert((a + b)[i] == a[i]);
                }
            }
        }
        g = g + 1;
    }
}

#[verifier::spinoff_prover]
pub fn merge_h(p: &GPlan, tc: &mut Vec<i64>, trep: &mut Vec<u32>, tsum: &mut Vec<i128>, tmsc: &mut Vec<u32>,
    c: &Vec<i64>, rp: &Vec<u32>, s: &Vec<i128>, m: &Vec<u32>, Ghost(a): Ghost<Seq<u32>>, Ghost(b): Ghost<Seq<u32>>) -> (ok: bool)
    requires
        plan_wf(*p),
        a.len() + b.len() < 0x1_0000_0000,
        hacc_ok(*p, a, old(tc)@, old(trep)@, old(tsum)@, old(tmsc)@),
        hacc_ok(*p, b, c@, rp@, s@, m@),
    ensures
        ok ==> hacc_ok(*p, a + b, final(tc)@, final(trep)@, final(tsum)@, final(tmsc)@),
    no_unwind
{
    let ghost s0 = tsum@;
    let ghost m0 = tmsc@;
    let space = p.space;
    let na = p.na;
    proof {
        assert(space * na <= 0x1000_0000) by (nonlinear_arith) requires space * (na + 1) <= 0x1000_0000, space >= 1, na >= 0;
    }
    merge_counts_h(p, tc, trep, c, rp, Ghost(a), Ghost(b));
    let cells = space * na;
    if !merge_cells(tsum, tmsc, s, m, cells) {
        return false;
    }
    proof {
        assert forall|g2: int, j2: int| 0 <= g2 < space && 0 <= j2 < na implies
            #[trigger] tsum@[cix(g2, j2, na as int)] as int == hsum(*p, a + b, g2, j2)
            && tmsc@[cix(g2, j2, na as int)] as int == hmsc(*p, a + b, g2, j2) by {
            lemma_grid(g2, j2, na as int, space as int);
            lemma_hmerge(*p, a, b, g2, j2);
            let y = cix(g2, j2, na as int);
            assert(0 <= y < cells);
            assert(tsum@[y] as int == s0[y] as int + s@[y] as int);
            assert(tmsc@[y] == (if m@[y] > m0[y] { m@[y] } else { m0[y] }));
            assert(s0[cix(g2, j2, p.na as int)] as int == hsum(*p, a, g2, j2));
            assert(m0[cix(g2, j2, p.na as int)] as int == hmsc(*p, a, g2, j2));
            assert(s@[cix(g2, j2, p.na as int)] as int == hsum(*p, b, g2, j2));
            assert(m@[cix(g2, j2, p.na as int)] as int == hmsc(*p, b, g2, j2));
        }
        assert(tc@.len() == p.space);
        assert(trep@.len() == p.space);
        assert(tsum@.len() == p.space * p.na);
        assert(tmsc@.len() == p.space * p.na);
        assert(forall|g: int| 0 <= g < p.space ==> #[trigger] tc@[g] as int == hcnt(*p, a + b, g));
        assert(forall|g: int| 0 <= g < p.space && tc@[g] > 0 ==> (a + b).contains(#[trigger] trep@[g]) && hing(*p, g, trep@[g]));
    }
    true
}

/// The accumulators of the selected rows of the whole table (`n` rows), on up to `workers` tasks (`None`: a selected
/// row that is not good, or a sum outside `i128`).
pub fn run_scan(plan: &Arc<GPlan>, kn: &Arc<Option<Kern>>, rp: &Arc<RPlan>, n: usize, workers: usize, dispatch: &mut Dispatch,
    xj: &Arc<Vec<usize>>, xm: &Arc<Vec<bool>>)
    -> (r: Option<(Vec<i64>, Vec<u32>, Vec<i128>, Vec<u32>, Vec<i128>)>)
    requires
        plan_wf(**plan),
        sel_wf(**kn, **rp, n as nat),
        n < NULL_ID,
        1 <= workers <= MAX_WORKERS,
        xplan_ok(**plan, (**xj)@, (**xm)@),
    ensures
        r matches Some((c, rp, s, m, x)) ==> hacc_ok(**plan, fsel_rows(**kn, 0, n as int), c@, rp@, s@, m@)
            && hgood(**plan, fsel_rows(**kn, 0, n as int))
            && xok(**plan, (**xj)@, (**xm)@, fsel_rows(**kn, 0, n as int), x@),
{
    let xjr: &Vec<usize> = &**xj;
    let xmr: &Vec<bool> = &**xm;
    let ghost gxj = xjr@;
    let p: &GPlan = &**plan;
    let ghost gp = *p;
    let kr0: &Option<Kern> = &**kn;
    let ghost gk = *kr0;
    let space = p.space;
    let na = p.na;
    proof {
        assert(space * na < 0x1000_0000) by (nonlinear_arith) requires space * (na + 1) <= 0x1000_0000, space >= 1, na >= 0;
    }
    let cells = space * na;
    let per = space * (na + 1);
    let span = p.span;
    proof {
        assert(span * BW <= MAX_SPAN * BW) by (nonlinear_arith) requires span <= MAX_SPAN;
        assert(na * BW < 0x1000_0000) by (nonlinear_arith) requires na < 0x1000;
    }
    let sw = span * BW;
    let aw = na * BW;
    let (fast, sw64): (bool, usize) = match fast_span(p) {
        Some(x) => (true, x),
        None => (false, 0),
    };
    proof {
        assert(sw64 <= crate::agent::aggregation::dense::dense_group_by::SPAN_CAP);
    }
    let ew = aw + sw64;
    let mut nt = n / FCHUNK;
    if nt > workers {
        nt = workers;
    }
    proof {
        assert(per >= 1) by (nonlinear_arith) requires per == space * (na + 1), space >= 1, na >= 0;
    }
    // many groups: every task fills and merges dense arrays of all of them (page faults, memory), which a second
    // thread on a core does not speed up
    if per >= crate::agent::aggregation::scan::accumulator_tree_merge::TREE_CELLS && nt > crate::agent::support::worker_counts::HW_CAP {
        nt = crate::agent::support::worker_counts::HW_CAP;
    }
    if nt > FMAX_CELLS / per {
        nt = FMAX_CELLS / per;
    }
    // a large group space: each task's cells should be few against its selected rows (sampled estimate), the
    // rows each task scans bounded
    if per >= crate::agent::aggregation::scan::accumulator_tree_merge::TREE_CELLS && nt > 1 {
        let est = est_selected(kr0, &**rp, n);
        let mut lim = est / (per / FCELL_ROWS);
        let fl = n / FSCAN_ROWS;
        if lim < fl {
            lim = fl;
        }
        if lim < nt {
            nt = lim;
        }
    }
    if nt <= 1 {
        let mut sel: Vec<u32> = filled(BW, 0u32);
        let mut wrap: Vec<Vec<u32>> = Vec::new();
        wrap.push(filled(BW, 0u32));
        let mut stk: Vec<i128> = filled(sw, 0i128);
        let mut sst: Vec<u32> = filled(sw, 0u32);
        let mut gix: Vec<usize> = filled(BW, 0usize);
        let mut bv: Vec<i128> = filled(aw, 0i128);
        let mut bs: Vec<u32> = filled(aw, 0u32);
        let mut bv64: Vec<i64> = filled(ew, 0i64);
        let mut cnt: Vec<i64> = zeros_i64(space);
        let mut rep: Vec<u32> = zeros_u32(space);
        let mut sum: Vec<i128> = zeros_i128(cells);
        let mut msc: Vec<u32> = zeros_u32(cells);
        proof {
            lemma_hacc_empty(gp, cnt@, rep@, sum@, msc@);
        }
        let kr: &Option<Kern> = &**kn;
        let rr: &RPlan = &**rp;
        let mut lanes: Vec<i64> = filled(crate::agent::aggregation::scan::interleaved_lane_sums::LBUF, 0i64);
        let mut ext = ext_fresh(xmr, space, Ghost(gp), Ghost(gxj));
        if !scan_range(p, kr, rr, n, 0, n, &mut sel, &mut wrap, &mut stk, &mut sst, &mut gix, &mut bv, &mut bs,
            fast, sw64, &mut bv64, &mut cnt, &mut rep, &mut sum, &mut msc, &mut lanes, xjr, xmr, &mut ext) {
            return None;
        }
        return Some((cnt, rep, sum, msc, ext));
    }
    let size = n / nt;
    proof {
        assert(size * nt <= n) by (nonlinear_arith) requires size == n / nt, nt >= 1;
    }
    let nxl = xmr.len();
    let mut tasks: Vec<FTask> = Vec::with_capacity(nt);
    let mut q: usize = 0;
    while q < nt
        invariant
            nxl == xmr@.len(),
            2 <= nt <= MAX_WORKERS,
            size * nt <= n,
            n < NULL_ID,
            q <= nt,
            **plan == gp,
            plan_wf(gp),
            **kn == gk,
            sel_wf(gk, **rp, n as nat),
            space == gp.space,
            na == gp.na,
            cells == space * na,
            sw == gp.span * BW,
            aw == gp.na * BW,
            ew == gp.na * BW + sw64,
            fast ==> plan_fast(gp, sw64 as int),
            tasks@.len() == q,
            xplan_ok(gp, (**xj)@, (**xm)@),
            xjr@ == (**xj)@,
            xmr@ == (**xm)@,
            gxj == xjr@,
            forall|t: int| 0 <= t < q ==> (#[trigger] tasks@[t]).pre() && *tasks@[t].plan == gp && *tasks@[t].kn == gk
                && (*tasks@[t].xj)@ == gxj && (*tasks@[t].xm)@ == xmr@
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
        let bv: Vec<i128> = padded(aw, 0i128);
        let bs: Vec<u32> = padded(aw, 0u32);
        let bv64: Vec<i64> = padded(ew, 0i64);
        let cnt: Vec<i64> = crate::agent::aggregation::scan::accumulator_tree_merge::tbuf_i64(space);
        let rep: Vec<u32> = crate::agent::aggregation::scan::accumulator_tree_merge::tbuf_u32(space);
        let sum: Vec<i128> = crate::agent::aggregation::scan::accumulator_tree_merge::tbuf_i128(cells);
        let msc: Vec<u32> = crate::agent::aggregation::scan::accumulator_tree_merge::tbuf_u32(cells);
        let lanes: Vec<i64> = padded(crate::agent::aggregation::scan::interleaved_lane_sums::LBUF, 0i64);
        proof {
            assert(space * nxl <= 0x1000_0000) by (nonlinear_arith) requires space * (nxl + 1) <= 0x1000_0000;
        }
        let ext: Vec<i128> = crate::agent::aggregation::scan::accumulator_tree_merge::tbuf_i128(space * nxl);
        tasks.push(FTask { plan: plan.clone(), kn: kn.clone(), rp: rp.clone(), n, lo, hi, sel, wrap, stk, sst, gix, bv, bs,
            fast, sw64, bv64, cnt, rep, sum, msc, lanes, xj: xj.clone(), xm: xm.clone(), ext });
        q = q + 1;
    }
    let ghost ts = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { return None; },
    };
    // the tasks' accumulators in row order, merged pairwise on worker tasks
    let ghost bnd = Seq::new((nt + 1) as nat, |x: int| chunk_lo(x, size as int, nt as int, n as int));
    let mut outs = outs;
    let mut cur: Vec<(Vec<i64>, Vec<u32>, Vec<i128>, Vec<u32>, Vec<i128>)> = Vec::with_capacity(nt);
    let mut t: usize = 0;
    while t < nt
        invariant
            2 <= nt <= MAX_WORKERS,
            size * nt <= n,
            n < NULL_ID,
            t <= nt,
            plan_wf(gp),
            *p == gp,
            outs@.len() + t == nt,
            ts.len() == nt,
            bnd.len() == nt + 1,
            forall|x: int| 0 <= x <= nt ==> #[trigger] bnd[x] == chunk_lo(x, size as int, nt as int, n as int),
            forall|x: int| 0 <= x < outs@.len() ==> ts[x + t].post(#[trigger] outs@[x]),
            forall|x: int| 0 <= x < nt ==> *(#[trigger] ts[x]).plan == gp && *ts[x].kn == gk
                && (*ts[x].xj)@ == gxj && (*ts[x].xm)@ == xmr@
                && ts[x].lo as int == chunk_lo(x, size as int, nt as int, n as int)
                && ts[x].hi as int == chunk_lo(x + 1, size as int, nt as int, n as int),
            cur@.len() == t,
            forall|x: int| 0 <= x < t ==> crate::agent::aggregation::scan::accumulator_tree_merge::acc_of(gp, gxj, xmr@, fsel_rows(gk, bnd[x], bnd[x + 1]),
                #[trigger] cur@[x]),
        decreases nt - t,
    {
        let ghost o0 = outs@;
        let o = outs.remove(0);
        proof {
            assert(o == o0[0]);
            assert(ts[t as int].post(o));
            assert forall|x: int| 0 <= x < outs@.len() implies ts[x + (t + 1)].post(#[trigger] outs@[x]) by {
                assert(outs@[x] == o0[x + 1]);
                assert(ts[(x + 1) + t].post(o0[x + 1]));
            }
        }
        let (c0, r0, s0, m0, e0, ok) = o;
        if !ok {
            return None;
        }
        let ghost c1 = cur@;
        cur.push((c0, r0, s0, m0, e0));
        proof {
            assert forall|x: int| 0 <= x < t + 1 implies crate::agent::aggregation::scan::accumulator_tree_merge::acc_of(gp, gxj, xmr@,
                fsel_rows(gk, bnd[x], bnd[x + 1]), #[trigger] cur@[x]) by {
                if x < t {
                    assert(cur@[x] == c1[x]);
                }
            }
        }
        t = t + 1;
    }
    proof {
        assert(crate::agent::aggregation::scan::accumulator_tree_merge::bnd_ok(bnd, nt as int, n as int)) by {
            assert(bnd[0] == 0);
            assert(bnd[nt as int] == n);
            assert forall|x: int| 0 <= x <= nt implies 0 <= #[trigger] bnd[x] <= n by {
                if x < nt {
                    lemma_chunk(x, size as int, nt as int, n as int);
                }
            }
            assert forall|x: int| 0 <= x < nt implies #[trigger] bnd[x] <= bnd[x + 1] by {
                lemma_chunk(x, size as int, nt as int, n as int);
            }
        }
    }
    proof {
        assert(gxj.len() == nxl);
        assert(space * (nxl + 1) <= 0x1000_0000);
        assert(space * nxl <= 0x1000_0000) by (nonlinear_arith) requires space * (nxl + 1) <= 0x1000_0000;
    }
    crate::agent::aggregation::scan::accumulator_tree_merge::tree_merge(plan, xm, cur, per + space * nxl, dispatch, Ghost(gxj), Ghost(gk), Ghost(bnd), Ghost(n as int))
}

// =========================================================================================== the table's selected rows

proof fn lemma_rows_sem<'a, 'b>(db: Database, env: &Env<'a, 'b>, t: usize, p: GPlan, kv: Seq<Expr>, av: Seq<Agg>,
    l: Seq<u32>, rows: Seq<Row>)
    requires
        one_env(db, env, t),
        plan_wf(p),
        binds(db, env_dom(db, env), env_rowf(db, env), p, kv, av),
        hgood(p, l),
        forall|q: int| 0 <= q < l.len() ==> (#[trigger] l[q] as int) < db.tables[t as int].len(),
        rows == trows(db, t as int, l),
    ensures
        keys_of(db, svals_view(env.ctx@), rows, kv, av).len() == l.len(),
        gargs_of(db, svals_view(env.ctx@), rows, kv, av).len() == l.len(),
        forall|q: int| 0 <= q < l.len() ==> #[trigger] group_input(db, svals_view(env.ctx@) + rows[q], kv, av)
            == Ok::<(Row, Row), SqlError>((krow(p, rt(l[q])), arow(p, rt(l[q])))),
        forall|q: int| 0 <= q < l.len() ==> #[trigger] agg_args(db, svals_view(env.ctx@) + rows[q], av)
            == Ok::<Row, SqlError>(arow(p, rt(l[q]))),
        forall|q: int| 0 <= q < l.len() ==> #[trigger] keys_of(db, svals_view(env.ctx@), rows, kv, av)[q] == krow(p, rt(l[q])),
        forall|q: int| 0 <= q < l.len() ==> #[trigger] gargs_of(db, svals_view(env.ctx@), rows, kv, av)[q] == arow(p, rt(l[q])),
{
    hide(group_input);
    hide(agg_args);
    let c = svals_view(env.ctx@);
    let dom = env_dom(db, env);
    let rowf = env_rowf(db, env);
    assert forall|q: int| #![trigger l[q]] 0 <= q < l.len() implies group_input(db, c + rows[q], kv, av)
        == Ok::<(Row, Row), SqlError>((krow(p, rt(l[q])), arow(p, rt(l[q]))))
        && agg_args(db, c + rows[q], av) == Ok::<Row, SqlError>(arow(p, rt(l[q])))
        && keys_of(db, c, rows, kv, av)[q] == krow(p, rt(l[q]))
        && gargs_of(db, c, rows, kv, av)[q] == arow(p, rt(l[q])) by {
        let x = l[q];
        lemma_one_row(db, env, t, x);
        assert(dom(rt(x)));
        assert(good(p, rt(l[q])));
        lemma_row_sem(db, dom, rowf, p, kv, av, rt(x));
        assert(rowf(rt(x)) == c + rows[q]);
        assert(keys_of(db, c, rows, kv, av)[q] == crate::engine_link::congruence::group_key(db, c, kv, av)(rows[q]));
        assert(gargs_of(db, c, rows, kv, av)[q] == crate::engine_link::congruence::group_args(db, c, kv, av)(rows[q]));
    }
}

pub proof fn lemma_hcell_prefix(p: GPlan, l: Seq<u32>, g: int, j: int, ks: Seq<Row>, args: Seq<Row>, k: Row, r: int)
    requires
        plan_wf(p),
        0 <= j < p.na,
        ks.len() == args.len(),
        ks.len() == l.len(),
        0 <= r <= ks.len(),
        hgood(p, l),
        forall|q: int| 0 <= q < ks.len() ==> #[trigger] row_not_distinct(ks[q], k) == (gidx(p, rt(l[q])) == g),
        forall|q: int| 0 <= q < ks.len() ==> (#[trigger] args[q])[j] == aval(p, j, rt(l[q])),
    ensures
        dcell(p.ops@[j], p.sc@[j] as nat, hcnt(p, l.take(r), g), hsum(p, l.take(r), g, j), hmsc(p, l.take(r), g, j),
            column(group_members(ks.take(r), args.take(r), k), j)),
    decreases r,
{
    if r == 0 {
        assert(ks.take(0).len() == 0);
        assert(l.take(0) =~= Seq::<u32>::empty());
        assert(column(group_members(ks.take(0), args.take(0), k), j) =~= Seq::<Val>::empty());
        lemma_dcell_empty(p.ops@[j], p.sc@[j] as nat);
    } else {
        lemma_hcell_prefix(p, l, g, j, ks, args, k, r - 1);
        crate::agent::aggregation::general_group_by::lemma_members_step(ks, args, r - 1, k);
        let m0 = group_members(ks.take(r - 1), args.take(r - 1), k);
        let x = l[r - 1];
        let t = rt(x);
        assert(l.take(r) =~= l.take(r - 1).push(x));
        lemma_hpush(p, l.take(r - 1), x, g, j);
        assert(good(p, rt(l[r - 1])));
        if row_not_distinct(ks[r - 1], k) {
            crate::agent::aggregation::general_group_by::lemma_column_push(m0, args[r - 1], j);
            assert(hing(p, g, x));
            let op = p.ops@[j];
            let v = aval(p, j, t);
            assert(args[r - 1][j] == v);
            if op != 0 {
                assert(ax_spec(p.args@[j], t) is Some);
                if op == 2 {
                    lemma_ax_typed(p.args@[j], false, 0, t);
                } else if op == 3 {
                    lemma_ax_typed(p.args@[j], true, p.sc@[j] as nat, t);
                }
            }
            lemma_dcell_step(op, p.sc@[j] as nat, hcnt(p, l.take(r - 1), g), hsum(p, l.take(r - 1), g, j),
                hmsc(p, l.take(r - 1), g, j), column(m0, j), v, al(p, j, t), asc(p, j, t));
        } else {
            assert(!hing(p, g, x));
        }
    }
}

// =========================================================================================== output rows

/// One row per non-empty group of the selection `l` (rows `rows`), in dense index order (`None`: a value outside
/// the representation). If the rows are a bag-equal outcome of `input`, the output is one of the GROUP BY's.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
fn group_out<'a, 'b>(p: &GPlan, env: &Env<'a, 'b>, t: usize, keys: &'a Vec<EExpr>, aggs: &Vec<EAgg>, cnt: &Vec<i64>,
    rep: &Vec<u32>, sum: &Vec<i128>, msc: &Vec<u32>, xj: &Vec<usize>, xm: &Vec<bool>, xix: &Vec<usize>, ext: &Vec<i128>,
    Ghost(db): Ghost<Database>, Ghost(c): Ghost<Row>, Ghost(l): Ghost<Seq<u32>>, Ghost(rows): Ghost<Seq<Row>>,
    Ghost(input): Ghost<Query>) -> (r: Option<MRel<'a>>)
    requires
        one_env(db, env, t),
        c == svals_view(env.ctx@),
        rows == trows(db, t as int, l),
        forall|q: int| 0 <= q < l.len() ==> (#[trigger] l[q] as int) < db.tables[t as int].len(),
        forall|i: int| 0 <= i < p.nk ==> #[trigger] kcompiled(db, env_dom(db, env), env_rowf(db, env), view_expr(keys@[i]), p.keys@[i]),
        xplan_ok(*p, xj@, xm@),
        xok(*p, xj@, xm@, l, ext@),
        xix@.len() == p.na,
        forall|j: int| 0 <= j < p.na && (view_agg(aggs@[j]) is Min || view_agg(aggs@[j]) is Max) ==>
            (#[trigger] xix@[j]) < xj@.len() && xj@[xix@[j] as int] == j && xm@[xix@[j] as int] == (view_agg(aggs@[j]) is Max),
        forall|j: int| 0 <= j < p.na && xix@[j] < xj@.len() ==> #[trigger] view_agg(aggs@[j]) is Min || view_agg(aggs@[j]) is Max,
        plan_wf(*p),
        hacc_ok(*p, l, cnt@, rep@, sum@, msc@),
        hgood(*p, l),
        l.len() < NULL_ID,
        rows.len() == l.len(),
        p.nk == keys@.len(),
        p.na == aggs@.len(),
        forall|j: int| 0 <= j < p.na ==> #[trigger] agg_op(xview(view_agg(aggs@[j])), p.ops@[j]),
        forall|q: int| 0 <= q < l.len() ==> #[trigger] group_input(db, c + rows[q], view_exprs(keys@), view_aggs(aggs@))
            == Ok::<(Row, Row), SqlError>((krow(*p, rt(l[q])), arow(*p, rt(l[q])))),
        keys_of(db, c, rows, view_exprs(keys@), view_aggs(aggs@)).len() == l.len(),
        gargs_of(db, c, rows, view_exprs(keys@), view_aggs(aggs@)).len() == l.len(),
        forall|q: int| 0 <= q < l.len() ==> #[trigger] keys_of(db, c, rows, view_exprs(keys@), view_aggs(aggs@))[q] == krow(*p, rt(l[q])),
        forall|q: int| 0 <= q < l.len() ==> #[trigger] gargs_of(db, c, rows, view_exprs(keys@), view_aggs(aggs@))[q] == arow(*p, rt(l[q])),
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
    // the number of non-empty groups: each output column is allocated once at its final size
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
    // the output columns, one value pushed per non-empty group (no row vectors)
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
    // a group's key integers from its dense index (no read of its representative row)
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
            dg@.len() == nk,
            *p == gp,
            space == gp.space,
            nk == gp.nk,
            na == gp.na,
            w == nk + na,
            na == aggs@.len(),
            nk == keys@.len(),
            n < NULL_ID,
            n == l.len(),
            tup@.len() == 1,
            g <= space,
            hacc_ok(gp, l, cnt@, rep@, sum@, msc@),
            hgood(gp, l),
            space * na <= 0x1000_0000,
            ks.len() == n,
            gargs.len() == n,
            forall|q: int| 0 <= q < n ==> #[trigger] ks[q] == krow(gp, rt(l[q])),
            forall|q: int| 0 <= q < n ==> #[trigger] gargs[q] == arow(gp, rt(l[q])),
            forall|j: int| 0 <= j < na ==> #[trigger] av[j] == view_agg(aggs@[j]),
            forall|j: int| 0 <= j < na ==> #[trigger] agg_op(xview(view_agg(aggs@[j])), gp.ops@[j]),
            av.len() == na,
            one_env(db, env, t),
            rows == trows(db, t as int, l),
            forall|q: int| 0 <= q < l.len() ==> (#[trigger] l[q] as int) < db.tables[t as int].len(),
            forall|i: int| 0 <= i < nk ==> #[trigger] kcompiled(db, env_dom(db, env), env_rowf(db, env), view_expr(keys@[i]), gp.keys@[i]),
            xplan_ok(gp, xj@, xm@),
            xok(gp, xj@, xm@, l, ext@),
            xix@.len() == na,
            forall|j: int| 0 <= j < na && (view_agg(aggs@[j]) is Min || view_agg(aggs@[j]) is Max) ==>
                (#[trigger] xix@[j]) < xj@.len() && xj@[xix@[j] as int] == j && xm@[xix@[j] as int] == (view_agg(aggs@[j]) is Max),
            forall|j: int| 0 <= j < na && xix@[j] < xj@.len() ==> #[trigger] view_agg(aggs@[j]) is Min || view_agg(aggs@[j]) is Max,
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
                        // a key whose values the plan does not hold: evaluated on the representative row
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
            // the members of this group: exactly the selected rows of its dense index
            proof {
                assert forall|q: int| 0 <= q < ks.len() implies
                    #[trigger] row_not_distinct(ks[q], kr) == (gidx(gp, rt(l[q])) == g as int) by {
                    assert(good(gp, rt(l[q])));
                    lemma_key_match(gp, rt(l[q]), rt0);
                }
            }
            let mut j: usize = 0;
            while j < na
                invariant
                    plan_wf(gp),
                    *p == gp,
                    nk == gp.nk,
                    na == gp.na,
                    w == nk + na,
                    g < space,
                    space == gp.space,
                    n == l.len(),
                    hacc_ok(gp, l, cnt@, rep@, sum@, msc@),
                    hgood(gp, l),
                    space * na <= 0x1000_0000,
                    ks.len() == n,
                    gargs.len() == n,
                    forall|q: int| 0 <= q < n ==> #[trigger] gargs[q] == arow(gp, rt(l[q])),
                    forall|q: int| 0 <= q < ks.len() ==> #[trigger] row_not_distinct(ks[q], kr) == (gidx(gp, rt(l[q])) == g as int),
                    forall|jj: int| 0 <= jj < na ==> #[trigger] av[jj] == view_agg(aggs@[jj]),
                    forall|jj: int| 0 <= jj < na ==> #[trigger] agg_op(xview(view_agg(aggs@[jj])), gp.ops@[jj]),
                    av.len() == na,
                    na == aggs@.len(),
                    j <= na,
                    cnt@[g as int] > 0,
                    xplan_ok(gp, xj@, xm@),
                    xok(gp, xj@, xm@, l, ext@),
                    xix@.len() == na,
                    forall|jj: int| 0 <= jj < na && (view_agg(aggs@[jj]) is Min || view_agg(aggs@[jj]) is Max) ==>
                        (#[trigger] xix@[jj]) < xj@.len() && xj@[xix@[jj] as int] == jj && xm@[xix@[jj] as int] == (view_agg(aggs@[jj]) is Max),
                    forall|jj: int| 0 <= jj < na && xix@[jj] < xj@.len() ==> #[trigger] view_agg(aggs@[jj]) is Min || view_agg(aggs@[jj]) is Max,
                    row@.len() == nk + j,
                    svals_ok(row@),
                    forall|y: int| 0 <= y < nk ==> (#[trigger] row@[y])@ == kr[y],
                    forall|jj: int| 0 <= jj < j ==> agg_value(av[jj], column(group_members(ks, gargs, kr), jj))
                        == Ok::<Val, SqlError>((#[trigger] row@[nk + jj])@),
                decreases na - j,
            {
                proof {
                    lemma_grid(g as int, j as int, na as int, space as int);
                    assert forall|q: int| 0 <= q < ks.len() implies (#[trigger] gargs[q])[j as int] == aval(gp, j as int, rt(l[q])) by {
                        assert(gargs[q] == arow(gp, rt(l[q])));
                    }
                    lemma_hcell_prefix(gp, l, g as int, j as int, ks, gargs, kr, n as int);
                    assert(ks.take(n as int) =~= ks);
                    assert(gargs.take(n as int) =~= gargs);
                    assert(l.take(n as int) =~= l);
                    lemma_hcnt_bound(gp, l, g as int);
                    assert(cnt@[g as int] as int == hcnt(gp, l, g as int));
                    assert(sum@[cix(g as int, j as int, na as int)] as int == hsum(gp, l, g as int, j as int));
                    assert(msc@[cix(g as int, j as int, na as int)] as int == hmsc(gp, l, g as int, j as int));
                    assert(agg_op(xview(av[j as int]), gp.ops@[j as int]));
                }
                let y = g * na + j;
                let nx = xj.len();
                let xe = xix[j];
                let v = if xe < nx {
                    // MIN / MAX: the group's extreme coefficient, of the argument's one type
                    proof {
                        assert(av[j as int] is Min || av[j as int] is Max);
                        assert(xj@[xe as int] == j);
                    }
                    match ext_value(p, xj, xm, ext, g, xe, Ghost(l), Ghost(ks), Ghost(gargs), Ghost(kr), Ghost(av[j as int])) {
                        Some(v) => v,
                        None => { return None; },
                    }
                } else {
                    proof {
                        assert(xview(av[j as int]) == av[j as int]);
                    }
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
        } else {
            proof {
                assert forall|g2: int| 0 <= g2 < g + 1 && cnt@[g2] > 0 implies exists|o: int| 0 <= o < pos.len() && #[trigger] pos[o] == g2 by {
                    assert(g2 != g as int);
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
        assert(crate::agent::aggregation::general_group_by::rows_tagged(ks, n as int, tags)) by {
            assert forall|q: int, i: int| 0 <= q < n && 0 <= i < tags.len() implies
                crate::agent::values::sql_values::has_tag(#[trigger] ks[q][i], tags[i]) by {
                let tq = rt(l[q]);
                assert(good(gp, tq));
                assert(kf_int(gp.keys@[i], tq) is Some);
                lemma_kf_rng(gp.keys@[i], tq);
                lemma_kf_tag(gp.keys@[i], kf_int(gp.keys@[i], tq)->Some_0);
            }
        }
        assert forall|o: int| 0 <= o < np implies #[trigger] crate::engine_link::order_free::aggs_order_free(av, group_members(ks, gargs, outkeys[o])) by {
            assert forall|j: int| 0 <= j < av.len() implies #[trigger] crate::engine_link::order_free::agg_order_free(av[j], column(group_members(ks, gargs, outkeys[o]), j)) by {
                if xix@[j] < xj@.len() {
                    let e = xix@[j] as int;
                    let x = rep@[pos[o]];
                    assert(hing(gp, pos[o], x));
                    assert forall|q: int| 0 <= q < ks.len() implies #[trigger] row_not_distinct(ks[q], outkeys[o]) == (gidx(gp, rt(l[q])) == pos[o]) by {
                        assert(good(gp, rt(l[q])));
                        lemma_key_match(gp, rt(l[q]), rt(x));
                    }
                    assert forall|q: int| 0 <= q < ks.len() implies (#[trigger] gargs[q])[j] == aval(gp, j, rt(l[q])) by {
                        assert(gargs[q] == arow(gp, rt(l[q])));
                    }
                    lemma_xcell_prefix(gp, xj@, xm@, e, l, pos[o], ks, gargs, outkeys[o], n as int);
                    assert(ks.take(n as int) =~= ks);
                    assert(gargs.take(n as int) =~= gargs);
                    match gp.args@[j] {
                        AExpr::N(ne, ty) => {
                            crate::agent::aggregation::scan::min_max_accumulators::lemma_xorder_free(av[j], ty, column(group_members(ks, gargs, outkeys[o]), j));
                        },
                        _ => {},
                    }
                } else {
                    assert(xview(av[j]) == av[j]);
                    assert(agg_op(av[j], gp.ops@[j]));
                }
            }
        }
        if bag_ok(db, c, input, rows) {
            assert forall|q: int| 0 <= q < rows.len() implies #[trigger] group_input(db, c + rows[q], kv, av) is Ok by {}
            lemma_group_link(db, c, rows, input, kv, av, tags, outkeys, aggrows, mrel_rows(&m));
        }
    }
    Some(m)
}

#[verifier::spinoff_prover]
fn ext_value(p: &GPlan, xj: &Vec<usize>, xm: &Vec<bool>, ext: &Vec<i128>, g: usize, e: usize, Ghost(l): Ghost<Seq<u32>>,
    Ghost(ks): Ghost<Seq<Row>>, Ghost(args): Ghost<Seq<Row>>, Ghost(k): Ghost<Row>, Ghost(a): Ghost<Agg>)
    -> (r: Option<SVal<'static>>)
    requires
        plan_wf(*p),
        xplan_ok(*p, xj@, xm@),
        xok(*p, xj@, xm@, l, ext@),
        e < xj@.len(),
        g < p.space,
        hcnt(*p, l, g as int) > 0,
        hgood(*p, l),
        ks.len() == args.len(),
        ks.len() == l.len(),
        (a is Min || a is Max) && xm@[e as int] == (a is Max),
        forall|q: int| 0 <= q < ks.len() ==> #[trigger] row_not_distinct(ks[q], k) == (gidx(*p, rt(l[q])) == g as int),
        forall|q: int| 0 <= q < ks.len() ==> (#[trigger] args[q])[xj@[e as int] as int] == aval(*p, xj@[e as int] as int, rt(l[q])),
    ensures
        r matches Some(v) ==> agg_value(a, column(group_members(ks, args, k), xj@[e as int] as int)) == Ok::<Val, SqlError>(v@)
            && sval_ok(v),
{
    let nx = xj.len();
    let j = xj[e];
    proof {
        lemma_grid(g as int, e as int, nx as int, p.space as int);
        assert(p.space * nx <= 0x1000_0000) by (nonlinear_arith) requires p.space * (nx + 1) <= 0x1000_0000;
        assert(xcol_ok(*p, xj@, xm@, e as int, l, ext@));
        lemma_xcell_prefix(*p, xj@, xm@, e as int, l, g as int, ks, args, k, l.len() as int);
        assert(ks.take(l.len() as int) =~= ks);
        assert(args.take(l.len() as int) =~= args);
        assert(l.take(l.len() as int) =~= l);
        lemma_hext_none(*p, j as int, xm@[e as int], l, g as int);
    }
    let cv = ext[g * nx + e];
    match &p.args[j] {
        AExpr::N(_, ty) => match ty {
            NTy::Int => {
                if cv < -0x8000_0000_0000_0000i128 || cv > 0x7fff_ffff_ffff_ffffi128 {
                    return None;
                }
                Some(SVal::Int(cv as i64))
            },
            NTy::Num(sc) => Some(SVal::Num(cv, *sc)),
        },
        _ => None,
    }
}

/// The one row of the aggregation (no key, one group) over the selection `l`.
#[verifier::spinoff_prover]
fn agg_out<'a>(p: &GPlan, aggs: &Vec<EAgg>, cnt: &Vec<i64>, rep: &Vec<u32>, sum: &Vec<i128>, msc: &Vec<u32>,
    Ghost(db): Ghost<Database>, Ghost(c): Ghost<Row>, Ghost(l): Ghost<Seq<u32>>, Ghost(rows): Ghost<Seq<Row>>,
    Ghost(input): Ghost<Query>) -> (r: Option<MRel<'a>>)
    requires
        plan_wf(*p),
        p.nk == 0,
        p.space == 1,
        hacc_ok(*p, l, cnt@, rep@, sum@, msc@),
        hgood(*p, l),
        l.len() < NULL_ID,
        rows.len() == l.len(),
        p.na == aggs@.len(),
        forall|j: int| 0 <= j < p.na ==> #[trigger] agg_op(view_agg(aggs@[j]), p.ops@[j]),
        forall|q: int| 0 <= q < l.len() ==> #[trigger] agg_args(db, c + rows[q], view_aggs(aggs@))
            == Ok::<Row, SqlError>(arow(*p, rt(l[q]))),
        keys_of(db, c, rows, Seq::<Expr>::empty(), view_aggs(aggs@)).len() == l.len(),
        gargs_of(db, c, rows, Seq::<Expr>::empty(), view_aggs(aggs@)).len() == l.len(),
        forall|q: int| 0 <= q < l.len() ==> #[trigger] keys_of(db, c, rows, Seq::<Expr>::empty(), view_aggs(aggs@))[q] == krow(*p, rt(l[q])),
        forall|q: int| 0 <= q < l.len() ==> #[trigger] gargs_of(db, c, rows, Seq::<Expr>::empty(), view_aggs(aggs@))[q] == arow(*p, rt(l[q])),
    ensures
        r matches Some(m) ==> {
            &&& mrel_wf(&m)
            &&& m.width == aggs@.len()
            &&& bag_ok(db, c, input, rows) ==> bag_ok(db, c, Query::Aggregate { aggs: view_aggs(aggs@), input: Box::new(input) },
                    mrel_rows(&m))
        },
{
    let ghost kv = Seq::<Expr>::empty();
    let ghost av = view_aggs(aggs@);
    let ghost gp = *p;
    let ghost n = l.len();
    proof {
        lemma_view_aggs_index(aggs@);
    }
    let na = p.na;
    let ghost ks = keys_of(db, c, rows, kv, av);
    let ghost gargs = gargs_of(db, c, rows, kv, av);
    let ghost args_r = crate::agent::aggregation::general_group_by::args_of(db, c, rows, av);
    let ghost e0 = Seq::<Val>::empty();
    proof {
        assert forall|q: int| 0 <= q < n implies #[trigger] ks[q] == e0 by {
            assert(ks[q] == krow(gp, rt(l[q])));
            assert(krow(gp, rt(l[q])) =~= e0);
        }
        assert forall|q: int| 0 <= q < ks.len() implies #[trigger] row_not_distinct(ks[q], e0) == (gidx(gp, rt(l[q])) == 0) by {
            assert(ks[q] == e0);
            assert(digs(gp, rt(l[q])) =~= Seq::<int>::empty());
        }
        lemma_members_all(ks, gargs, e0, n as int);
        assert(ks.take(n as int) =~= ks);
        assert(gargs.take(n as int) =~= gargs);
        assert(args_r =~= gargs) by {
            assert forall|q: int| 0 <= q < n implies args_r[q] == gargs[q] by {
                assert(agg_args(db, c + rows[q], av) == Ok::<Row, SqlError>(arow(gp, rt(l[q]))));
            }
        }
    }
    let mut out: Vec<Vec<SVal<'a>>> = Vec::with_capacity(na);
    let mut j: usize = 0;
    while j < na
        invariant
            plan_wf(gp),
            *p == gp,
            na == gp.na,
            gp.space == 1,
            n == l.len(),
            hacc_ok(gp, l, cnt@, rep@, sum@, msc@),
            hgood(gp, l),
            ks.len() == n,
            gargs.len() == n,
            gargs == args_r,
            group_members(ks, gargs, e0) == gargs,
            forall|q: int| 0 <= q < n ==> #[trigger] gargs[q] == arow(gp, rt(l[q])),
            forall|q: int| 0 <= q < ks.len() ==> #[trigger] row_not_distinct(ks[q], e0) == (gidx(gp, rt(l[q])) == 0),
            forall|jj: int| 0 <= jj < na ==> #[trigger] av[jj] == view_agg(aggs@[jj]),
            forall|jj: int| 0 <= jj < na ==> #[trigger] agg_op(view_agg(aggs@[jj]), gp.ops@[jj]),
            av.len() == na,
            na == aggs@.len(),
            j <= na,
            out@.len() == j,
            forall|jj: int| 0 <= jj < j ==> (#[trigger] out@[jj])@.len() == 1
                && agg_value(av[jj], column(args_r, jj)) == Ok::<Val, SqlError>(out@[jj]@[0]@) && sval_ok(out@[jj]@[0]),
        decreases na - j,
    {
        proof {
            lemma_grid(0, j as int, na as int, 1);
            assert forall|q: int| 0 <= q < ks.len() implies (#[trigger] gargs[q])[j as int] == aval(gp, j as int, rt(l[q])) by {
                assert(gargs[q] == arow(gp, rt(l[q])));
            }
            lemma_hcell_prefix(gp, l, 0, j as int, ks, gargs, e0, n as int);
            lemma_hcnt_bound(gp, l, 0);
            assert(ks.take(n as int) =~= ks);
            assert(gargs.take(n as int) =~= gargs);
            assert(l.take(n as int) =~= l);
            assert(cnt@[0] as int == hcnt(gp, l, 0));
            assert(sum@[cix(0, j as int, na as int)] as int == hsum(gp, l, 0, j as int));
            assert(msc@[cix(0, j as int, na as int)] as int == hmsc(gp, l, 0, j as int));
            assert(agg_op(av[j as int], gp.ops@[j as int]));
            assert(cix(0, j as int, na as int) == j as int);
        }
        let v = match fin_value(&aggs[j], p.ops[j], cnt[0], sum[j], msc[j], p.sc[j], &p.pw, Ghost(column(args_r, j as int))) {
            Some(v) => v,
            None => { return None; },
        };
        let mut col: Vec<SVal<'a>> = Vec::with_capacity(1);
        col.push(v);
        out.push(col);
        j = j + 1;
    }
    let m = MRel { width: na, len: 1, cols: out };
    proof {
        let fin = |g: int, jj: int| column(args_r, jj);
        assert forall|jj: int| 0 <= jj < av.len() implies #[trigger] crate::engine_link::order_free::agg_order_free(av[jj], fin(0, jj)) by {
            assert(agg_op(av[jj], gp.ops@[jj]));
        }
        assert forall|q: int| 0 <= q < rows.len() implies #[trigger] agg_args(db, c + rows[q], av) is Ok by {}
        if bag_ok(db, c, input, rows) {
            crate::agent::aggregation::general_group_by::lemma_aggregate_out(db, c, rows, input, av, args_r, fin, &m);
        }
        assert(mrel_wf(&m)) by {
            assert forall|cc: int, i: int| 0 <= cc < m.width && 0 <= i < m.len implies sval_ok(#[trigger] m.cols@[cc]@[i]) by {}
        }
    }
    Some(m)
}

// =========================================================================================== planning

/// The input's shape: base table `t` under the optional WHERE.
pub open spec fn in_shape<'a>(q: Query, pred_opt: Option<&'a EPred>, t: usize) -> bool {
    match pred_opt {
        Some(pr) => q == Query::Filter { pred: view_pred(*pr), input: Box::new(Query::Table(t as nat)) },
        None => q == Query::Table(t as nat),
    }
}

/// Fused GROUP BY (`keys` given) or aggregation (no keys) of `aggs` over `input`, a base table with an optional
/// WHERE (`None`: not this path: another input, a conjunct without a kernel, a key without a bound, a selected row
/// outside the plan's domain).
pub fn fscan<'a>(input: &'a EQuery, ctx: &Vec<SVal<'a>>, tabs: &Tables, keys: Option<&'a Vec<EExpr>>, aggs: &'a Vec<EAgg>,
    workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>) -> (r: Option<MRel<'a>>)
    requires
        1 <= workers <= MAX_WORKERS,
        tables_ok(tabs, db),
        svals_ok(ctx@),
    ensures
        r matches Some(m) ==> mrel_wf(&m) && m.width == klen(keys) + aggs@.len()
            && bag_ok(db, svals_view(ctx@), group_query(kviews(keys), view_aggs(aggs@), view_query(*input)), mrel_rows(&m)),
{
    // GROUP BY with one COUNT(DISTINCT e) of a dictionary column: per-task bitmaps beside the fused scan (scan_count_distinct)
    match keys {
        Some(ks) => {
            if crate::agent::aggregation::count_distinct::count_distinct_with_aggregates::distinct_slot(aggs).is_some() {
                return crate::agent::aggregation::count_distinct::scan_count_distinct::fscan_cd(input, ctx, tabs, ks, aggs, workers, dispatch, Ghost(db));
            }
        },
        None => {},
    }
    match input {
        EQuery::Filter { pred, input: inner } => match &**inner {
            EQuery::Table(t) => {
                proof {
                    assert(view_query(**inner) == Query::Table(*t as nat));
                    assert(in_shape(view_query(*input), Some(pred), *t));
                }
                // sampled key ranges first; exact ones when a selected row fell outside them
                let mut retry = false;
                let r = fscan_t(input, Some(pred), *t, ctx, tabs, keys, aggs, workers, dispatch, false, &mut retry, Ghost(db));
                if r.is_some() || !retry {
                    return r;
                }
                fscan_t(input, Some(pred), *t, ctx, tabs, keys, aggs, workers, dispatch, true, &mut retry, Ghost(db))
            },
            _ => None,
        },
        EQuery::Table(t) => {
            proof {
                assert(in_shape(view_query(*input), None, *t));
            }
            let mut retry = false;
            let r = fscan_t(input, None, *t, ctx, tabs, keys, aggs, workers, dispatch, false, &mut retry, Ghost(db));
            if r.is_some() || !retry {
                return r;
            }
            fscan_t(input, None, *t, ctx, tabs, keys, aggs, workers, dispatch, true, &mut retry, Ghost(db))
        },
        _ => None,
    }
}

/// The aggregates with MIN / MAX taken as COUNT of their arguments (`computed_key_group_by::xview`).
pub open spec fn xviews(av: Seq<Agg>) -> Seq<Agg> {
    Seq::new(av.len(), |j: int| xview(av[j]))
}

/// MIN / MAX read their arguments as COUNT does: the aggregate arguments of a row are the same.
#[verifier::spinoff_prover]
proof fn lemma_xview_row(db: Database, env: Row, kv: Seq<Expr>, av: Seq<Agg>)
    ensures
        agg_args(db, env, av) == agg_args(db, env, xviews(av)),
        group_input(db, env, kv, av) == group_input(db, env, kv, xviews(av)),
{
    let av2 = xviews(av);
    assert(agg_arg_results(db, env, av) =~= agg_arg_results(db, env, av2)) by {
        assert forall|j: int| 0 <= j < av.len() implies #[trigger] agg_arg_results(db, env, av)[j] == agg_arg_results(db, env, av2)[j] by {
            assert(av2[j] == xview(av[j]));
        }
    }
}

proof fn lemma_xview_inputs(db: Database, c: Row, rows: Seq<Row>, kv: Seq<Expr>, av: Seq<Agg>)
    ensures
        forall|q: int| 0 <= q < rows.len() ==> #[trigger] group_input(db, c + rows[q], kv, av) == group_input(db, c + rows[q], kv, xviews(av)),
        forall|q: int| 0 <= q < rows.len() ==> #[trigger] agg_args(db, c + rows[q], av) == agg_args(db, c + rows[q], xviews(av)),
        keys_of(db, c, rows, kv, av) == keys_of(db, c, rows, kv, xviews(av)),
        gargs_of(db, c, rows, kv, av) == gargs_of(db, c, rows, kv, xviews(av)),
{
    hide(group_input);
    hide(agg_args);
    let av2 = xviews(av);
    assert forall|q: int| 0 <= q < rows.len() implies #[trigger] group_input(db, c + rows[q], kv, av) == group_input(db, c + rows[q], kv, av2) by {
        lemma_xview_row(db, c + rows[q], kv, av);
    }
    assert forall|q: int| 0 <= q < rows.len() implies #[trigger] agg_args(db, c + rows[q], av) == agg_args(db, c + rows[q], av2) by {
        lemma_xview_row(db, c + rows[q], kv, av);
    }
    assert(keys_of(db, c, rows, kv, av) =~= keys_of(db, c, rows, kv, av2)) by {
        assert forall|q: int| 0 <= q < rows.len() implies #[trigger] keys_of(db, c, rows, kv, av)[q] == keys_of(db, c, rows, kv, av2)[q] by {
            lemma_xview_row(db, c + rows[q], kv, av);
        }
    }
    assert(gargs_of(db, c, rows, kv, av) =~= gargs_of(db, c, rows, kv, av2)) by {
        assert forall|q: int| 0 <= q < rows.len() implies #[trigger] gargs_of(db, c, rows, kv, av)[q] == gargs_of(db, c, rows, kv, av2)[q] by {
            lemma_xview_row(db, c + rows[q], kv, av);
        }
    }
}

/// The extreme aggregates of a plan compiled with MIN / MAX as COUNT: per extreme its aggregate and kind, per
/// aggregate its extreme (`usize::MAX`: none) (`None`: an extreme whose block evaluation does not give its coefficient).
fn ext_plan(p: &GPlan, aggs: &Vec<EAgg>) -> (r: Option<(Vec<usize>, Vec<bool>, Vec<usize>)>)
    requires
        plan_wf(*p),
        p.na == aggs@.len(),
        forall|j: int| 0 <= j < p.na ==> #[trigger] agg_op(xview(view_agg(aggs@[j])), p.ops@[j]),
        forall|j: int| 0 <= j < p.na && (view_agg(aggs@[j]) is Min || view_agg(aggs@[j]) is Max) ==> #[trigger] p.args@[j] is N,
    ensures
        r matches Some((xj, xm, xix)) ==> {
            &&& xplan_ok(*p, xj@, xm@)
            &&& xix@.len() == p.na
            &&& forall|j: int| 0 <= j < p.na && (view_agg(aggs@[j]) is Min || view_agg(aggs@[j]) is Max) ==>
                    (#[trigger] xix@[j]) < xj@.len() && xj@[xix@[j] as int] == j && xm@[xix@[j] as int] == (view_agg(aggs@[j]) is Max)
            &&& forall|j: int| 0 <= j < p.na && xix@[j] < xj@.len() ==> #[trigger] view_agg(aggs@[j]) is Min || view_agg(aggs@[j]) is Max
        },
{
    let na = p.na;
    let mut xj: Vec<usize> = Vec::new();
    let mut xm: Vec<bool> = Vec::new();
    let mut xix: Vec<usize> = Vec::with_capacity(na);
    let mut j: usize = 0;
    while j < na
        invariant
            plan_wf(*p),
            na == p.na,
            na == aggs@.len(),
            j <= na,
            xj@.len() == xm@.len(),
            xj@.len() <= j,
            xix@.len() == j,
            forall|j2: int| 0 <= j2 < na ==> #[trigger] agg_op(xview(view_agg(aggs@[j2])), p.ops@[j2]),
            forall|j2: int| 0 <= j2 < na && (view_agg(aggs@[j2]) is Min || view_agg(aggs@[j2]) is Max) ==> #[trigger] p.args@[j2] is N,
            forall|e: int| 0 <= e < xj@.len() ==> #[trigger] xj@[e] < j && p.ops@[xj@[e] as int] == 1
                && p.args@[xj@[e] as int] is N
                && match p.args@[xj@[e] as int] {
                    AExpr::N(ne, ty) => match ty {
                        NTy::Int => !p.tnum@[xj@[e] as int],
                        NTy::Num(s) => p.tnum@[xj@[e] as int] && p.tsc@[xj@[e] as int] == s,
                    },
                    _ => false,
                },
            forall|j2: int| 0 <= j2 < j && (view_agg(aggs@[j2]) is Min || view_agg(aggs@[j2]) is Max) ==>
                (#[trigger] xix@[j2]) < xj@.len() && xj@[xix@[j2] as int] == j2 && xm@[xix@[j2] as int] == (view_agg(aggs@[j2]) is Max),
            forall|j2: int| 0 <= j2 < j && xix@[j2] < xj@.len() ==> #[trigger] view_agg(aggs@[j2]) is Min || view_agg(aggs@[j2]) is Max,
            forall|j2: int| 0 <= j2 < j && !(view_agg(aggs@[j2]) is Min || view_agg(aggs@[j2]) is Max) ==> #[trigger] xix@[j2] == usize::MAX,
            na < 0x1000,
        decreases na - j,
    {
        let mx: Option<bool> = match &aggs[j] {
            EAgg::Min(_) => Some(false),
            EAgg::Max(_) => Some(true),
            _ => None,
        };
        match mx {
            Some(m) => {
                proof {
                    assert(agg_op(xview(view_agg(aggs@[j as int])), p.ops@[j as int]));
                }
                let ok = match &p.args[j] {
                    AExpr::N(_, ty) => match ty {
                        NTy::Int => !p.tnum[j],
                        NTy::Num(s) => p.tnum[j] && p.tsc[j] == *s,
                    },
                    _ => false,
                };
                if !ok {
                    return None;
                }
                let e = xj.len();
                xix.push(e);
                xj.push(j);
                xm.push(m);
            },
            None => {
                xix.push(usize::MAX);
            },
        }
        j = j + 1;
    }
    proof {
        assert(xj@.len() < 0x1000);
        assert(p.space * (xj@.len() + 1) <= 0x1000_0000) by (nonlinear_arith)
            requires p.space * (p.na + 1) <= 0x1000_0000, xj@.len() <= p.na, p.space >= 1;
    }
    Some((xj, xm, xix))
}

/// Every key a stored column and every aggregate a COUNT(*) or a plain argument, no extreme (the plans the general
/// grouping takes as fast on one worker).
fn plain_plan(p: &GPlan, xj: &Vec<usize>) -> (r: bool)
    requires plan_wf(*p),
{
    if xj.len() > 0 {
        return false;
    }
    let mut i: usize = 0;
    while i < p.nk
        invariant plan_wf(*p), i <= p.nk,
        decreases p.nk - i,
    {
        match &p.keys[i] {
            KFn::Num { ne, ty } => match ne {
                NExpr::Col { .. } => {},
                _ => { return false; },
            },
            KFn::Dict { .. } | KFn::Date { .. } => {},
            _ => { return false; },
        }
        i = i + 1;
    }
    let mut j: usize = 0;
    while j < p.na
        invariant plan_wf(*p), j <= p.na,
        decreases p.na - j,
    {
        match &p.args[j] {
            AExpr::N(_, _) => {},
            _ => { return false; },
        }
        j = j + 1;
    }
    true
}

#[verifier::spinoff_prover]
fn fscan_t<'a>(input: &'a EQuery, pred_opt: Option<&'a EPred>, t: usize, ctx: &Vec<SVal<'a>>, tabs: &Tables,
    keys: Option<&'a Vec<EExpr>>, aggs: &'a Vec<EAgg>, workers: usize, dispatch: &mut Dispatch, exact: bool, retry: &mut bool,
    Ghost(db): Ghost<Database>)
    -> (r: Option<MRel<'a>>)
    requires
        1 <= workers <= MAX_WORKERS,
        tables_ok(tabs, db),
        svals_ok(ctx@),
        in_shape(view_query(*input), pred_opt, t),
    ensures
        r matches Some(m) ==> mrel_wf(&m) && m.width == klen(keys) + aggs@.len()
            && bag_ok(db, svals_view(ctx@), group_query(kviews(keys), view_aggs(aggs@), view_query(*input)), mrel_rows(&m)),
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
    let nk: usize = match keys { Some(k) => k.len(), None => 0 };
    if na >= 0x1000 || nk >= 0x1000 {
        return None;
    }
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
    // the WHERE: every conjunct total, all of them one kernel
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
    proof {
        assert(kn matches Some(k) ==> kern_wf(k, n as nat) && !has_like(k));
    }
    let rp = sel_plan(&kn, Ghost(n as nat));
    let ghost dom = env_dom(db, &env);
    let ghost rowf = env_rowf(db, &env);
    let lv = env_leaves(&env, Ghost(db));
    // MIN / MAX only with keys (their extremes are kept per group beside the plan, as COUNTs of their arguments)
    let (ops, args, sc) = compile_aggs(aggs, &lv, keys.is_some(), Ghost(db), Ghost(dom), Ghost(rowf))?;
    let ghost av0 = view_aggs(aggs@);
    let ghost av = xviews(av0);
    proof {
        lemma_view_aggs_index(aggs@);
        assert(forall|j: int| 0 <= j < na ==> #[trigger] ops@[j] <= 3) by {
            assert forall|j: int| 0 <= j < na implies #[trigger] ops@[j] <= 3 by {
                assert(agg_op(xview(view_agg(aggs@[j])), ops@[j]));
            }
        }
        assert forall|j: int| 0 <= j < na implies #[trigger] av[j] == xview(view_agg(aggs@[j])) by {}
    }
    let checks: Vec<NExpr> = Vec::new();
    let plan = match keys {
        Some(ks) => {
            let kfs0 = compile_keys_x(ks, &lv, Ghost(db), Ghost(dom), Ghost(rowf))?;
            let ghost gk0 = kfs0@;
            let (kfs, mn, mx, smp) = crate::agent::aggregation::scan::group_key_ranges::key_bounds(&env, t, ks, kfs0, exact, workers, dispatch)?;
            *retry = smp;
            proof {
                assert forall|i: int| 0 <= i < ks@.len() implies kf_wf(#[trigger] kfs@[i])
                    && kcompiled(db, dom, rowf, view_expr(ks@[i]), kfs@[i]) by {
                    assert(kcompiled(db, dom, rowf, view_expr(ks@[i]), gk0[i]));
                    assert(crate::agent::aggregation::scan::group_key_ranges::key_refines(gk0[i], kfs@[i]));
                    assert forall|tup: Seq<u32>| dom(tup) && #[trigger] kf_int(kfs@[i], tup) is Some implies
                        eval_expr(db, rowf(tup), view_expr(ks@[i])) == Ok::<Val, SqlError>(kf_dec(kfs@[i], kf_int(kfs@[i], tup)->Some_0)) by {
                        assert(kf_int(gk0[i], tup) is Some);
                    }
                }
            }
            let (lo, rad, space) = make_radices(&mn, &mx)?;
            if space > 0x1000_0000 / (na + 1) {
                return None;
            }
            proof {
                assert(space * (na + 1) <= 0x1000_0000) by (nonlinear_arith) requires space as int <= 0x1000_0000int / (na as int + 1), na >= 0;
                assert(radseq(rad@, nk as nat) == radseq(rad@, mn@.len()));
            }
            build_plan(nk, kfs, lo, rad, space, na, ops, args, sc, checks)?
        },
        None => {
            let nokeys: Vec<KFn> = Vec::new();
            let nolo: Vec<i128> = Vec::new();
            let norad: Vec<usize> = Vec::new();
            proof {
                assert(radseq(norad@, 0) =~= Seq::<int>::empty());
                assert(prodr(radseq(norad@, 0)) == 1);
            }
            build_plan(0, nokeys, nolo, norad, 1, na, ops, args, sc, checks)?
        },
    };
    let ghost p = plan;
    // the extreme aggregates: every MIN / MAX, of one compiled value of one type
    let (xj, xm, xix) = ext_plan(&plan, aggs)?;
    let nx = xj.len();
    let ghost kv: Seq<Expr> = match keys { Some(ks) => view_exprs(ks@), None => Seq::<Expr>::empty() };
    proof {
        match keys {
            Some(ks) => {
                lemma_view_exprs_index(ks@);
                assert(binds(db, dom, rowf, p, kv, av));
            },
            None => {
                assert(rads(p) =~= Seq::<int>::empty());
                assert(binds(db, dom, rowf, p, kv, av));
            },
        }
    }
    // on one worker only the fast path with many groups (partitions) or few groups (lanes) beats the general path
    let fastp = fast_span(&plan).is_some();
    let many = plan.space >= crate::agent::aggregation::scan::partitioned_accumulation::PMIN_SPACE && fastp && nx == 0;
    let few = plan.space <= crate::agent::aggregation::scan::interleaved_lane_sums::LSPACE && fastp;
    if workers == 1 && keys.is_some() && !many && !few && plain_plan(&plan, &xj) {
        return None;
    }
    // the scan: through partitions for many groups, else task-local dense arrays
    let ap = Arc::new(plan);
    let akn = Arc::new(kn);
    let arp = Arc::new(rp);
    let axj = Arc::new(xj);
    let axm = Arc::new(xm);
    let parts = if many { crate::agent::aggregation::scan::partitioned_accumulation::run_part(&ap, &akn, &arp, n, workers, dispatch) } else { None };
    let (cnt, rep, sum, msc, ext) = match parts {
        Some(r) => {
            let (c0, r0, s0, m0) = r;
            let e0 = ext_fresh(&*axm, ap.space, Ghost(p), Ghost((*axj)@));
            proof {
                assert(nx == 0);
                assert(xok(*ap, (*axj)@, (*axm)@, fsel_rows(*akn, 0, n as int), e0@));
            }
            (c0, r0, s0, m0, e0)
        },
        None => run_scan(&ap, &akn, &arp, n, workers, dispatch, &axj, &axm)?,
    };
    *retry = false;
    let pr: &GPlan = &*ap;
    let kr: &Option<Kern> = &*akn;
    let ghost gk = *kr;
    let ghost l = fsel_rows(gk, 0, n as int);
    let ghost rows = trows(db, t as int, l);
    let ghost q_in = view_query(*input);
    proof {
        lemma_fsel_props(gk, 0, n as int);
        rng(0, n as int).lemma_filter_len(fpass(gk));
        assert forall|q: int| 0 <= q < l.len() implies (#[trigger] l[q] as int) < db.tables[t as int].len() by {}
        lemma_rows_sem(db, &env, t, p, kv, av, l, rows);
        lemma_xview_inputs(db, c, rows, kv, av0);
        // the input's outcome is exactly the selection's rows
        match pred_opt {
            Some(pr0) => {
                assert(conj_views(conjs@) == and_conjs(view_pred(*pr0)));
            },
            None => {},
        }
        lemma_input_ok(db, &env, t, q_in, conj_views(conjs@), gk);
        assert(bag_ok(db, c, q_in, rows));
    }
    match keys {
        Some(ks) => {
            proof {
                lemma_view_exprs_index(ks@);
                assert forall|i: int| 0 <= i < p.nk implies #[trigger] kcompiled(db, env_dom(db, &env), env_rowf(db, &env),
                    view_expr(ks@[i]), p.keys@[i]) by {
                    assert(kcompiled(db, dom, rowf, kv[i], p.keys@[i]));
                }
            }
            let m = group_out(pr, &env, t, ks, aggs, &cnt, &rep, &sum, &msc, &*axj, &*axm, &xix, &ext, Ghost(db), Ghost(c),
                Ghost(l), Ghost(rows), Ghost(q_in))?;
            Some(m)
        },
        None => {
            proof {
                assert forall|j: int| 0 <= j < na implies #[trigger] agg_op(view_agg(aggs@[j]), p.ops@[j]) by {
                    assert(xview(view_agg(aggs@[j])) == view_agg(aggs@[j]));
                }
            }
            let m = agg_out(pr, aggs, &cnt, &rep, &sum, &msc, Ghost(db), Ghost(c), Ghost(l), Ghost(rows), Ghost(q_in))?;
            Some(m)
        },
    }
}

} // verus!
