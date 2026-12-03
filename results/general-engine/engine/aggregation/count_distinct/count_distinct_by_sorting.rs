//! Parallel `GROUP BY keys` with one `COUNT(DISTINCT e)` over the tuple list of a FROM block, without hashing.
//! The keys compile as in `computed_key_group_by` (dense group index `gidx` over key digits), and `e` compiles to a key function
//! (`KFn`) whose integers are exact (two values are "not distinct" exactly when their integers are equal); its
//! integers lie in a range of at most `XMAX` (`xlo ..`).
//!
//! Pass 1 (contiguous chunks of the list on workers, block evaluation `computed_key_group_by::blk_plan` / `block_evaluation::bk_eval`): each
//! tuple's dense group and distinct integer offset into per-chunk arrays (`chunk_ok`), and a histogram of groups per
//! bucket of `bw` groups (only a size hint). Pass 2 (one worker per bucket of groups): the bucket's pairs are counted
//! per group, placed group by group (counting sort; `sset` of a group's segment is `vset`, the set of the group's
//! values over the tuples seen so far), then each group's distinct values are counted with a stamp array over the
//! integer range (`seen[y] == lg + 1`: `y` met in the current group). The calling thread builds one row per group with
//! a value: its key row (from a member tuple) and the count, which is the number of SQLSpec's `distinct_vals` of the
//! group's argument column (`lemma_dvals_len`: the size of its value set).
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
use crate::agent::expressions::compiled_expressions::{lemma_text_rows_d, NExpr, nx_spec, VLeaf, leaves_ok, nx_wf};
use crate::agent::expressions::block_evaluation::{
    kspan, BW, bk_eval, kslots, bt, padded, zeros_u32, zeros_usize, zeros_i64, kf_span
};
use crate::agent::aggregation::dense::computed_key_group_by::{
    GPlan, plan_wf, good, gidx, blk_plan, blk_good, DMAX_SPACE, kf_dec, kf_rng, lemma_kf_exact, lemma_kf_rng,
    task_count, kf_tag, lemma_kf_tag, kcompiled, krow, lemma_full, checks_good, compile_keys, compile_key, kfs_clone,
    kf_clone, key_ranges, make_radices, build_plan, kf_eval, kf_value, lemma_key_match, lemma_digs_ok
};
use crate::agent::aggregation::general_group_by::{
    vals_tagged, rows_tagged, keys_of, gargs_of, lemma_members_step, lemma_dvals_step, lemma_dvals_count,
    lemma_tagged_exact, lemma_contains_push
};
use crate::engine_link::order_free::*;
use crate::engine_link::congruence::{group_key, group_args};
use crate::bridge::collect::lemma_collect_all;
use crate::exec::relational::domain::agg_value_results;
use crate::agent::aggregation::dense::dense_group_by::lemma_group_link;
use crate::agent::support::chunk_bounds::{chunk_lo, lemma_chunk};
use crate::agent::support::zeroed_buffers::zeros_u64;
use crate::agent::support::bit_words::{bit, lemma_bit_set, lemma_bit_zero, lemma_word_bit};
use crate::agent::support::checked_arithmetic::sub_ck;
use crate::agent::relations::tuple_lists::{ids_tuple, ids_len_ok, load_tuple};
use crate::agent::values::sql_values::has_tag;
use crate::agent::expressions::key_expressions::{KFn, kf_int, kf_wf};
use crate::agent::expressions::bounded_block_evaluation::MAX_SPAN;

verus! {

/// Largest range of the distinct argument's integers (the stamp array of a pass-2 worker).
pub const XMAX: usize = 0x40_0000;

/// A COUNT(DISTINCT) plan: the keys and checks (`p`, no aggregates), the distinct argument's key function and the
/// range of its integers.
pub struct CPlan {
    pub p: GPlan,
    pub kx: KFn,
    pub xlo: i128,
    pub xr: usize,
}

pub open spec fn cplan_wf(c: CPlan) -> bool {
    &&& plan_wf(c.p)
    &&& c.p.na == 0
    &&& kf_wf(c.kx)
    &&& kspan(c.kx) <= c.p.span
    &&& 1 <= c.xr <= XMAX
    &&& kx_nn(c.kx, c.xlo as int, c.xr as int)
}

/// The distinct argument's integers in range are never NULL (a sorted-dictionary argument: below the NULL code).
pub open spec fn kx_nn(kx: KFn, xlo: int, xr: int) -> bool {
    match kx {
        KFn::Dk { k, codes, len, offs, bytes } => xlo + xr <= offs@.len() - 1,
        _ => true,
    }
}

pub open spec fn kf_nnx(kf: KFn, x: int) -> bool {
    match kf {
        KFn::Dk { k, codes, len, offs, bytes } => x != offs@.len() - 1,
        _ => true,
    }
}

pub open spec fn xof(c: CPlan, t: Seq<u32>) -> int {
    kf_int(c.kx, t)->Some_0 - c.xlo
}

pub open spec fn cgood(c: CPlan, t: Seq<u32>) -> bool {
    &&& good(c.p, t)
    &&& kf_int(c.kx, t) is Some
    &&& 0 <= xof(c, t) < c.xr
}

pub open spec fn cok(c: CPlan, iv: Seq<Vec<u32>>, lo: int, gs: Seq<u32>, xs: Seq<u32>, i: int) -> bool {
    &&& cgood(c, ids_tuple(iv, lo + i))
    &&& gs[i] as int == gidx(c.p, ids_tuple(iv, lo + i))
    &&& xs[i] as int == xof(c, ids_tuple(iv, lo + i))
}

pub open spec fn chunk_ok(c: CPlan, iv: Seq<Vec<u32>>, lo: int, hi: int, gs: Seq<u32>, xs: Seq<u32>) -> bool {
    &&& gs.len() == hi - lo
    &&& xs.len() == hi - lo
    &&& forall|i: int| 0 <= i < hi - lo ==> #[trigger] cok(c, iv, lo, gs, xs, i)
}

// =========================================================================================== pass 1

/// Pass 1 over tuples `lo .. hi`: dense groups into `gs`, distinct offsets into `xs`, a histogram of `gs / bw` into
/// `hist` (a size hint, no meaning).
#[verifier::spinoff_prover]
pub fn cd_chunk(c: &CPlan, ids: &Vec<Vec<u32>>, n: usize, lo: usize, hi: usize, stk: &mut Vec<i128>, sst: &mut Vec<u32>,
    gix: &mut Vec<usize>, bv: &mut Vec<i128>, bs: &mut Vec<u32>, gs: &mut Vec<u32>, xs: &mut Vec<u32>,
    hist: &mut Vec<usize>, bw: usize) -> (ok: bool)
    requires
        cplan_wf(*c),
        ids_len_ok(ids@, n as int),
        lo <= hi <= n,
        old(stk)@.len() == c.p.span * BW,
        old(sst)@.len() == c.p.span * BW,
        old(gix)@.len() == BW,
        old(bv)@.len() == 0,
        old(bs)@.len() == 0,
        old(gs)@.len() == hi - lo,
        old(xs)@.len() == hi - lo,
        bw >= 1,
    ensures
        ok ==> chunk_ok(*c, ids@, lo as int, hi as int, final(gs)@, final(xs)@),
    no_unwind
{
    let ghost iv = ids@;
    let mut r = lo;
    while r < hi
        invariant
            cplan_wf(*c),
            iv == ids@,
            ids_len_ok(ids@, n as int),
            lo <= r <= hi,
            hi <= n,
            bw >= 1,
            stk@.len() == c.p.span * BW,
            sst@.len() == c.p.span * BW,
            gix@.len() == BW,
            bv@.len() == 0,
            bs@.len() == 0,
            gs@.len() == hi - lo,
            xs@.len() == hi - lo,
            forall|i: int| 0 <= i < r - lo ==> #[trigger] cok(*c, iv, lo as int, gs@, xs@, i),
        decreases hi - r,
    {
        let len = if hi - r < BW { hi - r } else { BW };
        proof {
            assert(c.p.na * BW == 0);
        }
        if !blk_plan(&c.p, ids, n, r, len, stk, sst, gix, bv, bs) {
            return false;
        }
        proof {
            assert(blk_good(c.p, iv, r as int, len as int, gix@));
            assert(kspan(c.kx) * len <= c.p.span * BW) by (nonlinear_arith)
                requires kspan(c.kx) <= c.p.span, len <= BW;
            assert(len <= c.p.span * BW) by (nonlinear_arith) requires 1 <= c.p.span, len <= BW;
        }
        if !bk_eval(&c.kx, ids, n, r, len, stk, 0) {
            return false;
        }
        let mut i: usize = 0;
        while i < len
            invariant
                cplan_wf(*c),
                iv == ids@,
                lo <= r,
                r + len <= hi,
                len <= BW,
                len <= c.p.span * BW,
                bw >= 1,
                stk@.len() == c.p.span * BW,
                gix@.len() == BW,
                gs@.len() == hi - lo,
                xs@.len() == hi - lo,
                blk_good(c.p, iv, r as int, len as int, gix@),
                kslots(c.kx, iv, r as int, len as int, stk@, 0),
                i <= len,
                forall|i2: int| 0 <= i2 < r - lo + i ==> #[trigger] cok(*c, iv, lo as int, gs@, xs@, i2),
            decreases len - i,
        {
            let ghost t = ids_tuple(iv, r + i);
            proof {
                assert(bt(iv, r as int, i as int) == t);
                assert(kf_int(c.kx, t) == Some(stk@[0 + i] as int));
                assert(good(c.p, t) && gix@[i as int] as int == gidx(c.p, t) && gix@[i as int] < c.p.space);
            }
            let x = stk[i];
            let d = match sub_ck(x, c.xlo) {
                Some(d) => d,
                None => { return false; },
            };
            if d < 0 || d >= c.xr as i128 {
                return false;
            }
            let g = gix[i];
            let k = r - lo + i;
            let ghost g0 = gs@;
            let ghost x0 = xs@;
            gs[k] = g as u32;
            xs[k] = d as u32;
            let b = g / bw;
            if b < hist.len() {
                if hist[b] < usize::MAX {
                    hist[b] = hist[b] + 1;
                }
            }
            proof {
                assert(g < c.p.space && c.p.space <= DMAX_SPACE);
                assert(cok(*c, iv, lo as int, gs@, xs@, k as int)) by {
                    assert(lo + k == r + i);
                }
                assert forall|i2: int| 0 <= i2 < r - lo + i + 1 implies #[trigger] cok(*c, iv, lo as int, gs@, xs@, i2) by {
                    if i2 < k {
                        assert(cok(*c, iv, lo as int, g0, x0, i2));
                        assert(gs@[i2] == g0[i2] && xs@[i2] == x0[i2]);
                    }
                }
            }
            i = i + 1;
        }
        r = r + len;
    }
    true
}

pub open spec fn inb(g: int, b: int, bw: int) -> bool {
    b * bw <= g < b * bw + bw
}

/// The pass-1 output of one chunk: its tuples' (group, offset, tuple index) entries partitioned by bucket of groups:
/// bucket `b`'s entries are `off[b] .. fill[b]` of `pg`/`px`/`pp`, in tuple order.
pub struct PChunk {
    pub pg: Vec<u32>,
    pub px: Vec<u32>,
    pub pp: Vec<u32>,
    pub off: Vec<usize>,
    pub fill: Vec<usize>,
    pub ok: bool,
}

pub open spec fn pent(c: CPlan, iv: Seq<Vec<u32>>, lo: int, hi: int, bw: int, b: int, pg: Seq<u32>, px: Seq<u32>,
    pp: Seq<u32>, k: int) -> bool {
    let t = ids_tuple(iv, pp[k] as int);
    &&& lo <= pp[k] < hi
    &&& cgood(c, t)
    &&& pg[k] as int == gidx(c.p, t)
    &&& px[k] as int == xof(c, t)
    &&& inb(pg[k] as int, b, bw)
}

pub open spec fn seg_ok(c: CPlan, iv: Seq<Vec<u32>>, lo: int, hi: int, bw: int, b: int, pg: Seq<u32>, px: Seq<u32>,
    pp: Seq<u32>, a: int, e: int) -> bool {
    &&& 0 <= a <= e <= pg.len()
    &&& forall|k: int| a <= k < e ==> #[trigger] pent(c, iv, lo, hi, bw, b, pg, px, pp, k)
    &&& forall|k1: int, k2: int| a <= k1 < k2 < e ==> #[trigger] pp[k1] < #[trigger] pp[k2]
}

pub open spec fn listed(pp: Seq<u32>, a: int, e: int, i: int) -> bool {
    exists|k: int| a <= k < e && pp[k] == i
}

pub open spec fn pchunk_ok(c: CPlan, iv: Seq<Vec<u32>>, lo: int, hi: int, nb: int, bw: int, pg: Seq<u32>, px: Seq<u32>,
    pp: Seq<u32>, off: Seq<usize>, fill: Seq<usize>) -> bool {
    &&& off.len() == nb + 1
    &&& fill.len() == nb
    &&& pg.len() == px.len()
    &&& px.len() == pp.len()
    &&& forall|b: int| 0 <= b < nb ==> #[trigger] seg_ok(c, iv, lo, hi, bw, b, pg, px, pp, off[b] as int, fill[b] as int)
    &&& forall|i: int| lo <= i < hi ==> #[trigger] cgood(c, ids_tuple(iv, i))
    &&& forall|i: int, b: int| lo <= i < hi && 0 <= b < nb && inb(gidx(c.p, ids_tuple(iv, i)), b, bw)
            ==> #[trigger] listed(pp, off[b] as int, fill[b] as int, i)
}

proof fn lemma_bucket(g: int, bw: int, b: int)
    requires g >= 0, bw >= 1, b == g / bw,
    ensures inb(g, b, bw), forall|b2: int| #[trigger] inb(g, b2, bw) ==> b2 == b,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(g, bw);
    vstd::arithmetic::div_mod::lemma_mod_pos_bound(g, bw);
    assert(b * bw == bw * (g / bw)) by (nonlinear_arith) requires b == g / bw;
    assert forall|b2: int| #[trigger] inb(g, b2, bw) implies b2 == b by {
        if b2 < b {
            assert(b2 * bw + bw <= b * bw) by (nonlinear_arith) requires b2 < b, bw >= 1;
        } else if b2 > b {
            assert(b * bw + bw <= b2 * bw) by (nonlinear_arith) requires b2 > b, bw >= 1;
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_part_step(c: CPlan, iv: Seq<Vec<u32>>, lo: int, i: int, nb: int, bw: int, gs: Seq<u32>, xs: Seq<u32>,
    pg: Seq<u32>, px: Seq<u32>, pp: Seq<u32>, off: Seq<usize>, fill: Seq<usize>,
    pg2: Seq<u32>, px2: Seq<u32>, pp2: Seq<u32>, fill2: Seq<usize>, bk: int)
    requires
        cplan_wf(c),
        bw >= 1,
        i >= 0,
        cok(c, iv, lo, gs, xs, i),
        off.len() == nb + 1,
        fill.len() == nb,
        pg.len() == px.len(),
        px.len() == pp.len(),
        forall|a: int, b: int| 0 <= a <= b <= nb ==> #[trigger] off[a] <= #[trigger] off[b],
        off[nb] <= pg.len(),
        forall|b: int| 0 <= b < nb ==> off[b] <= #[trigger] fill[b] <= off[b + 1],
        forall|b: int| 0 <= b < nb ==> #[trigger] seg_ok(c, iv, lo, lo + i, bw, b, pg, px, pp, off[b] as int, fill[b] as int),
        forall|i2: int, b: int| lo <= i2 < lo + i && 0 <= b < nb && inb(gidx(c.p, ids_tuple(iv, i2)), b, bw)
            ==> #[trigger] listed(pp, off[b] as int, fill[b] as int, i2),
        0 <= bk < nb,
        bk == gs[i] as int / bw,
        fill[bk] < off[bk + 1],
        0 <= lo + i < 0x1_0000_0000,
        pg2 == pg.update(fill[bk] as int, gs[i]),
        px2 == px.update(fill[bk] as int, xs[i]),
        pp2 == pp.update(fill[bk] as int, (lo + i) as u32),
        fill2 == fill.update(bk, (fill[bk] + 1) as usize),
    ensures
        forall|b: int| 0 <= b < nb ==> off[b] <= #[trigger] fill2[b] <= off[b + 1],
        forall|b: int| 0 <= b < nb ==> #[trigger] seg_ok(c, iv, lo, lo + (i + 1), bw, b, pg2, px2, pp2, off[b] as int, fill2[b] as int),
        forall|i2: int, b: int| lo <= i2 < lo + i + 1 && 0 <= b < nb && inb(gidx(c.p, ids_tuple(iv, i2)), b, bw)
            ==> #[trigger] listed(pp2, off[b] as int, fill2[b] as int, i2),
{
    let f = fill[bk] as int;
    let t = ids_tuple(iv, lo + i);
    let g = gs[i] as int;
    lemma_bucket(g, bw, bk);
    assert(pp2[f] as int == lo + i);
    assert forall|b: int| 0 <= b < nb implies off[b] <= #[trigger] fill2[b] <= off[b + 1] by {
        assert(off[b] <= fill[b] <= off[b + 1]);
    }
    assert forall|b: int| 0 <= b < nb implies #[trigger] seg_ok(c, iv, lo, lo + (i + 1), bw, b, pg2, px2, pp2, off[b] as int,
        fill2[b] as int) by {
        assert(seg_ok(c, iv, lo, lo + i, bw, b, pg, px, pp, off[b] as int, fill[b] as int));
        assert(off[b] <= fill[b] <= off[b + 1]);
        if b == bk {
            assert forall|k: int| off[b] <= k < fill2[b] implies #[trigger] pent(c, iv, lo, lo + (i + 1), bw, b, pg2, px2, pp2, k) by {
                if k < f {
                    assert(pent(c, iv, lo, lo + i, bw, b, pg, px, pp, k));
                    assert(pg2[k] == pg[k] && px2[k] == px[k] && pp2[k] == pp[k]);
                } else {
                    assert(k == f);
                }
            }
            assert forall|k1: int, k2: int| off[b] <= k1 < k2 < fill2[b] implies #[trigger] pp2[k1] < #[trigger] pp2[k2] by {
                assert(pent(c, iv, lo, lo + i, bw, b, pg, px, pp, k1));
                assert(pp2[k1] == pp[k1]);
                if k2 < f {
                    assert(pp2[k2] == pp[k2]);
                }
            }
        } else {
            if b < bk {
                assert(off[b + 1] <= off[bk]);
            } else {
                assert(off[bk + 1] <= off[b]);
            }
            assert(fill2[b] == fill[b]);
            assert forall|k: int| off[b] <= k < fill2[b] implies #[trigger] pent(c, iv, lo, lo + (i + 1), bw, b, pg2, px2, pp2, k) by {
                assert(pent(c, iv, lo, lo + i, bw, b, pg, px, pp, k));
                assert(pg2[k] == pg[k] && px2[k] == px[k] && pp2[k] == pp[k]);
            }
            assert forall|k1: int, k2: int| off[b] <= k1 < k2 < fill2[b] implies #[trigger] pp2[k1] < #[trigger] pp2[k2] by {
                assert(pp2[k1] == pp[k1] && pp2[k2] == pp[k2]);
            }
        }
    }
    assert forall|i2: int, b: int| lo <= i2 < lo + i + 1 && 0 <= b < nb && inb(gidx(c.p, ids_tuple(iv, i2)), b, bw)
        implies #[trigger] listed(pp2, off[b] as int, fill2[b] as int, i2) by {
        if i2 < lo + i {
            assert(listed(pp, off[b] as int, fill[b] as int, i2));
            let k = choose|k: int| off[b] <= k < fill[b] && pp[k] == i2;
            assert(off[b] <= fill[b] <= off[b + 1]);
            if b < bk {
                assert(off[b + 1] <= off[bk]);
            } else if b > bk {
                assert(off[bk + 1] <= off[b]);
            }
            assert(pp2[k] == pp[k]);
        } else {
            assert(i2 == lo + i);
            assert(inb(g, b, bw));
            assert(pp2[f] == i2);
        }
    }
}

/// Partition the chunk `lo .. hi` (its groups `gs` and offsets `xs`) by bucket of `bw` groups, using the bucket
/// histogram `hist` as the bucket sizes (`false`: a bucket overflows or a group lies past bucket `nb`).
#[verifier::spinoff_prover]
fn cd_part(c: &CPlan, Ghost(iv): Ghost<Seq<Vec<u32>>>, lo: usize, hi: usize, nb: usize, bw: usize, gs: &Vec<u32>,
    xs: &Vec<u32>, hist: &Vec<usize>, pg: &mut Vec<u32>, px: &mut Vec<u32>, pp: &mut Vec<u32>, off: &mut Vec<usize>,
    fill: &mut Vec<usize>) -> (ok: bool)
    requires
        cplan_wf(*c),
        chunk_ok(*c, iv, lo as int, hi as int, gs@, xs@),
        lo <= hi,
        hi < 0x1_0000_0000,
        bw >= 1,
        old(off)@.len() == nb + 1,
        old(fill)@.len() == nb,
        old(pg)@.len() == hi - lo,
        old(px)@.len() == hi - lo,
        old(pp)@.len() == hi - lo,
    ensures
        ok ==> pchunk_ok(*c, iv, lo as int, hi as int, nb as int, bw as int, final(pg)@, final(px)@, final(pp)@,
            final(off)@, final(fill)@),
    no_unwind
{
    let m = hi - lo;
    let mut b: usize = 0;
    while b < nb
        invariant b <= nb, off@.len() == nb + 1,
        decreases nb - b,
    {
        off[b] = if b < hist.len() { hist[b] } else { 0 };
        b = b + 1;
    }
    if !cd_prefix(off, nb, m) {
        return false;
    }
    b = 0;
    while b < nb
        invariant
            b <= nb,
            off@.len() == nb + 1,
            fill@.len() == nb,
            forall|b2: int| 0 <= b2 < b ==> #[trigger] fill@[b2] == off@[b2],
        decreases nb - b,
    {
        let v = off[b];
        let ghost before = fill@;
        fill[b] = v;
        proof {
            assert forall|b2: int| 0 <= b2 < b + 1 implies #[trigger] fill@[b2] == off@[b2] by {
                if b2 < b { assert(fill@[b2] == before[b2]); }
            }
        }
        b = b + 1;
    }
    proof {
        assert forall|b2: int| 0 <= b2 < nb implies off@[b2] <= #[trigger] fill@[b2] <= off@[b2 + 1] by {
            assert(fill@[b2] == off@[b2]);
        }
        assert forall|b2: int| 0 <= b2 < nb implies #[trigger] seg_ok(*c, iv, lo as int, lo as int, bw as int, b2, pg@, px@,
            pp@, off@[b2] as int, fill@[b2] as int) by {
            assert(fill@[b2] == off@[b2]);
            assert(off@[b2] <= off@[nb as int]);
        }
    }
    let mut i: usize = 0;
    while i < m
        invariant
            cplan_wf(*c),
            chunk_ok(*c, iv, lo as int, hi as int, gs@, xs@),
            m == hi - lo,
            hi < 0x1_0000_0000,
            bw >= 1,
            i <= m,
            off@.len() == nb + 1,
            fill@.len() == nb,
            pg@.len() == m,
            px@.len() == m,
            pp@.len() == m,
            forall|a: int, b2: int| 0 <= a <= b2 <= nb ==> #[trigger] off@[a] <= #[trigger] off@[b2],
            off@[nb as int] <= m,
            forall|b2: int| 0 <= b2 < nb ==> off@[b2] <= #[trigger] fill@[b2] <= off@[b2 + 1],
            forall|b2: int| 0 <= b2 < nb ==> #[trigger] seg_ok(*c, iv, lo as int, lo + i, bw as int, b2, pg@, px@, pp@,
                off@[b2] as int, fill@[b2] as int),
            forall|i2: int, b2: int| lo <= i2 < lo + i && 0 <= b2 < nb && inb(gidx(c.p, ids_tuple(iv, i2)), b2, bw as int)
                ==> #[trigger] listed(pp@, off@[b2] as int, fill@[b2] as int, i2),
        decreases m - i,
    {
        proof {
            assert(cok(*c, iv, lo as int, gs@, xs@, i as int));
        }
        let g = gs[i];
        let bk = g as usize / bw;
        if bk >= nb {
            return false;
        }
        let f = fill[bk];
        if f >= off[bk + 1] {
            return false;
        }
        proof {
            assert(off@[bk + 1] <= off@[nb as int]);
        }
        let ghost pg0 = pg@;
        let ghost px0 = px@;
        let ghost pp0 = pp@;
        let ghost fill0 = fill@;
        pg[f] = g;
        px[f] = xs[i];
        pp[f] = (lo + i) as u32;
        fill[bk] = f + 1;
        proof {
            lemma_part_step(*c, iv, lo as int, i as int, nb as int, bw as int, gs@, xs@, pg0, px0, pp0, off@, fill0,
                pg@, px@, pp@, fill@, bk as int);
        }
        i = i + 1;
    }
    proof {
        assert forall|b2: int| 0 <= b2 < nb implies #[trigger] seg_ok(*c, iv, lo as int, hi as int, bw as int, b2, pg@, px@,
            pp@, off@[b2] as int, fill@[b2] as int) by {
            assert(seg_ok(*c, iv, lo as int, lo + i, bw as int, b2, pg@, px@, pp@, off@[b2] as int, fill@[b2] as int));
            assert(lo + i == hi);
        }
        assert forall|i2: int| lo <= i2 < hi implies #[trigger] cgood(*c, ids_tuple(iv, i2)) by {
            assert(cok(*c, iv, lo as int, gs@, xs@, i2 - lo));
            assert(lo + (i2 - lo) == i2);
        }
    }
    true
}

/// The one-bucket partition of the chunk `lo .. hi` whose groups and offsets are already `pg`/`px` in tuple order:
/// the tuple indexes `pp` (`false`: a group lies past the bucket).
#[verifier::spinoff_prover]
fn cd_one(c: &CPlan, Ghost(iv): Ghost<Seq<Vec<u32>>>, lo: usize, hi: usize, bw: usize, pg: &Vec<u32>, px: &Vec<u32>,
    pp: &mut Vec<u32>, off: &mut Vec<usize>, fill: &mut Vec<usize>) -> (ok: bool)
    requires
        cplan_wf(*c),
        chunk_ok(*c, iv, lo as int, hi as int, pg@, px@),
        lo <= hi,
        hi < 0x1_0000_0000,
        bw >= 1,
        old(off)@.len() == 2,
        old(fill)@.len() == 1,
        old(pp)@.len() == hi - lo,
    ensures
        ok ==> pchunk_ok(*c, iv, lo as int, hi as int, 1, bw as int, pg@, px@, final(pp)@, final(off)@, final(fill)@),
    no_unwind
{
    let m = hi - lo;
    let mut k: usize = 0;
    while k < m
        invariant
            cplan_wf(*c),
            chunk_ok(*c, iv, lo as int, hi as int, pg@, px@),
            m == hi - lo,
            hi < 0x1_0000_0000,
            k <= m,
            pp@.len() == m,
            forall|k2: int| 0 <= k2 < k ==> #[trigger] pp@[k2] == lo + k2 && (pg@[k2] as int) < bw,
        decreases m - k,
    {
        if pg[k] as usize >= bw {
            return false;
        }
        let ghost before = pp@;
        pp[k] = (lo + k) as u32;
        proof {
            assert forall|k2: int| 0 <= k2 < k + 1 implies #[trigger] pp@[k2] == lo + k2 && (pg@[k2] as int) < bw by {
                if k2 < k { assert(pp@[k2] == before[k2]); }
            }
        }
        k = k + 1;
    }
    off[0] = 0;
    off[1] = m;
    fill[0] = m;
    proof {
        assert forall|k2: int| 0 <= k2 < m implies #[trigger] pent(*c, iv, lo as int, hi as int, bw as int, 0, pg@, px@, pp@, k2) by {
            assert(cok(*c, iv, lo as int, pg@, px@, k2));
            assert(pp@[k2] == lo + k2 && (pg@[k2] as int) < bw);
        }
        assert forall|k1: int, k2: int| 0 <= k1 < k2 < m implies #[trigger] pp@[k1] < #[trigger] pp@[k2] by {
            assert(pp@[k1] == lo + k1 && (pg@[k1] as int) < bw);
            assert(pp@[k2] == lo + k2 && (pg@[k2] as int) < bw);
        }
        assert(seg_ok(*c, iv, lo as int, hi as int, bw as int, 0, pg@, px@, pp@, off@[0] as int, fill@[0] as int));
        assert forall|i: int| lo <= i < hi implies #[trigger] cgood(*c, ids_tuple(iv, i)) by {
            assert(cok(*c, iv, lo as int, pg@, px@, i - lo));
            assert(lo + (i - lo) == i);
        }
        assert forall|i: int, b: int| lo <= i < hi && 0 <= b < 1 && inb(gidx(c.p, ids_tuple(iv, i)), b, bw as int)
            implies #[trigger] listed(pp@, off@[b] as int, fill@[b] as int, i) by {
            let k2: int = i - lo;
            assert(0 <= k2 < m);
            assert(pp@[k2] == lo + k2 && (pg@[k2] as int) < bw);
            assert(off@[b] == 0 && fill@[b] == m);
            assert(0 <= k2 < m && pp@[k2] == i);
        }
    }
    true
}

/// One pass-1 task over tuples `lo .. hi`: groups and offsets (`cd_chunk`), then partitioned by bucket (`cd_part`).
pub struct CTask1 {
    pub plan: Arc<CPlan>,
    pub ids: Arc<Vec<Vec<u32>>>,
    pub n: usize,
    pub lo: usize,
    pub hi: usize,
    pub nb: usize,
    pub bw: usize,
    pub stk: Vec<i128>,
    pub sst: Vec<u32>,
    pub gix: Vec<usize>,
    pub bv: Vec<i128>,
    pub bs: Vec<u32>,
    pub gs: Vec<u32>,
    pub xs: Vec<u32>,
    pub hist: Vec<usize>,
    pub pg: Vec<u32>,
    pub px: Vec<u32>,
    pub pp: Vec<u32>,
    pub off: Vec<usize>,
    pub fill: Vec<usize>,
}

impl WorkerTask for CTask1 {
    type Output = PChunk;

    open spec fn pre(&self) -> bool {
        &&& cplan_wf(*self.plan)
        &&& ids_len_ok((*self.ids)@, self.n as int)
        &&& self.lo <= self.hi <= self.n
        &&& self.n < 0x1_0000_0000
        &&& self.bw >= 1
        &&& self.stk@.len() == self.plan.p.span * BW
        &&& self.sst@.len() == self.plan.p.span * BW
        &&& self.gix@.len() == BW
        &&& self.bv@.len() == 0
        &&& self.bs@.len() == 0
        &&& self.nb != 1 ==> self.gs@.len() == self.hi - self.lo && self.xs@.len() == self.hi - self.lo
        &&& self.pg@.len() == self.hi - self.lo
        &&& self.px@.len() == self.hi - self.lo
        &&& self.pp@.len() == self.hi - self.lo
        &&& self.off@.len() == self.nb + 1
        &&& self.fill@.len() == self.nb
    }

    open spec fn post(&self, out: PChunk) -> bool {
        out.ok ==> pchunk_ok(*self.plan, (*self.ids)@, self.lo as int, self.hi as int, self.nb as int, self.bw as int,
            out.pg@, out.px@, out.pp@, out.off@, out.fill@)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: PChunk) {
        let CTask1 { plan, ids, n, lo, hi, nb, bw, stk, sst, gix, bv, bs, gs, xs, hist, pg, px, pp, off, fill } = self;
        let mut stk = stk;
        let mut sst = sst;
        let mut gix = gix;
        let mut bv = bv;
        let mut bs = bs;
        let mut gs = gs;
        let mut xs = xs;
        let mut hist = hist;
        let mut pg = pg;
        let mut px = px;
        let mut pp = pp;
        let mut off = off;
        let mut fill = fill;
        let pr: &CPlan = &*plan;
        let ir: &Vec<Vec<u32>> = &*ids;
        let mut ok;
        if nb == 1 {
            // one bucket: the groups and offsets in tuple order are the partition
            ok = cd_chunk(pr, ir, n, lo, hi, &mut stk, &mut sst, &mut gix, &mut bv, &mut bs, &mut pg, &mut px, &mut hist, bw);
            if ok {
                ok = cd_one(pr, Ghost((*ids)@), lo, hi, bw, &pg, &px, &mut pp, &mut off, &mut fill);
            }
        } else {
            ok = cd_chunk(pr, ir, n, lo, hi, &mut stk, &mut sst, &mut gix, &mut bv, &mut bs, &mut gs, &mut xs, &mut hist, bw);
            if ok {
                ok = cd_part(pr, Ghost((*ids)@), lo, hi, nb, bw, &gs, &xs, &hist, &mut pg, &mut px, &mut pp, &mut off, &mut fill);
            }
        }
        PChunk { pg, px, pp, off, fill, ok }
    }
}

// =========================================================================================== pass 2

/// The pass-1 outputs: chunk `t` covers tuples `starts[t] .. starts[t + 1]` of the list (`0 .. n` in order), its
/// entries partitioned into `nb` buckets of `bw` groups.
pub open spec fn outs_ok(c: CPlan, iv: Seq<Vec<u32>>, outs: Seq<PChunk>, starts: Seq<usize>, n: int, nb: int, bw: int) -> bool {
    &&& starts.len() == outs.len() + 1
    &&& starts[0] == 0
    &&& starts[outs.len() as int] == n
    &&& forall|t: int| 0 <= t < outs.len() ==> #[trigger] starts[t] <= starts[t + 1]
    &&& forall|t: int| 0 <= t < outs.len() ==> #[trigger] pchunk_ok(c, iv, starts[t] as int, starts[t + 1] as int, nb, bw,
            outs[t].pg@, outs[t].px@, outs[t].pp@, outs[t].off@, outs[t].fill@)
}

pub open spec fn dval(c: CPlan, t: Seq<u32>) -> Val {
    kf_dec(c.kx, kf_int(c.kx, t)->Some_0)
}

pub open spec fn vset(c: CPlan, iv: Seq<Vec<u32>>, g: int, r: int) -> Set<Val>
    decreases r,
{
    if r <= 0 {
        Set::empty()
    } else {
        let s = vset(c, iv, g, r - 1);
        if gidx(c.p, ids_tuple(iv, r - 1)) == g { s.insert(dval(c, ids_tuple(iv, r - 1))) } else { s }
    }
}

pub open spec fn xdec(c: CPlan, y: int) -> Val {
    kf_dec(c.kx, c.xlo + y)
}

pub open spec fn xrng(c: CPlan, y: int) -> bool {
    0 <= y < c.xr && kf_rng(c.kx, c.xlo + y)
}

pub open spec fn sset(c: CPlan, sx: Seq<u32>, a: int, b: int) -> Set<Val>
    decreases b - a,
{
    if b <= a { Set::empty() } else { sset(c, sx, a, b - 1).insert(xdec(c, sx[b - 1] as int)) }
}

pub proof fn lemma_vset_finite(c: CPlan, iv: Seq<Vec<u32>>, g: int, r: int)
    ensures vset(c, iv, g, r).finite(),
    decreases r,
{
    if r > 0 {
        lemma_vset_finite(c, iv, g, r - 1);
    }
}

pub proof fn lemma_sset_frame(c: CPlan, s1: Seq<u32>, s2: Seq<u32>, a: int, b: int)
    requires forall|q: int| a <= q < b ==> s1[q] == s2[q],
    ensures sset(c, s1, a, b) == sset(c, s2, a, b),
    decreases b - a,
{
    if b > a {
        lemma_sset_frame(c, s1, s2, a, b - 1);
    }
}

pub proof fn lemma_xdec_inj(c: CPlan, y1: int, y2: int)
    requires cplan_wf(c), xrng(c, y1), xrng(c, y2), xdec(c, y1) == xdec(c, y2),
    ensures y1 == y2,
{
    lemma_kf_exact(c.kx, c.xlo + y1, c.xlo + y2);
    lemma_kf_exact(c.kx, c.xlo + y1, c.xlo + y1);
}

/// Counts per group of the bucket `b` (groups `glo .. ghi`) over its entries in every chunk (no meaning: a size hint
/// for the placement).
fn cd_count(outs: &Vec<PChunk>, b: usize, glo: usize, ghi: usize, cnt: &mut Vec<usize>)
    requires glo <= ghi, old(cnt)@.len() == ghi - glo + 1,
    ensures final(cnt)@.len() == ghi - glo + 1,
    no_unwind
{
    let nt = outs.len();
    let mut t: usize = 0;
    while t < nt
        invariant nt == outs@.len(), glo <= ghi, cnt@.len() == ghi - glo + 1,
        decreases nt - t,
    {
        let o = &outs[t];
        if b < o.off.len() && b < o.fill.len() {
            let pg = &o.pg;
            let e = o.fill[b];
            let m = if e < pg.len() { e } else { pg.len() };
            let mut k: usize = o.off[b];
            while k < m
                invariant m <= pg@.len(), glo <= ghi, cnt@.len() == ghi - glo + 1,
                decreases m - k,
            {
                let g = pg[k] as usize;
                if glo <= g && g < ghi {
                    let lg = g - glo;
                    if cnt[lg] < usize::MAX {
                        cnt[lg] = cnt[lg] + 1;
                    }
                }
                k = k + 1;
            }
        }
        t = t + 1;
    }
}

/// Counts into segment starts (in place): `beg[lg] .. beg[lg + 1]` is group `lg`'s segment, all within `cap`
/// (`false`: they do not fit).
fn cd_prefix(cnt: &mut Vec<usize>, nr: usize, cap: usize) -> (ok: bool)
    requires old(cnt)@.len() == nr + 1,
    ensures
        final(cnt)@.len() == nr + 1,
        ok ==> forall|a: int, b: int| 0 <= a <= b <= nr ==> #[trigger] final(cnt)@[a] <= #[trigger] final(cnt)@[b],
        ok ==> final(cnt)@[nr as int] <= cap,
    no_unwind
{
    let mut s: usize = 0;
    let mut lg: usize = 0;
    while lg < nr
        invariant
            cnt@.len() == nr + 1,
            lg <= nr,
            s <= cap,
            forall|a: int, b: int| 0 <= a <= b < lg ==> #[trigger] cnt@[a] <= #[trigger] cnt@[b],
            forall|a: int| 0 <= a < lg ==> #[trigger] cnt@[a] <= s,
        decreases nr - lg,
    {
        let v = cnt[lg];
        if v > cap - s {
            return false;
        }
        let ghost before = cnt@;
        cnt[lg] = s;
        proof {
            assert forall|a: int, b: int| 0 <= a <= b < lg + 1 implies #[trigger] cnt@[a] <= #[trigger] cnt@[b] by {
                if b < lg { assert(cnt@[a] == before[a] && cnt@[b] == before[b]); }
                else if a < lg { assert(cnt@[a] == before[a]); }
            }
            assert forall|a: int| 0 <= a < lg + 1 implies #[trigger] cnt@[a] <= s + v by {
                if a < lg { assert(cnt@[a] == before[a]); }
            }
        }
        s = s + v;
        lg = lg + 1;
    }
    let ghost before = cnt@;
    cnt[nr] = s;
    proof {
        assert forall|a: int, b: int| 0 <= a <= b <= nr implies #[trigger] cnt@[a] <= #[trigger] cnt@[b] by {
            if b < nr { assert(cnt@[a] == before[a] && cnt@[b] == before[b]); }
            else if a < nr { assert(cnt@[a] == before[a]); }
        }
    }
    true
}

/// The state of the placement after the tuples `0 .. r`: group `lg`'s segment `beg[lg] .. fill[lg]` holds the offsets
/// of its tuples so far (as a value set), each in range, and `rep[lg]` is one of its tuples once it has one.
pub open spec fn place_ok(c: CPlan, iv: Seq<Vec<u32>>, glo: int, nr: int, beg: Seq<usize>, fill: Seq<usize>, sx: Seq<u32>,
    rep: Seq<u32>, r: int) -> bool {
    forall|lg: int| 0 <= lg < nr ==> #[trigger] gplace(c, iv, glo, beg, fill, sx, rep, r, lg)
}

pub open spec fn gplace(c: CPlan, iv: Seq<Vec<u32>>, glo: int, beg: Seq<usize>, fill: Seq<usize>, sx: Seq<u32>, rep: Seq<u32>,
    r: int, lg: int) -> bool {
    &&& beg[lg] <= fill[lg] <= beg[lg + 1]
    &&& sset(c, sx, beg[lg] as int, fill[lg] as int) == vset(c, iv, glo + lg, r)
    &&& forall|q: int| beg[lg] <= q < fill[lg] ==> xrng(c, #[trigger] sx[q] as int)
    &&& fill[lg] > beg[lg] ==> rep[lg] < r && cgood(c, ids_tuple(iv, rep[lg] as int))
            && gidx(c.p, ids_tuple(iv, rep[lg] as int)) == glo + lg
}

pub open spec fn step_pre(c: CPlan, iv: Seq<Vec<u32>>, glo: int, nr: int, beg: Seq<usize>, fill: Seq<usize>, sx: Seq<u32>,
    rep: Seq<u32>, fill2: Seq<usize>, sx2: Seq<u32>, rep2: Seq<u32>, r: int, inb: bool, lg0: int) -> bool {
    let t = ids_tuple(iv, r);
    &&& cplan_wf(c)
    &&& forall|a: int, b: int| 0 <= a <= b <= nr ==> #[trigger] beg[a] <= #[trigger] beg[b]
    &&& beg.len() == nr + 1
    &&& fill.len() == nr
    &&& rep.len() == nr
    &&& r >= 0
    &&& r < 0x1_0000_0000
    &&& cgood(c, t)
    &&& inb == (glo <= gidx(c.p, t) < glo + nr)
    &&& inb ==> lg0 == gidx(c.p, t) - glo
    &&& inb ==> beg[lg0] <= fill[lg0] < beg[lg0 + 1]
    &&& beg[nr] <= sx.len()
    &&& inb ==> fill2 == fill.update(lg0, (fill[lg0] + 1) as usize)
    &&& inb ==> sx2 == sx.update(fill[lg0] as int, xof(c, t) as u32)
    &&& inb ==> rep2 == (if fill[lg0] == beg[lg0] { rep.update(lg0, r as u32) } else { rep })
    &&& inb ==> fill[lg0] < sx.len()
    &&& !inb ==> fill2 == fill && sx2 == sx && rep2 == rep
}

proof fn lemma_place_same(c: CPlan, iv: Seq<Vec<u32>>, glo: int, nr: int, beg: Seq<usize>, fill: Seq<usize>, sx: Seq<u32>,
    rep: Seq<u32>, fill2: Seq<usize>, sx2: Seq<u32>, rep2: Seq<u32>, r: int, inb: bool, lg0: int)
    requires
        step_pre(c, iv, glo, nr, beg, fill, sx, rep, fill2, sx2, rep2, r, inb, lg0),
        inb,
        gplace(c, iv, glo, beg, fill, sx, rep, r, lg0),
    ensures
        gplace(c, iv, glo, beg, fill2, sx2, rep2, r + 1, lg0),
{
    let t = ids_tuple(iv, r);
    let lg = lg0;
    let f = fill[lg0] as int;
    assert(vset(c, iv, glo + lg, r + 1) == vset(c, iv, glo + lg, r).insert(dval(c, t)));
    lemma_sset_frame(c, sx, sx2, beg[lg] as int, f);
    assert(fill2[lg] == f + 1);
    assert(sset(c, sx2, beg[lg] as int, f + 1) == sset(c, sx2, beg[lg] as int, f).insert(xdec(c, sx2[f] as int)));
    assert(sx2[f] as int == xof(c, t));
    assert(xdec(c, sx2[f] as int) == dval(c, t));
    lemma_kf_rng(c.kx, t);
    assert forall|q: int| beg[lg] <= q < fill2[lg] implies xrng(c, #[trigger] sx2[q] as int) by {
        if q < f { assert(sx2[q] == sx[q]); }
    }
}

proof fn lemma_place_other(c: CPlan, iv: Seq<Vec<u32>>, glo: int, nr: int, beg: Seq<usize>, fill: Seq<usize>, sx: Seq<u32>,
    rep: Seq<u32>, fill2: Seq<usize>, sx2: Seq<u32>, rep2: Seq<u32>, r: int, inb: bool, lg0: int, lg: int)
    requires
        step_pre(c, iv, glo, nr, beg, fill, sx, rep, fill2, sx2, rep2, r, inb, lg0),
        0 <= lg < nr,
        !(inb && lg == lg0),
        gplace(c, iv, glo, beg, fill, sx, rep, r, lg),
    ensures
        gplace(c, iv, glo, beg, fill2, sx2, rep2, r + 1, lg),
{
    let t = ids_tuple(iv, r);
    assert(gidx(c.p, t) != glo + lg);
    assert(vset(c, iv, glo + lg, r + 1) == vset(c, iv, glo + lg, r));
    if inb {
        if lg < lg0 {
            assert(beg[lg + 1] <= beg[lg0]);
        } else {
            assert(beg[lg0 + 1] <= beg[lg]);
        }
        assert(beg[lg + 1] <= beg[nr]);
        assert(fill2[lg] == fill[lg]);
        lemma_sset_frame(c, sx, sx2, beg[lg] as int, fill[lg] as int);
        assert forall|q: int| beg[lg] <= q < fill2[lg] implies xrng(c, #[trigger] sx2[q] as int) by {
            assert(sx2[q] == sx[q]);
        }
        if fill[lg] > beg[lg] {
            assert(rep2[lg] == rep[lg]);
        }
    }
}

proof fn lemma_place_step(c: CPlan, iv: Seq<Vec<u32>>, glo: int, nr: int, beg: Seq<usize>, fill: Seq<usize>, sx: Seq<u32>,
    rep: Seq<u32>, fill2: Seq<usize>, sx2: Seq<u32>, rep2: Seq<u32>, r: int, inb: bool, lg0: int)
    requires
        step_pre(c, iv, glo, nr, beg, fill, sx, rep, fill2, sx2, rep2, r, inb, lg0),
        place_ok(c, iv, glo, nr, beg, fill, sx, rep, r),
    ensures
        place_ok(c, iv, glo, nr, beg, fill2, sx2, rep2, r + 1),
{
    assert forall|lg: int| 0 <= lg < nr implies #[trigger] gplace(c, iv, glo, beg, fill2, sx2, rep2, r + 1, lg) by {
        assert(gplace(c, iv, glo, beg, fill, sx, rep, r, lg));
        if inb && lg == lg0 {
            lemma_place_same(c, iv, glo, nr, beg, fill, sx, rep, fill2, sx2, rep2, r, inb, lg0);
        } else {
            lemma_place_other(c, iv, glo, nr, beg, fill, sx, rep, fill2, sx2, rep2, r, inb, lg0, lg);
        }
    }
}

#[verifier::opaque]
pub open spec fn skip_rows(c: CPlan, iv: Seq<Vec<u32>>, glo: int, nr: int, r0: int, r1: int) -> bool {
    forall|r: int| r0 <= r < r1 ==> #[trigger] cgood(c, ids_tuple(iv, r)) && !(glo <= gidx(c.p, ids_tuple(iv, r)) < glo + nr)
}

proof fn lemma_skip(c: CPlan, iv: Seq<Vec<u32>>, glo: int, nr: int, beg: Seq<usize>, fill: Seq<usize>, sx: Seq<u32>,
    rep: Seq<u32>, r0: int, r1: int)
    requires
        cplan_wf(c),
        forall|a: int, b: int| 0 <= a <= b <= nr ==> #[trigger] beg[a] <= #[trigger] beg[b],
        beg.len() == nr + 1,
        fill.len() == nr,
        rep.len() == nr,
        beg[nr] <= sx.len(),
        0 <= r0 <= r1 <= 0x1_0000_0000,
        place_ok(c, iv, glo, nr, beg, fill, sx, rep, r0),
        skip_rows(c, iv, glo, nr, r0, r1),
    ensures
        place_ok(c, iv, glo, nr, beg, fill, sx, rep, r1),
    decreases r1 - r0,
{
    reveal(skip_rows);
    if r0 < r1 {
        assert(cgood(c, ids_tuple(iv, r0)));
        assert(step_pre(c, iv, glo, nr, beg, fill, sx, rep, fill, sx, rep, r0, false, 0));
        lemma_place_step(c, iv, glo, nr, beg, fill, sx, rep, fill, sx, rep, r0, false, 0);
        lemma_skip(c, iv, glo, nr, beg, fill, sx, rep, r0 + 1, r1);
    }
}

proof fn lemma_gap(c: CPlan, iv: Seq<Vec<u32>>, lo: int, hi: int, nb: int, bw: int, pg: Seq<u32>, px: Seq<u32>,
    pp: Seq<u32>, off: Seq<usize>, fill: Seq<usize>, b: int, glo: int, nr: int, pos: int, q: int, k: int)
    requires
        pchunk_ok(c, iv, lo, hi, nb, bw, pg, px, pp, off, fill),
        0 <= b < nb,
        glo == b * bw,
        nr <= bw,
        off[b] <= k <= fill[b],
        forall|k2: int| off[b] <= k2 < k ==> #[trigger] pp[k2] < pos,
        lo <= pos <= q <= hi,
        k < fill[b] ==> q <= pp[k],
    ensures
        skip_rows(c, iv, glo, nr, pos, q),
{
    reveal(skip_rows);
    let a = off[b] as int;
    let e = fill[b] as int;
    assert(seg_ok(c, iv, lo, hi, bw, b, pg, px, pp, a, e));
    assert forall|r: int| pos <= r < q implies #[trigger] cgood(c, ids_tuple(iv, r))
        && !(glo <= gidx(c.p, ids_tuple(iv, r)) < glo + nr) by {
        let g = gidx(c.p, ids_tuple(iv, r));
        if glo <= g < glo + nr {
            assert(inb(g, b, bw));
            assert(listed(pp, a, e, r));
            let k2 = choose|k2: int| a <= k2 < e && pp[k2] == r;
            if k2 < k {
                assert(pp[k2] < pos);
            } else if k2 > k {
                assert(pp[k] < pp[k2]);
            }
        }
    }
}

/// Place the bucket's tuples into their groups' segments, reading only the bucket's entries of each chunk (`false`: a
/// segment overflows).
#[verifier::spinoff_prover]
fn cd_scatter(c: &CPlan, outs: &Vec<PChunk>, starts: &Vec<usize>, n: usize, nb: usize, bw: usize, b: usize, glo: usize,
    ghi: usize, beg: &Vec<usize>, fill: &mut Vec<usize>, sx: &mut Vec<u32>, rep: &mut Vec<u32>, Ghost(iv): Ghost<Seq<Vec<u32>>>)
    -> (ok: bool)
    requires
        cplan_wf(*c),
        outs_ok(*c, iv, outs@, starts@, n as int, nb as int, bw as int),
        n < 0x1_0000_0000,
        b < nb,
        glo == b * bw,
        glo <= ghi,
        ghi - glo <= bw,
        beg@.len() == ghi - glo + 1,
        forall|a: int, b2: int| 0 <= a <= b2 <= ghi - glo ==> #[trigger] beg@[a] <= #[trigger] beg@[b2],
        beg@[(ghi - glo) as int] <= old(sx)@.len(),
        old(fill)@.len() == ghi - glo,
        old(rep)@.len() == ghi - glo,
        forall|lg: int| 0 <= lg < ghi - glo ==> #[trigger] old(fill)@[lg] == beg@[lg],
    ensures
        final(sx)@.len() == old(sx)@.len(),
        final(fill)@.len() == ghi - glo,
        final(rep)@.len() == ghi - glo,
        ok ==> place_ok(*c, iv, glo as int, (ghi - glo) as int, beg@, final(fill)@, final(sx)@, final(rep)@, n as int),
    no_unwind
{
    let nr = ghi - glo;
    proof {
        assert forall|lg: int| 0 <= lg < nr implies #[trigger] gplace(*c, iv, glo as int, beg@, fill@, sx@, rep@, 0, lg) by {
            assert(fill@[lg] == beg@[lg]);
            assert(beg@[lg] <= beg@[lg + 1]);
        }
    }
    let nt = outs.len();
    let mut t: usize = 0;
    while t < nt
        invariant
            cplan_wf(*c),
            outs_ok(*c, iv, outs@, starts@, n as int, nb as int, bw as int),
            n < 0x1_0000_0000,
            nt == outs@.len(),
            b < nb,
            glo == b * bw,
            glo <= ghi,
            nr == ghi - glo,
            nr <= bw,
            beg@.len() == nr + 1,
            forall|a: int, b2: int| 0 <= a <= b2 <= nr ==> #[trigger] beg@[a] <= #[trigger] beg@[b2],
            beg@[nr as int] <= sx@.len(),
            sx@.len() == old(sx)@.len(),
            fill@.len() == nr,
            rep@.len() == nr,
            t <= nt,
            place_ok(*c, iv, glo as int, nr as int, beg@, fill@, sx@, rep@, starts@[t as int] as int),
        decreases nt - t,
    {
        let o = &outs[t];
        let lo = starts[t];
        let hi = starts[t + 1];
        proof {
            assert(pchunk_ok(*c, iv, lo as int, hi as int, nb as int, bw as int, o.pg@, o.px@, o.pp@, o.off@, o.fill@));
            assert(starts@[t as int] <= starts@[t + 1]);
            lemma_starts_bound(starts@, nt as int, t as int + 1);
            assert(seg_ok(*c, iv, lo as int, hi as int, bw as int, b as int, o.pg@, o.px@, o.pp@, o.off@[b as int] as int,
                o.fill@[b as int] as int));
        }
        let a = o.off[b];
        let e = o.fill[b];
        let ghost mut pos: int = lo as int;
        let mut k: usize = a;
        while k < e
            invariant
                cplan_wf(*c),
                n < 0x1_0000_0000,
                b < nb,
                glo == b * bw,
                glo <= ghi,
                nr == ghi - glo,
                nr <= bw,
                beg@.len() == nr + 1,
                forall|a2: int, b2: int| 0 <= a2 <= b2 <= nr ==> #[trigger] beg@[a2] <= #[trigger] beg@[b2],
                beg@[nr as int] <= sx@.len(),
                sx@.len() == old(sx)@.len(),
                fill@.len() == nr,
                rep@.len() == nr,
                lo <= hi <= n,
                pchunk_ok(*c, iv, lo as int, hi as int, nb as int, bw as int, o.pg@, o.px@, o.pp@, o.off@, o.fill@),
                seg_ok(*c, iv, lo as int, hi as int, bw as int, b as int, o.pg@, o.px@, o.pp@, a as int, e as int),
                a == o.off@[b as int],
                e == o.fill@[b as int],
                a <= k <= e,
                lo <= pos <= hi,
                k == a ==> pos == lo,
                k > a ==> pos == o.pp@[k - 1] + 1,
                forall|k2: int| a <= k2 < k ==> #[trigger] o.pp@[k2] < pos,
                place_ok(*c, iv, glo as int, nr as int, beg@, fill@, sx@, rep@, pos),
            decreases e - k,
        {
            let p = o.pp[k];
            proof {
                assert(pent(*c, iv, lo as int, hi as int, bw as int, b as int, o.pg@, o.px@, o.pp@, k as int));
                if k > a {
                    assert(o.pp@[k - 1] < o.pp@[k as int]);
                }
                lemma_gap(*c, iv, lo as int, hi as int, nb as int, bw as int, o.pg@, o.px@, o.pp@, o.off@, o.fill@,
                    b as int, glo as int, nr as int, pos, p as int, k as int);
                lemma_skip(*c, iv, glo as int, nr as int, beg@, fill@, sx@, rep@, pos, p as int);
            }
            let ghost r = p as int;
            let g = o.pg[k] as usize;
            let ghost f0 = fill@;
            let ghost s0 = sx@;
            let ghost r0 = rep@;
            let inb = glo <= g && g < ghi;
            let ghost lg0 = g - glo;
            if inb {
                let lg = g - glo;
                let f = fill[lg];
                proof {
                    assert(gplace(*c, iv, glo as int, beg@, fill@, sx@, rep@, r, lg as int));
                    assert(beg@[lg + 1] <= beg@[nr as int]);
                }
                if f >= beg[lg + 1] {
                    return false;
                }
                sx[f] = o.px[k];
                if f == beg[lg] {
                    rep[lg] = p;
                }
                fill[lg] = f + 1;
            }
            proof {
                assert(cgood(*c, ids_tuple(iv, r)));
                assert(step_pre(*c, iv, glo as int, nr as int, beg@, f0, s0, r0, fill@, sx@, rep@, r, inb, lg0 as int));
                lemma_place_step(*c, iv, glo as int, nr as int, beg@, f0, s0, r0, fill@, sx@, rep@, r, inb, lg0 as int);
                pos = r + 1;
            }
            k = k + 1;
        }
        proof {
            assert(k == e);
            assert(pchunk_ok(*c, iv, lo as int, hi as int, nb as int, bw as int, o.pg@, o.px@, o.pp@, o.off@, o.fill@));
            assert(0 <= b < nb);
            assert(glo == b * bw);
            assert(nr <= bw);
            assert(o.off@[b as int] <= k <= o.fill@[b as int]);
            assert(forall|k2: int| o.off@[b as int] <= k2 < k ==> #[trigger] o.pp@[k2] < pos);
            assert(lo <= pos <= hi);
            lemma_gap(*c, iv, lo as int, hi as int, nb as int, bw as int, o.pg@, o.px@, o.pp@, o.off@, o.fill@,
                b as int, glo as int, nr as int, pos, hi as int, k as int);
            let ghost cc = *c;
            let ghost g0 = glo as int;
            let ghost n0 = nr as int;
            let ghost h0 = hi as int;
            lemma_skip(cc, iv, g0, n0, beg@, fill@, sx@, rep@, pos, h0);
        }
        t = t + 1;
    }
    true
}

proof fn lemma_starts_bound(starts: Seq<usize>, nt: int, t: int)
    requires
        starts.len() == nt + 1,
        forall|q: int| 0 <= q < nt ==> #[trigger] starts[q] <= starts[q + 1],
        0 <= t <= nt,
    ensures starts[t] <= starts[nt],
    decreases nt - t,
{
    if t < nt {
        lemma_starts_bound(starts, nt, t + 1);
    }
}

/// Count the distinct values of the segment `a .. e` with a bitmap of the offsets (all clear before and after).
#[verifier::spinoff_prover]
fn cd_count1(c: &CPlan, a: usize, e: usize, sx: &Vec<u32>, seen: &mut Vec<u64>) -> (d: i64)
    requires
        cplan_wf(*c),
        a <= e <= sx@.len(),
        sx@.len() < 0x1_0000_0000,
        forall|y: int| a <= y < e ==> xrng(*c, #[trigger] sx@[y] as int),
        old(seen)@.len() == c.xr / 64 + 1,
        forall|w: int| 0 <= w < old(seen)@.len() ==> #[trigger] old(seen)@[w] == 0,
    ensures
        final(seen)@.len() == old(seen)@.len(),
        forall|w: int| 0 <= w < final(seen)@.len() ==> #[trigger] final(seen)@[w] == 0,
        sset(*c, sx@, a as int, e as int).finite(),
        d as int == sset(*c, sx@, a as int, e as int).len(),
    no_unwind
{
    let ghost nw = seen@.len();
    let mut d: i64 = 0;
    let mut q: usize = a;
    proof {
        assert forall|y: int| xrng(*c, y) implies (bit(seen@, y) == sset(*c, sx@, a as int, a as int).contains(xdec(*c, y))) by {
            vstd::arithmetic::div_mod::lemma_div_is_ordered(y, c.xr as int, 64);
            vstd::arithmetic::div_mod::lemma_mod_pos_bound(y, 64);
            lemma_bit_zero((y % 64) as u64);
        }
    }
    while q < e
        invariant
            cplan_wf(*c),
            a <= q <= e,
            e <= sx@.len(),
            sx@.len() < 0x1_0000_0000,
            seen@.len() == nw,
            nw == c.xr / 64 + 1,
            forall|y: int| xrng(*c, y) ==> (bit(seen@, y) == sset(*c, sx@, a as int, q as int).contains(xdec(*c, y))),
            forall|w: int| 0 <= w < nw && #[trigger] seen@[w] != 0 ==> exists|q2: int| a <= q2 < q && sx@[q2] / 64 == w,
            forall|y: int| a <= y < e ==> xrng(*c, #[trigger] sx@[y] as int),
            sset(*c, sx@, a as int, q as int).finite(),
            d as int == sset(*c, sx@, a as int, q as int).len(),
            d <= q - a,
        decreases e - q,
    {
        let y = sx[q] as usize;
        let wi = y / 64;
        let bi = (y % 64) as u64;
        let ghost sq = sset(*c, sx@, a as int, q as int);
        proof {
            assert(xrng(*c, y as int));
            assert(sset(*c, sx@, a as int, q + 1) == sq.insert(xdec(*c, y as int)));
            vstd::arithmetic::div_mod::lemma_div_is_ordered(y as int, c.xr as int, 64);
        }
        let wd = seen[wi];
        if (wd >> bi) & 1u64 != 1u64 {
            let ghost before = seen@;
            seen[wi] = wd | (1u64 << bi);
            d = d + 1;
            proof {
                assert(!bit(before, y as int));
                assert(!sq.contains(xdec(*c, y as int)));
                assert(sq.insert(xdec(*c, y as int)).len() == sq.len() + 1);
                assert forall|z: int| xrng(*c, z) implies (bit(seen@, z)
                    == sset(*c, sx@, a as int, q + 1).contains(xdec(*c, z))) by {
                    vstd::arithmetic::div_mod::lemma_mod_pos_bound(z, 64);
                    if z / 64 == wi as int {
                        lemma_bit_set(wd, bi, (z % 64) as u64);
                        if z % 64 == bi as int {
                            lemma_word_bit(z, y as int);
                        } else {
                            assert(z != y as int);
                            if xdec(*c, z) == xdec(*c, y as int) {
                                lemma_xdec_inj(*c, z, y as int);
                            }
                        }
                    } else {
                        vstd::arithmetic::div_mod::lemma_div_is_ordered(z, c.xr as int, 64);
                        assert(seen@[z / 64] == before[z / 64]);
                        assert(z != y as int);
                        if xdec(*c, z) == xdec(*c, y as int) {
                            lemma_xdec_inj(*c, z, y as int);
                        }
                    }
                }
                assert forall|w: int| 0 <= w < nw && #[trigger] seen@[w] != 0 implies exists|q2: int| a <= q2 < q + 1
                    && sx@[q2] / 64 == w by {
                    if w == wi as int {
                        assert(sx@[q as int] / 64 == w);
                    } else {
                        assert(seen@[w] == before[w]);
                        let q2 = choose|q2: int| a <= q2 < q && sx@[q2] / 64 == w;
                        assert(a <= q2 < q + 1 && sx@[q2] / 64 == w);
                    }
                }
            }
        } else {
            proof {
                assert(bit(seen@, y as int));
                assert(sq.contains(xdec(*c, y as int)));
                assert(sq.insert(xdec(*c, y as int)) =~= sq);
                assert forall|w: int| 0 <= w < nw && #[trigger] seen@[w] != 0 implies exists|q2: int| a <= q2 < q + 1
                    && sx@[q2] / 64 == w by {
                    let q2 = choose|q2: int| a <= q2 < q && sx@[q2] / 64 == w;
                    assert(a <= q2 < q + 1 && sx@[q2] / 64 == w);
                }
            }
        }
        q = q + 1;
    }
    // clear the words this segment set
    let mut q3: usize = a;
    while q3 < e
        invariant
            a <= q3 <= e,
            e <= sx@.len(),
            seen@.len() == nw,
            nw == c.xr / 64 + 1,
            forall|y: int| a <= y < e ==> xrng(*c, #[trigger] sx@[y] as int),
            forall|w: int| 0 <= w < nw && #[trigger] seen@[w] != 0 ==> exists|q2: int| q3 <= q2 < e && sx@[q2] / 64 == w,
        decreases e - q3,
    {
        let y = sx[q3] as usize;
        proof {
            assert(xrng(*c, y as int));
            vstd::arithmetic::div_mod::lemma_div_is_ordered(y as int, c.xr as int, 64);
        }
        let wi = y / 64;
        let ghost before = seen@;
        seen[wi] = 0;
        proof {
            assert forall|w: int| 0 <= w < nw && #[trigger] seen@[w] != 0 implies exists|q2: int| q3 + 1 <= q2 < e
                && sx@[q2] / 64 == w by {
                assert(w != wi as int);
                assert(seen@[w] == before[w]);
                let q2 = choose|q2: int| q3 <= q2 < e && sx@[q2] / 64 == w;
                assert(q2 != q3 as int);
            }
        }
        q3 = q3 + 1;
    }
    proof {
        assert forall|w: int| 0 <= w < seen@.len() implies #[trigger] seen@[w] == 0 by {
            if seen@[w] != 0 {
                let q2 = choose|q2: int| e <= q2 < e && sx@[q2] / 64 == w;
            }
        }
    }
    d
}

/// Count each group's distinct values (`cd_count1` per group segment, one bitmap of the offsets).
#[verifier::spinoff_prover]
fn cd_distinct(c: &CPlan, nr: usize, beg: &Vec<usize>, fill: &Vec<usize>, sx: &Vec<u32>, seen: &mut Vec<u64>,
    dc: &mut Vec<i64>, Ghost(iv): Ghost<Seq<Vec<u32>>>, Ghost(glo): Ghost<int>, Ghost(rep): Ghost<Seq<u32>>, Ghost(n): Ghost<int>)
    -> (ok: bool)
    requires
        cplan_wf(*c),
        nr <= DMAX_SPACE,
        beg@.len() == nr + 1,
        fill@.len() == nr,
        forall|a: int, b: int| 0 <= a <= b <= nr ==> #[trigger] beg@[a] <= #[trigger] beg@[b],
        beg@[nr as int] <= sx@.len(),
        place_ok(*c, iv, glo, nr as int, beg@, fill@, sx@, rep, n),
        old(seen)@.len() == c.xr / 64 + 1,
        forall|w: int| 0 <= w < old(seen)@.len() ==> #[trigger] old(seen)@[w] == 0,
        old(dc)@.len() == nr,
        n < 0x1_0000_0000,
        sx@.len() < 0x1_0000_0000,
    ensures
        final(dc)@.len() == nr,
        ok ==> forall|lg: int| 0 <= lg < nr ==> #[trigger] final(dc)@[lg] as int == vset(*c, iv, glo + lg, n).len(),
    no_unwind
{
    let mut lg: usize = 0;
    while lg < nr
        invariant
            cplan_wf(*c),
            nr <= DMAX_SPACE,
            beg@.len() == nr + 1,
            fill@.len() == nr,
            forall|a: int, b: int| 0 <= a <= b <= nr ==> #[trigger] beg@[a] <= #[trigger] beg@[b],
            beg@[nr as int] <= sx@.len(),
            place_ok(*c, iv, glo, nr as int, beg@, fill@, sx@, rep, n),
            seen@.len() == c.xr / 64 + 1,
            forall|w: int| 0 <= w < seen@.len() ==> #[trigger] seen@[w] == 0,
            dc@.len() == nr,
            n < 0x1_0000_0000,
            sx@.len() < 0x1_0000_0000,
            lg <= nr,
            forall|l2: int| 0 <= l2 < lg ==> #[trigger] dc@[l2] as int == vset(*c, iv, glo + l2, n).len(),
        decreases nr - lg,
    {
        proof {
            assert(gplace(*c, iv, glo, beg@, fill@, sx@, rep, n, lg as int));
            assert(beg@[lg + 1] <= beg@[nr as int]);
        }
        let a = beg[lg];
        let e = fill[lg];
        let d = cd_count1(c, a, e, sx, seen);
        proof {
            assert(sset(*c, sx@, a as int, e as int) == vset(*c, iv, glo + lg, n));
        }
        let ghost before = dc@;
        dc[lg] = d;
        proof {
            assert forall|l2: int| 0 <= l2 < lg + 1 implies #[trigger] dc@[l2] as int == vset(*c, iv, glo + l2, n).len() by {
                if l2 < lg { assert(dc@[l2] == before[l2]); }
            }
        }
        lg = lg + 1;
    }
    true
}

/// Group `lg` of the bucket starting at group `glo`: its count is the number of its values, and a counted group
/// has a member tuple `rep[lg]`.
pub open spec fn bok(c: CPlan, iv: Seq<Vec<u32>>, glo: int, n: int, dc: Seq<i64>, rep: Seq<u32>, lg: int) -> bool {
    &&& dc[lg] as int == vset(c, iv, glo + lg, n).len()
    &&& dc[lg] > 0 ==> rep[lg] < n && cgood(c, ids_tuple(iv, rep[lg] as int))
            && gidx(c.p, ids_tuple(iv, rep[lg] as int)) == glo + lg
}

/// Pass 2 for the bucket of groups `glo .. ghi` (`false`: the placement or a count does not fit).
#[verifier::spinoff_prover]
pub fn cd_bucket(c: &CPlan, outs: &Vec<PChunk>, starts: &Vec<usize>, n: usize, nb: usize, bw: usize, b: usize, glo: usize,
    ghi: usize, cnt: &mut Vec<usize>, fill: &mut Vec<usize>, sx: &mut Vec<u32>, rep: &mut Vec<u32>, seen: &mut Vec<u64>,
    dc: &mut Vec<i64>, Ghost(iv): Ghost<Seq<Vec<u32>>>) -> (ok: bool)
    requires
        cplan_wf(*c),
        outs_ok(*c, iv, outs@, starts@, n as int, nb as int, bw as int),
        n < 0x1_0000_0000,
        b < nb,
        glo == b * bw,
        glo <= ghi,
        ghi - glo <= bw,
        ghi - glo <= DMAX_SPACE,
        old(cnt)@.len() == ghi - glo + 1,
        old(fill)@.len() == ghi - glo,
        old(rep)@.len() == ghi - glo,
        old(dc)@.len() == ghi - glo,
        old(sx)@.len() < 0x1_0000_0000,
        old(seen)@.len() == c.xr / 64 + 1,
        forall|w: int| 0 <= w < old(seen)@.len() ==> #[trigger] old(seen)@[w] == 0,
    ensures
        final(dc)@.len() == ghi - glo,
        final(rep)@.len() == ghi - glo,
        ok ==> forall|lg: int| 0 <= lg < ghi - glo ==> #[trigger] bok(*c, iv, glo as int, n as int, final(dc)@, final(rep)@, lg),
    no_unwind
{
    let nr = ghi - glo;
    cd_count(outs, b, glo, ghi, cnt);
    let cap = sx.len();
    if !cd_prefix(cnt, nr, cap) {
        return false;
    }
    let mut lg: usize = 0;
    while lg < nr
        invariant
            nr == ghi - glo,
            cnt@.len() == nr + 1,
            fill@.len() == nr,
            lg <= nr,
            forall|l2: int| 0 <= l2 < lg ==> #[trigger] fill@[l2] == cnt@[l2],
        decreases nr - lg,
    {
        let v = cnt[lg];
        let ghost before = fill@;
        fill[lg] = v;
        proof {
            assert forall|l2: int| 0 <= l2 < lg + 1 implies #[trigger] fill@[l2] == cnt@[l2] by {
                if l2 < lg { assert(fill@[l2] == before[l2]); }
            }
        }
        lg = lg + 1;
    }
    if !cd_scatter(c, outs, starts, n, nb, bw, b, glo, ghi, cnt, fill, sx, rep, Ghost(iv)) {
        return false;
    }
    let ghost rp = rep@;
    if !cd_distinct(c, nr, cnt, fill, sx, seen, dc, Ghost(iv), Ghost(glo as int), Ghost(rp), Ghost(n as int)) {
        return false;
    }
    proof {
        assert forall|l: int| 0 <= l < nr implies #[trigger] bok(*c, iv, glo as int, n as int, dc@, rep@, l) by {
            assert(gplace(*c, iv, glo as int, cnt@, fill@, sx@, rp, n as int, l));
            assert(dc@[l] as int == vset(*c, iv, glo + l, n as int).len());
            if dc@[l] > 0 && fill@[l] == cnt@[l] {
                assert(sset(*c, sx@, cnt@[l] as int, fill@[l] as int) == Set::<Val>::empty());
                assert(Set::<Val>::empty().len() == 0);
            }
        }
    }
    true
}

/// One pass-2 task: the bucket of groups `glo .. ghi`.
pub struct CTask2 {
    pub plan: Arc<CPlan>,
    pub outs: Arc<Vec<PChunk>>,
    pub starts: Arc<Vec<usize>>,
    pub n: usize,
    pub nb: usize,
    pub bw: usize,
    pub b: usize,
    pub glo: usize,
    pub ghi: usize,
    pub iv: Ghost<Seq<Vec<u32>>>,
    pub cnt: Vec<usize>,
    pub fill: Vec<usize>,
    pub sx: Vec<u32>,
    pub rep: Vec<u32>,
    pub seen: Vec<u64>,
    pub dc: Vec<i64>,
}

impl WorkerTask for CTask2 {
    type Output = (Vec<i64>, Vec<u32>, bool);

    open spec fn pre(&self) -> bool {
        &&& cplan_wf(*self.plan)
        &&& outs_ok(*self.plan, self.iv@, (*self.outs)@, (*self.starts)@, self.n as int, self.nb as int, self.bw as int)
        &&& self.n < 0x1_0000_0000
        &&& self.b < self.nb
        &&& self.glo == self.b * self.bw
        &&& self.ghi - self.glo <= self.bw
        &&& self.glo <= self.ghi
        &&& self.ghi - self.glo <= DMAX_SPACE
        &&& self.cnt@.len() == self.ghi - self.glo + 1
        &&& self.fill@.len() == self.ghi - self.glo
        &&& self.rep@.len() == self.ghi - self.glo
        &&& self.dc@.len() == self.ghi - self.glo
        &&& self.sx@.len() < 0x1_0000_0000
        &&& self.seen@.len() == self.plan.xr / 64 + 1
        &&& forall|w: int| 0 <= w < self.seen@.len() ==> #[trigger] self.seen@[w] == 0
    }

    open spec fn post(&self, out: (Vec<i64>, Vec<u32>, bool)) -> bool {
        &&& out.0@.len() == self.ghi - self.glo
        &&& out.1@.len() == self.ghi - self.glo
        &&& out.2 ==> forall|lg: int| 0 <= lg < self.ghi - self.glo ==>
                #[trigger] bok(*self.plan, self.iv@, self.glo as int, self.n as int, out.0@, out.1@, lg)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.glo as u64, self.ghi as u64)
    }

    fn run(self) -> (out: (Vec<i64>, Vec<u32>, bool)) {
        let CTask2 { plan, outs, starts, n, nb, bw, b, glo, ghi, iv, cnt, fill, sx, rep, seen, dc } = self;
        let mut cnt = cnt;
        let mut fill = fill;
        let mut sx = sx;
        let mut rep = rep;
        let mut seen = seen;
        let mut dc = dc;
        let pr: &CPlan = &*plan;
        let orf: &Vec<PChunk> = &*outs;
        let sr: &Vec<usize> = &*starts;
        let ok = cd_bucket(pr, orf, sr, n, nb, bw, b, glo, ghi, &mut cnt, &mut fill, &mut sx, &mut rep, &mut seen, &mut dc, iv);
        (dc, rep, ok)
    }
}

/// The bucket boundaries: bucket `x` of width `bw` covers groups `x * bw .. bhi(x)`.
pub open spec fn bhi(x: int, bw: int, space: int) -> int {
    if (x + 1) * bw < space { (x + 1) * bw } else { space }
}

/// Pass 1 on workers: per chunk of the list its groups and offsets, and per bucket a size hint (`None`: a chunk
/// failed).
#[verifier::spinoff_prover]
fn run_pass1(cp: &Arc<CPlan>, ids: &Arc<Vec<Vec<u32>>>, n: usize, workers: usize, nb: usize, bw: usize,
    dispatch: &mut Dispatch) -> (r: Option<(Vec<PChunk>, Vec<usize>, Vec<usize>)>)
    requires
        cplan_wf(**cp),
        ids_len_ok((**ids)@, n as int),
        n < 0x1_0000_0000,
        1 <= workers <= MAX_WORKERS,
        bw >= 1,
        nb <= 64,
    ensures
        r matches Some((outs, starts, sizes)) ==> outs_ok(**cp, (**ids)@, outs@, starts@, n as int, nb as int, bw as int)
            && sizes@.len() == nb && (forall|x: int| 0 <= x < nb ==> #[trigger] sizes@[x] <= n)
            && (forall|q: int| 0 <= q < n ==> #[trigger] cgood(**cp, ids_tuple((**ids)@, q))),
{
    let c: &CPlan = &**cp;
    let ghost gc = *c;
    let ghost iv = (**ids)@;
    let span = c.p.span;
    proof {
        assert(span * BW <= MAX_SPAN * BW) by (nonlinear_arith) requires span <= MAX_SPAN;
    }
    let nt = task_count(n, workers);
    let size = n / nt;
    proof {
        assert(size * nt <= n) by (nonlinear_arith) requires size == n / nt, nt >= 1;
    }
    let sw = span * BW;
    let mut tasks: Vec<CTask1> = Vec::with_capacity(nt);
    let mut starts: Vec<usize> = Vec::with_capacity(nt + 1);
    let mut q: usize = 0;
    while q < nt
        invariant
            1 <= nt <= MAX_WORKERS,
            size * nt <= n,
            n < 0x1_0000_0000,
            q <= nt,
            **cp == gc,
            cplan_wf(gc),
            (**ids)@ == iv,
            ids_len_ok(iv, n as int),
            sw == gc.p.span * BW,
            bw >= 1,
            nb <= 64,
            tasks@.len() == q,
            starts@.len() == q,
            forall|t: int| 0 <= t < q ==> #[trigger] starts@[t] as int == chunk_lo(t, size as int, nt as int, n as int),
            forall|t: int| 0 <= t < q ==> (#[trigger] tasks@[t]).pre() && *tasks@[t].plan == gc && (*tasks@[t].ids)@ == iv
                && tasks@[t].nb == nb && tasks@[t].bw == bw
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
        let stk: Vec<i128> = padded(sw, 0i128);
        let sst: Vec<u32> = padded(sw, 0u32);
        let gix: Vec<usize> = padded(BW, 0usize);
        let bv: Vec<i128> = Vec::new();
        let bs: Vec<u32> = Vec::new();
        let gs: Vec<u32> = if nb == 1 { Vec::new() } else { zeros_u32(hi - lo) };
        let xs: Vec<u32> = if nb == 1 { Vec::new() } else { zeros_u32(hi - lo) };
        let hist: Vec<usize> = padded(nb, 0usize);
        let pg: Vec<u32> = zeros_u32(hi - lo);
        let px: Vec<u32> = zeros_u32(hi - lo);
        let pp: Vec<u32> = zeros_u32(hi - lo);
        let off: Vec<usize> = padded(nb + 1, 0usize);
        let fill: Vec<usize> = padded(nb, 0usize);
        tasks.push(CTask1 { plan: cp.clone(), ids: ids.clone(), n, lo, hi, nb, bw, stk, sst, gix, bv, bs, gs, xs, hist,
            pg, px, pp, off, fill });
        starts.push(lo);
        q = q + 1;
    }
    starts.push(n);
    let ghost ts = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { return None; },
    };
    let mut sizes: Vec<usize> = filled(nb, 0usize);
    let mut t: usize = 0;
    while t < nt
        invariant
            1 <= nt <= MAX_WORKERS,
            outs@.len() == nt,
            sizes@.len() == nb,
            forall|x: int| 0 <= x < nb ==> #[trigger] sizes@[x] <= n,
            t <= nt,
            forall|x: int| 0 <= x < t ==> (#[trigger] outs@[x]).ok,
            nb <= 64,
        decreases nt - t,
    {
        if !outs[t].ok {
            return None;
        }
        let ho = &outs[t].off;
        let hf = &outs[t].fill;
        let mut b: usize = 0;
        while b < nb
            invariant sizes@.len() == nb, b <= nb, forall|x: int| 0 <= x < nb ==> #[trigger] sizes@[x] <= n,
            decreases nb - b,
        {
            if b < ho.len() && b < hf.len() && ho[b] <= hf[b] {
                let v = hf[b] - ho[b];
                let ghost before = sizes@;
                if v <= n - sizes[b] {
                    sizes[b] = sizes[b] + v;
                } else {
                    sizes[b] = n;
                }
                proof {
                    assert forall|x: int| 0 <= x < nb implies #[trigger] sizes@[x] <= n by {
                        if x != b { assert(sizes@[x] == before[x]); }
                    }
                }
            }
            b = b + 1;
        }
        t = t + 1;
    }
    proof {
        assert(chunk_lo(0, size as int, nt as int, n as int) == 0);
        assert(starts@[nt as int] == n);
        assert forall|x: int| 0 <= x < nt implies #[trigger] starts@[x] <= starts@[x + 1] by {
            lemma_chunk(x, size as int, nt as int, n as int);
            if x + 1 == nt { assert(chunk_lo(nt as int, size as int, nt as int, n as int) == n); }
        }
        assert forall|x: int| 0 <= x < nt implies #[trigger] pchunk_ok(gc, iv, starts@[x] as int, starts@[x + 1] as int,
            nb as int, bw as int, outs@[x].pg@, outs@[x].px@, outs@[x].pp@, outs@[x].off@, outs@[x].fill@) by {
            assert(ts[x].post(outs@[x]));
            assert(outs@[x].ok);
            if x + 1 == nt {
                assert(chunk_lo(nt as int, size as int, nt as int, n as int) == n);
            }
        }
        assert(outs_ok(gc, iv, outs@, starts@, n as int, nb as int, bw as int));
        lemma_outs_good(gc, iv, outs@, starts@, n as int, nb as int, bw as int, nt as int);
    }
    Some((outs, starts, sizes))
}

/// Pass 2 on workers: per bucket of groups its counts and members (`None`: a bucket failed).
#[verifier::spinoff_prover]
fn run_pass2(cp: &Arc<CPlan>, oa: &Arc<Vec<PChunk>>, sa: &Arc<Vec<usize>>, sizes: &Vec<usize>,
    n: usize, nb: usize, bw: usize, dispatch: &mut Dispatch, Ghost(iv): Ghost<Seq<Vec<u32>>>)
    -> (r: Option<Vec<(Vec<i64>, Vec<u32>, bool)>>)
    requires
        cplan_wf(**cp),
        outs_ok(**cp, iv, (**oa)@, (**sa)@, n as int, nb as int, bw as int),
        n < 0x1_0000_0000,
        1 <= bw <= cp.p.space,
        1 <= nb <= 64,
        nb as int == (cp.p.space as int + bw as int - 1) / (bw as int),
        sizes@.len() == nb,
        forall|x: int| 0 <= x < nb ==> #[trigger] sizes@[x] <= n,
    ensures
        r matches Some(outs2) ==> outs2@.len() == nb && forall|x: int| 0 <= x < nb ==> {
            &&& (#[trigger] outs2@[x]).2
            &&& outs2@[x].0@.len() == bhi(x, bw as int, cp.p.space as int) - x * bw
            &&& outs2@[x].1@.len() == bhi(x, bw as int, cp.p.space as int) - x * bw
            &&& forall|lg: int| 0 <= lg < bhi(x, bw as int, cp.p.space as int) - x * bw ==>
                    #[trigger] bok(**cp, iv, x * bw, n as int, outs2@[x].0@, outs2@[x].1@, lg)
        },
{
    let c: &CPlan = &**cp;
    let ghost gc = *c;
    let space = c.p.space;
    let mut tasks2: Vec<CTask2> = Vec::with_capacity(nb);
    let mut b: usize = 0;
    while b < nb
        invariant
            **cp == gc,
            cplan_wf(gc),
            outs_ok(gc, iv, (**oa)@, (**sa)@, n as int, nb as int, bw as int),
            n < 0x1_0000_0000,
            1 <= bw <= space,
            space == gc.p.space,
            nb as int == (space as int + bw as int - 1) / (bw as int),
            sizes@.len() == nb,
            forall|x: int| 0 <= x < nb ==> #[trigger] sizes@[x] <= n,
            b <= nb,
            tasks2@.len() == b,
            forall|x: int| 0 <= x < b ==> (#[trigger] tasks2@[x]).pre() && *tasks2@[x].plan == gc && tasks2@[x].iv@ == iv
                && tasks2@[x].n == n && tasks2@[x].glo == x * bw && tasks2@[x].ghi == bhi(x, bw as int, space as int),
        decreases nb - b,
    {
        proof {
            assert(b * bw < space) by (nonlinear_arith) requires b < (space as int + bw as int - 1) / (bw as int), bw >= 1;
            assert((b + 1) * bw == b * bw + bw) by (nonlinear_arith);
            assert(space <= DMAX_SPACE);
        }
        let glo = b * bw;
        let ghi = if glo + bw < space { glo + bw } else { space };
        let nr = ghi - glo;
        let cnt: Vec<usize> = zeros_usize(nr + 1);
        let fill: Vec<usize> = zeros_usize(nr);
        let sx: Vec<u32> = zeros_u32(sizes[b]);
        let rep: Vec<u32> = zeros_u32(nr);
        let seen: Vec<u64> = zeros_u64(cp.xr / 64 + 1);
        let dc: Vec<i64> = zeros_i64(nr);
        let ghost tb = tasks2@;
        let task = CTask2 { plan: cp.clone(), outs: oa.clone(), starts: sa.clone(), n, nb, bw, b, glo, ghi, iv: Ghost(iv), cnt, fill, sx,
            rep, seen, dc };
        proof {
            assert(nr <= bw);
            assert(task.seen@.len() == gc.xr / 64 + 1);
            assert(task.sx@.len() <= n);
            assert(task.ghi == bhi(b as int, bw as int, space as int));
            assert(task.pre());
        }
        tasks2.push(task);
        proof {
            assert forall|x: int| 0 <= x < b + 1 implies (#[trigger] tasks2@[x]).pre() && *tasks2@[x].plan == gc && tasks2@[x].iv@ == iv
                && tasks2@[x].n == n && tasks2@[x].glo == x * bw && tasks2@[x].ghi == bhi(x, bw as int, space as int) by {
                if x < b { assert(tasks2@[x] == tb[x]); }
            }
        }
        b = b + 1;
    }
    let ghost ts2 = tasks2@;
    let outs2 = match fork_join(dispatch, tasks2) {
        Ok(o) => o,
        Err(_) => { return None; },
    };
    let mut t: usize = 0;
    while t < nb
        invariant
            outs2@.len() == nb,
            ts2.len() == nb,
            space == gc.p.space,
            t <= nb,
            forall|x: int| 0 <= x < nb ==> (#[trigger] ts2[x]).post(outs2@[x]) && *ts2[x].plan == gc && ts2[x].iv@ == iv
                && ts2[x].n == n && ts2[x].glo == x * bw && ts2[x].ghi == bhi(x, bw as int, space as int),
            forall|x: int| 0 <= x < t ==> (#[trigger] outs2@[x]).2,
        decreases nb - t,
    {
        if !outs2[t].2 {
            return None;
        }
        t = t + 1;
    }
    proof {
        assert forall|x: int| 0 <= x < nb implies {
            &&& (#[trigger] outs2@[x]).2
            &&& outs2@[x].0@.len() == bhi(x, bw as int, space as int) - x * bw
            &&& outs2@[x].1@.len() == bhi(x, bw as int, space as int) - x * bw
            &&& forall|lg: int| 0 <= lg < bhi(x, bw as int, space as int) - x * bw ==>
                    #[trigger] bok(gc, iv, x * bw, n as int, outs2@[x].0@, outs2@[x].1@, lg)
        } by {
            assert(ts2[x].post(outs2@[x]));
        }
    }
    Some(outs2)
}

/// Both passes: per group of the whole digit space its distinct count and (when counted) a member tuple
/// (`None`: a task failed, or a size does not fit).
#[verifier::spinoff_prover]
pub fn run_cd(cp: &Arc<CPlan>, ids: &Arc<Vec<Vec<u32>>>, n: usize, workers: usize, dispatch: &mut Dispatch)
    -> (r: Option<(Vec<i64>, Vec<u32>)>)
    requires
        cplan_wf(**cp),
        ids_len_ok((**ids)@, n as int),
        n < 0x1_0000_0000,
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some((dcs, reps)) ==> dcs@.len() == cp.p.space && reps@.len() == cp.p.space
            && (forall|g: int| 0 <= g < cp.p.space ==> #[trigger] bok(**cp, (**ids)@, 0, n as int, dcs@, reps@, g))
            && forall|q: int| 0 <= q < n ==> #[trigger] cgood(**cp, ids_tuple((**ids)@, q)),
{
    let c: &CPlan = &**cp;
    let ghost gc = *c;
    let ghost iv = (**ids)@;
    let space = c.p.space;
    // buckets of groups: at most one per worker, at most 32, the stamps of all within 2^26 entries
    let mut nb0: usize = if workers < 64 { workers } else { 64 };
    while nb0 > 1 && c.xr > 0x400_0000 / nb0
        invariant 1 <= nb0 <= 64,
        decreases nb0,
    {
        nb0 = nb0 - 1;
    }
    let bw = (space + nb0 - 1) / nb0;
    proof {
        assert(1 <= bw <= space) by (nonlinear_arith)
            requires bw as int == (space as int + nb0 as int - 1) / (nb0 as int), space >= 1, nb0 >= 1;
    }
    let nb = (space + bw - 1) / bw;
    proof {
        assert(1 <= nb <= nb0) by (nonlinear_arith)
            requires nb as int == (space as int + bw as int - 1) / (bw as int), bw as int == (space as int + nb0 as int - 1) / (nb0 as int),
                space >= 1, nb0 >= 1, bw >= 1;
    }
    let (outs, starts, sizes) = run_pass1(cp, ids, n, workers, nb, bw, dispatch)?;
    let oa = Arc::new(outs);
    let sa = Arc::new(starts);
    let outs2 = run_pass2(cp, &oa, &sa, &sizes, n, nb, bw, dispatch, Ghost(iv))?;
    let mut dcs: Vec<i64> = Vec::with_capacity(space);
    let mut reps: Vec<u32> = Vec::with_capacity(space);
    let mut b2: usize = 0;
    while b2 < nb
        invariant
            **cp == gc,
            cplan_wf(gc),
            (**ids)@ == iv,
            1 <= bw <= space,
            space == gc.p.space,
            nb as int == (space as int + bw as int - 1) / (bw as int),
            outs2@.len() == nb,
            forall|x: int| 0 <= x < nb ==> {
                &&& (#[trigger] outs2@[x]).2
                &&& outs2@[x].0@.len() == bhi(x, bw as int, space as int) - x * bw
                &&& outs2@[x].1@.len() == bhi(x, bw as int, space as int) - x * bw
                &&& forall|lg: int| 0 <= lg < bhi(x, bw as int, space as int) - x * bw ==>
                        #[trigger] bok(gc, iv, x * bw, n as int, outs2@[x].0@, outs2@[x].1@, lg)
            },
            b2 <= nb,
            dcs@.len() == reps@.len(),
            b2 == nb ==> dcs@.len() == space,
            forall|q: int| 0 <= q < n ==> #[trigger] cgood(gc, ids_tuple(iv, q)),
            b2 < nb ==> dcs@.len() == b2 * bw,
            dcs@.len() <= space,
            forall|g: int| 0 <= g < dcs@.len() ==> #[trigger] bok(gc, iv, 0, n as int, dcs@, reps@, g),
        decreases nb - b2,
    {
        proof {
            assert(b2 * bw < space) by (nonlinear_arith) requires b2 < (space as int + bw as int - 1) / (bw as int), bw >= 1;
            assert((b2 + 1) * bw == b2 * bw + bw) by (nonlinear_arith);
            assert(space <= DMAX_SPACE);
        }
        let glo = b2 * bw;
        let ghi = if glo + bw < space { glo + bw } else { space };
        let nr = ghi - glo;
        let d = &outs2[b2].0;
        let rr = &outs2[b2].1;
        proof {
            assert(bhi(b2 as int, bw as int, space as int) == ghi);
        }
        let mut lg: usize = 0;
        while lg < nr
            invariant
                glo + nr <= space,
                d@.len() == nr,
                rr@.len() == nr,
                forall|l: int| 0 <= l < nr ==> #[trigger] bok(gc, iv, glo as int, n as int, d@, rr@, l),
                lg <= nr,
                dcs@.len() == reps@.len(),
                dcs@.len() == glo + lg,
                forall|g: int| 0 <= g < dcs@.len() ==> #[trigger] bok(gc, iv, 0, n as int, dcs@, reps@, g),
            decreases nr - lg,
        {
            let ghost d0 = dcs@;
            let ghost r0 = reps@;
            dcs.push(d[lg]);
            reps.push(rr[lg]);
            proof {
                assert(bok(gc, iv, glo as int, n as int, d@, rr@, lg as int));
                assert forall|g: int| 0 <= g < dcs@.len() implies #[trigger] bok(gc, iv, 0, n as int, dcs@, reps@, g) by {
                    if g < glo + lg {
                        assert(bok(gc, iv, 0, n as int, d0, r0, g));
                        assert(dcs@[g] == d0[g] && reps@[g] == r0[g]);
                    } else {
                        assert(dcs@[g] == d@[lg as int] && reps@[g] == rr@[lg as int]);
                    }
                }
            }
            lg = lg + 1;
        }
        proof {
            if b2 + 1 < nb {
                assert((b2 + 1) * bw < space) by (nonlinear_arith)
                    requires b2 + 1 < (space as int + bw as int - 1) / (bw as int), bw >= 1;
                assert(dcs@.len() == (b2 + 1) * bw);
            } else {
                assert(nb * bw >= space) by (nonlinear_arith)
                    requires nb as int == (space as int + bw as int - 1) / (bw as int), bw >= 1, space >= 1;
                assert(dcs@.len() == space);
            }
        }
        b2 = b2 + 1;
    }
    Some((dcs, reps))
}

// =========================================================================================== semantics

proof fn lemma_outs_good(c: CPlan, iv: Seq<Vec<u32>>, outs: Seq<PChunk>, starts: Seq<usize>, n: int, nb: int, bw: int, t: int)
    requires outs_ok(c, iv, outs, starts, n, nb, bw), 0 <= t <= outs.len(),
    ensures forall|q: int| 0 <= q < starts[t] ==> #[trigger] cgood(c, ids_tuple(iv, q)),
    decreases t,
{
    if t > 0 {
        lemma_outs_good(c, iv, outs, starts, n, nb, bw, t - 1);
        let o = outs[t - 1];
        assert(pchunk_ok(c, iv, starts[t - 1] as int, starts[t] as int, nb, bw, o.pg@, o.px@, o.pp@, o.off@, o.fill@));
        assert(starts[t - 1] <= starts[t]);
    }
}

pub fn kx_nn_exec(kx: &KFn, xlo: i128, xr: usize) -> (r: bool)
    ensures r ==> kx_nn(*kx, xlo as int, xr as int),
{
    match kx {
        KFn::Dk { offs, .. } => {
            if offs.len() == 0 {
                return false;
            }
            let ne = offs.len() - 1;
            xlo >= -0x1_0000_0000_0000_0000i128 && xlo <= 0x1_0000_0000_0000_0000i128 && (xr as i128) <= 0x1_0000_0000_0000_0000i128
                && xlo + xr as i128 <= ne as i128
        },
        _ => true,
    }
}

pub proof fn lemma_kf_dec_nonnull(kf: KFn, x: int)
    requires kf_wf(kf), kf_rng(kf, x), kf_nnx(kf, x),
    ensures !(kf_dec(kf, x) is Null),
{
    match kf {
        KFn::Num { ne, ty } => {},
        KFn::Rid { k, col, len } => { lemma_text_rows_d(col, len as int, x); },
        _ => {},
    }
}

pub open spec fn vals_set(vs: Seq<Val>) -> Set<Val>
    decreases vs.len(),
{
    if vs.len() == 0 { Set::empty() } else { vals_set(vs.drop_last()).insert(vs.last()) }
}

pub proof fn lemma_vals_set(vs: Seq<Val>)
    ensures vals_set(vs).finite(), forall|v: Val| #[trigger] vals_set(vs).contains(v) == vs.contains(v),
    decreases vs.len(),
{
    if vs.len() > 0 {
        let d = vs.drop_last();
        lemma_vals_set(d);
        assert(d.push(vs.last()) =~= vs);
        assert forall|v: Val| #[trigger] vals_set(vs).contains(v) == vs.contains(v) by {
            lemma_contains_push(d, v, vs.last());
        }
    } else {
        assert forall|v: Val| #[trigger] vals_set(vs).contains(v) == vs.contains(v) by {}
    }
}

pub proof fn lemma_dvals_len(vs: Seq<Val>, t: (u8, u32))
    requires vals_tagged(vs, t), forall|i: int| 0 <= i < vs.len() ==> !(#[trigger] vs[i] is Null),
    ensures distinct_vals(vs).len() == vals_set(vs).len(),
    decreases vs.len(),
{
    if vs.len() > 0 {
        let d = vs.drop_last();
        let v = vs.last();
        assert forall|i: int| 0 <= i < d.len() implies has_tag(#[trigger] d[i], t) && !(d[i] is Null) by {
            assert(d[i] == vs[i]);
        }
        lemma_dvals_len(d, t);
        assert(d.push(v) =~= vs);
        lemma_dvals_step(d, v, t);
        lemma_vals_set(d);
        assert(!(vs[vs.len() - 1] is Null));
        if d.contains(v) {
            assert(vals_set(d).contains(v));
            assert(vals_set(vs) =~= vals_set(d));
        } else {
            assert(!vals_set(d).contains(v));
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_members_vset(c: CPlan, iv: Seq<Vec<u32>>, ks: Seq<Row>, gargs: Seq<Row>, kr: Row, g: int, q: int)
    requires
        cplan_wf(c),
        0 <= q <= ks.len(),
        ks.len() == gargs.len(),
        forall|r: int| 0 <= r < ks.len() ==> #[trigger] row_not_distinct(ks[r], kr) == (gidx(c.p, ids_tuple(iv, r)) == g),
        forall|r: int| 0 <= r < ks.len() ==> #[trigger] gargs[r] == seq![dval(c, ids_tuple(iv, r))],
        forall|r: int| 0 <= r < ks.len() ==> #[trigger] cgood(c, ids_tuple(iv, r)),
    ensures
        vals_set(column(group_members(ks.take(q), gargs.take(q), kr), 0)) == vset(c, iv, g, q),
        vals_tagged(column(group_members(ks.take(q), gargs.take(q), kr), 0), kf_tag(c.kx)),
        forall|i: int| 0 <= i < column(group_members(ks.take(q), gargs.take(q), kr), 0).len() ==>
            !(#[trigger] column(group_members(ks.take(q), gargs.take(q), kr), 0)[i] is Null),
    decreases q,
{
    let col = column(group_members(ks.take(q), gargs.take(q), kr), 0);
    if q == 0 {
        assert(ks.take(0) =~= Seq::<Row>::empty());
        assert(col =~= Seq::<Val>::empty());
    } else {
        lemma_members_vset(c, iv, ks, gargs, kr, g, q - 1);
        lemma_members_step(ks, gargs, q - 1, kr);
        let m0 = group_members(ks.take(q - 1), gargs.take(q - 1), kr);
        let c0 = column(m0, 0);
        let t = ids_tuple(iv, q - 1);
        let v = dval(c, t);
        assert(cgood(c, t));
        lemma_kf_rng(c.kx, t);
        lemma_kf_tag(c.kx, kf_int(c.kx, t)->Some_0);
        assert(kf_nnx(c.kx, kf_int(c.kx, t)->Some_0));
        lemma_kf_dec_nonnull(c.kx, kf_int(c.kx, t)->Some_0);
        if row_not_distinct(ks[q - 1], kr) {
            assert(col =~= c0.push(v)) by {
                assert(gargs[q - 1] == seq![v]);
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
pub proof fn lemma_crow<'a>(db: Database, inputs: Seq<Input<'a>>, c: Row, rows: Seq<Row>, kv: Seq<Expr>, av: Seq<Agg>, ex: Expr,
    dom: spec_fn(Seq<u32>) -> bool, rowf: spec_fn(Seq<u32>) -> Row, cp: CPlan, iv: Seq<Vec<u32>>, checks: Seq<NExpr>, q: int)
    requires
        cplan_wf(cp),
        cp.p.checks@ == checks,
        kv.len() == cp.p.nk,
        forall|i: int| 0 <= i < cp.p.nk ==> #[trigger] kcompiled(db, dom, rowf, kv[i], cp.p.keys@[i]),
        kcompiled(db, dom, rowf, ex, cp.kx),
        av == seq![Agg::DistinctAgg(Box::new(Agg::Count(ex)))],
        0 <= q < rows.len(),
        cgood(cp, ids_tuple(iv, q)),
        tuple_ok(db, inputs, ids_tuple(iv, q)),
        forall|t: Seq<u32>| #![trigger dom(t)] full_tuple(db, inputs, t)
            && (forall|x: int| 0 <= x < checks.len() ==> #[trigger] nx_spec(checks[x], t) is Some) ==> dom(t),
        c + rows[q] == rowf(ids_tuple(iv, q)),
    ensures
        full_tuple(db, inputs, ids_tuple(iv, q)),
        dom(ids_tuple(iv, q)),
        group_input(db, c + rows[q], kv, av) == Ok::<(Row, Row), SqlError>((krow(cp.p, ids_tuple(iv, q)),
            seq![dval(cp, ids_tuple(iv, q))])),
        keys_of(db, c, rows, kv, av)[q] == krow(cp.p, ids_tuple(iv, q)),
        gargs_of(db, c, rows, kv, av)[q] == seq![dval(cp, ids_tuple(iv, q))],
{
    let t = ids_tuple(iv, q);
    let p = cp.p;
    lemma_full(db, inputs, t);
    assert(checks_good(p, t));
    assert(forall|x: int| 0 <= x < checks.len() ==> #[trigger] nx_spec(checks[x], t) is Some);
    assert(dom(t));
    let row = rowf(t);
    let kr = krow(p, t);
    assert forall|i: int| 0 <= i < kv.len() implies #[trigger] eval_expr(db, row, kv[i]) == Ok::<Val, SqlError>(kr[i]) by {
        assert(kf_int(p.keys@[i], t) is Some);
        assert(kcompiled(db, dom, rowf, kv[i], p.keys@[i]));
    }
    crate::agent::relations::sources::lemma_exprs_each(db, row, kv, kr);
    let ar = seq![dval(cp, t)];
    let rs = agg_arg_results(db, row, av);
    lemma_agg_arg_results_index(db, row, av);
    assert(eval_expr(db, row, ex) == Ok::<Val, SqlError>(dval(cp, t)));
    assert(agg_arg(db, row, av[0]) == Ok::<Val, SqlError>(dval(cp, t)));
    assert forall|j: int| 0 <= j < rs.len() implies #[trigger] rs[j] == Ok::<Val, SqlError>(ar[j]) by {}
    lemma_collect_all(rs, ar);
    assert(keys_of(db, c, rows, kv, av)[q] == group_key(db, c, kv, av)(rows[q]));
    assert(gargs_of(db, c, rows, kv, av)[q] == group_args(db, c, kv, av)(rows[q]));
}

#[verifier::spinoff_prover]
pub proof fn lemma_clist<'a>(db: Database, inputs: Seq<Input<'a>>, c: Row, rows: Seq<Row>, kv: Seq<Expr>, av: Seq<Agg>, ex: Expr,
    dom: spec_fn(Seq<u32>) -> bool, rowf: spec_fn(Seq<u32>) -> Row, cp: CPlan, iv: Seq<Vec<u32>>, checks: Seq<NExpr>, n: int)
    requires
        cplan_wf(cp),
        cp.p.checks@ == checks,
        kv.len() == cp.p.nk,
        forall|i: int| 0 <= i < cp.p.nk ==> #[trigger] kcompiled(db, dom, rowf, kv[i], cp.p.keys@[i]),
        kcompiled(db, dom, rowf, ex, cp.kx),
        av == seq![Agg::DistinctAgg(Box::new(Agg::Count(ex)))],
        rows.len() == n,
        forall|q: int| 0 <= q < n ==> #[trigger] cgood(cp, ids_tuple(iv, q)),
        forall|q: int| 0 <= q < n ==> tuple_ok(db, inputs, #[trigger] ids_tuple(iv, q)),
        forall|t: Seq<u32>| #![trigger dom(t)] full_tuple(db, inputs, t)
            && (forall|x: int| 0 <= x < checks.len() ==> #[trigger] nx_spec(checks[x], t) is Some) ==> dom(t),
        forall|q: int| 0 <= q < n ==> c + rows[q] == rowf(#[trigger] ids_tuple(iv, q)),
    ensures
        forall|q: int| 0 <= q < n ==> full_tuple(db, inputs, #[trigger] ids_tuple(iv, q)) && dom(ids_tuple(iv, q)),
        forall|q: int| 0 <= q < n ==> #[trigger] group_input(db, c + rows[q], kv, av) is Ok,
        keys_of(db, c, rows, kv, av).len() == n,
        gargs_of(db, c, rows, kv, av).len() == n,
        forall|q: int| 0 <= q < n ==> #[trigger] keys_of(db, c, rows, kv, av)[q] == krow(cp.p, ids_tuple(iv, q)),
        forall|q: int| 0 <= q < n ==> #[trigger] gargs_of(db, c, rows, kv, av)[q] == seq![dval(cp, ids_tuple(iv, q))],
{
    hide(group_input);
    hide(keys_of);
    hide(gargs_of);
    hide(full_tuple);
    hide(cgood);
    hide(krow);
    hide(dval);
    assert forall|q: int| #![trigger ids_tuple(iv, q)] #![trigger group_input(db, c + rows[q], kv, av)]
        #![trigger keys_of(db, c, rows, kv, av)[q]] #![trigger gargs_of(db, c, rows, kv, av)[q]]
        0 <= q < n implies full_tuple(db, inputs, ids_tuple(iv, q)) && dom(ids_tuple(iv, q))
        && group_input(db, c + rows[q], kv, av) is Ok
        && keys_of(db, c, rows, kv, av)[q] == krow(cp.p, ids_tuple(iv, q))
        && gargs_of(db, c, rows, kv, av)[q] == seq![dval(cp, ids_tuple(iv, q))] by {
        lemma_crow(db, inputs, c, rows, kv, av, ex, dom, rowf, cp, iv, checks, q);
    }
    reveal(keys_of);
    reveal(gargs_of);
}

pub proof fn lemma_vset_has(c: CPlan, iv: Seq<Vec<u32>>, g: int, r: int, q: int)
    requires 0 <= q < r, gidx(c.p, ids_tuple(iv, q)) == g,
    ensures vset(c, iv, g, r).contains(dval(c, ids_tuple(iv, q))),
    decreases r,
{
    if q < r - 1 {
        lemma_vset_has(c, iv, g, r - 1, q);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_group_value(cp: CPlan, iv: Seq<Vec<u32>>, ks: Seq<Row>, gargs: Seq<Row>, kr: Row, g: int, n: int, ex: Expr,
    av: Seq<Agg>, d: i64)
    requires
        cplan_wf(cp),
        ks.len() == n,
        gargs.len() == n,
        av == seq![Agg::DistinctAgg(Box::new(Agg::Count(ex)))],
        forall|r: int| 0 <= r < n ==> #[trigger] row_not_distinct(ks[r], kr) == (gidx(cp.p, ids_tuple(iv, r)) == g),
        forall|r: int| 0 <= r < n ==> #[trigger] gargs[r] == seq![dval(cp, ids_tuple(iv, r))],
        forall|r: int| 0 <= r < n ==> #[trigger] cgood(cp, ids_tuple(iv, r)),
        d as int == vset(cp, iv, g, n).len(),
        d >= 0,
    ensures
        agg_row(av, group_members(ks, gargs, kr)) == Ok::<Row, SqlError>(seq![Val::Int(d as int)]),
        aggs_order_free(av, group_members(ks, gargs, kr)),
{
    let m = group_members(ks, gargs, kr);
    assert(ks.take(n) =~= ks);
    assert(gargs.take(n) =~= gargs);
    lemma_members_vset(cp, iv, ks, gargs, kr, g, n);
    let col = column(m, 0);
    lemma_dvals_len(col, kf_tag(cp.kx));
    lemma_dvals_count(col);
    assert(av[0] == Agg::DistinctAgg(Box::new(Agg::Count(ex))));
    assert(agg_value(av[0], col) == agg_value(Agg::Count(ex), distinct_vals(col)));
    assert(int_in_range(IntKind::Int8, d as int));
    assert(agg_value(av[0], col) == Ok::<Val, SqlError>(Val::Int(d as int)));
    let vr = agg_value_results(av, m);
    let ar = seq![Val::Int(d as int)];
    assert forall|j: int| 0 <= j < vr.len() implies #[trigger] vr[j] == Ok::<Val, SqlError>(ar[j]) by {
        assert(j == 0);
    }
    lemma_collect_all(vr, ar);
    crate::bridge::collect::lemma_collect_pointwise::<Val>();
    assert(agg_row(av, m) == collect(vr));
    lemma_tagged_exact(col, kf_tag(cp.kx));
    reveal_with_fuel(agg_order_free, 2);
    assert(agg_order_free(Agg::Count(ex), col));
    assert(agg_order_free(av[0], col));
    assert forall|j: int| 0 <= j < av.len() implies #[trigger] agg_order_free(av[j], column(m, j)) by {
        assert(j == 0);
    }
}

/// Parallel `GROUP BY keys` with one `COUNT(DISTINCT e)` over the rows `rows` of a tuple list, as `computed_key_group_by::dgroup`
/// (`None`: another shape, or not this path).
#[verifier::spinoff_prover]
pub fn cdgroup<'a, 'b>(env: &Env<'a, 'b>, n: usize, ids: &Arc<Vec<Vec<u32>>>, keys: &Vec<EExpr>, aggs: &Vec<EAgg>,
    lv: &Vec<VLeaf<'a>>, checks: Vec<NExpr>, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>,
    Ghost(dom): Ghost<spec_fn(Seq<u32>) -> bool>, Ghost(rowf): Ghost<spec_fn(Seq<u32>) -> Row>, Ghost(rows): Ghost<Seq<Row>>,
    Ghost(input): Ghost<Query>) -> (r: Option<MRel<'a>>)
    requires
        env_ok(env, db),
        ids_len_ok((**ids)@, n as int),
        (**ids)@.len() == env.inputs@.len(),
        forall|q: int| 0 <= q < n ==> tuple_ok(db, env.inputs@, #[trigger] ids_tuple((**ids)@, q)),
        n < NULL_ID,
        leaves_ok(dom, rowf, lv@),
        forall|c: int| 0 <= c < checks@.len() ==> nx_wf(#[trigger] checks@[c]),
        forall|t: Seq<u32>| #![trigger dom(t)] full_tuple(db, env.inputs@, t)
            && (forall|x: int| 0 <= x < checks@.len() ==> #[trigger] nx_spec(checks@[x], t) is Some) ==> dom(t),
        rows.len() == n,
        forall|q: int| 0 <= q < n ==> svals_view(env.ctx@) + rows[q] == rowf(#[trigger] ids_tuple((**ids)@, q)),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(m) ==> {
            &&& mrel_wf(&m)
            &&& m.width == keys@.len() + aggs@.len()
            &&& forall|q: int| 0 <= q < n ==> full_tuple(db, env.inputs@, #[trigger] ids_tuple((**ids)@, q))
                    && dom(ids_tuple((**ids)@, q))
            &&& bag_ok(db, svals_view(env.ctx@), input, rows) ==>
                    bag_ok(db, svals_view(env.ctx@), Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@),
                        input: Box::new(input) }, mrel_rows(&m))
        },
{
    let ghost c = svals_view(env.ctx@);
    let ghost kv = view_exprs(keys@);
    let ghost av = view_aggs(aggs@);
    let ghost iv = (**ids)@;
    proof {
        lemma_view_exprs_index(keys@);
        lemma_view_aggs_index(aggs@);
    }
    let nk = keys.len();
    if n == 0 || nk == 0 || nk >= 0x1000 || aggs.len() != 1 || n as u64 >= 0x1_0000_0000u64 {
        return None;
    }
    let e: &EExpr = match &aggs[0] {
        EAgg::DistinctAgg(inner) => match &**inner {
            EAgg::Count(e) => e,
            _ => { return None; },
        },
        _ => { return None; },
    };
    let ghost ex = view_expr(*e);
    proof {
        reveal_with_fuel(view_agg, 2);
        assert(av =~= seq![Agg::DistinctAgg(Box::new(Agg::Count(ex)))]);
    }
    let kfs = compile_keys(keys, lv, Ghost(db), Ghost(dom), Ghost(rowf))?;
    let kx = compile_key(e, lv, Ghost(db), Ghost(dom), Ghost(rowf))?;
    // the ranges of the key integers and of the distinct argument's integers
    let mut all = kfs_clone(&kfs);
    let ghost a0 = all@;
    all.push(kf_clone(&kx));
    proof {
        assert forall|i: int| 0 <= i < all@.len() implies kf_wf(#[trigger] all@[i]) by {
            if i < nk { assert(all@[i] == a0[i]); }
        }
    }
    let (mn, mx) = key_ranges(&all, ids, n, workers, dispatch)?;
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
    if space > 0x1000_0000 {
        return None;
    }
    let ghost gchecks = checks@;
    let plan = build_plan(nk, kfs, lo, rad, space, 0, Vec::new(), Vec::new(), Vec::new(), checks)?;
    let kspn = kf_span(&kx)?;
    if kspn > plan.span {
        return None;
    }
    let cp = CPlan { p: plan, kx, xlo, xr };
    let ghost gc = cp;
    let ca = Arc::new(cp);
    let (dcs, reps) = match crate::agent::aggregation::count_distinct::count_distinct_bitmaps::run_bits(&ca, ids, n, workers, dispatch) {
        Some(x) => x,
        None => run_cd(&ca, ids, n, workers, dispatch)?,
    };
    let cr: &CPlan = &*ca;
    let ghost p = gc.p;
    proof {
        assert(forall|i: int| 0 <= i < p.nk ==> #[trigger] kcompiled(db, dom, rowf, kv[i], p.keys@[i]));
        lemma_clist(db, env.inputs@, c, rows, kv, av, ex, dom, rowf, gc, iv, gchecks, n as int);
    }
    let ghost ks = keys_of(db, c, rows, kv, av);
    let ghost gargs = gargs_of(db, c, rows, kv, av);
    let m_in = ids.len();
    let ir: &Vec<Vec<u32>> = &**ids;
    let mut tup: Vec<u32> = filled(m_in, 0u32);
    let w = nk + 1;
    let mut out: Vec<Vec<SVal<'a>>> = Vec::new();
    let ghost mut pos: Seq<int> = Seq::empty();
    let ghost mut outkeys: Seq<Row> = Seq::empty();
    let ghost mut aggrows: Seq<Row> = Seq::empty();
    let ghost mut outs: Seq<Row> = Seq::empty();
    let mut g: usize = 0;
    while g < space
        invariant
            cplan_wf(gc),
            *cr == gc,
            p == gc.p,
            space == p.space,
            nk == p.nk,
            w == nk + 1,
            nk == keys@.len(),
            aggs@.len() == 1,
            av == seq![Agg::DistinctAgg(Box::new(Agg::Count(ex)))],
            n < 0x1_0000_0000,
            ids_len_ok(iv, n as int),
            iv == (**ids)@,
            ir@ == iv,
            m_in == iv.len(),
            tup@.len() == m_in,
            g <= space,
            dcs@.len() == space,
            reps@.len() == space,
            forall|g2: int| 0 <= g2 < space ==> #[trigger] bok(gc, iv, 0, n as int, dcs@, reps@, g2),
            forall|q: int| 0 <= q < n ==> #[trigger] cgood(gc, ids_tuple(iv, q)),
            ks.len() == n,
            gargs.len() == n,
            forall|q: int| 0 <= q < n ==> #[trigger] ks[q] == krow(p, ids_tuple(iv, q)),
            forall|q: int| 0 <= q < n ==> #[trigger] gargs[q] == seq![dval(gc, ids_tuple(iv, q))],
            out@.len() == pos.len(),
            outkeys.len() == pos.len(),
            aggrows.len() == pos.len(),
            outs.len() == pos.len(),
            pos.len() < NULL_ID,
            pos.len() <= g,
            forall|o: int| 0 <= o < pos.len() ==> 0 <= #[trigger] pos[o] < g && dcs@[pos[o]] > 0,
            forall|o1: int, o2: int| 0 <= o1 < o2 < pos.len() ==> #[trigger] pos[o1] < #[trigger] pos[o2],
            forall|g2: int| 0 <= g2 < g && dcs@[g2] > 0 ==> exists|o: int| 0 <= o < pos.len() && #[trigger] pos[o] == g2,
            forall|o: int| 0 <= o < pos.len() ==> #[trigger] outkeys[o] == krow(p, ids_tuple(iv, reps@[pos[o]] as int)),
            forall|o: int| 0 <= o < pos.len() ==> (#[trigger] out@[o])@.len() == w && svals_ok(out@[o]@)
                && svals_view(out@[o]@) == outs[o],
            forall|o: int| 0 <= o < pos.len() ==> #[trigger] outs[o] == outkeys[o] + aggrows[o],
            forall|o: int| 0 <= o < pos.len() ==> #[trigger] agg_row(av, group_members(ks, gargs, outkeys[o]))
                == Ok::<Row, SqlError>(aggrows[o]),
            forall|o: int| 0 <= o < pos.len() ==> #[trigger] aggs_order_free(av, group_members(ks, gargs, outkeys[o])),
        decreases space - g,
    {
        let d = dcs[g];
        if d > 0 {
            proof {
                assert(bok(gc, iv, 0, n as int, dcs@, reps@, g as int));
            }
            let r = reps[g] as usize;
            load_tuple(ir, r, &mut tup, Ghost(n as int));
            let ghost rt = tup@;
            proof {
                assert(rt == ids_tuple(iv, r as int));
                assert(cgood(gc, rt));
            }
            let ghost kr = krow(p, rt);
            let mut row: Vec<SVal<'a>> = Vec::with_capacity(w);
            let mut i: usize = 0;
            while i < nk
                invariant
                    cplan_wf(gc),
                    *cr == gc,
                    p == gc.p,
                    nk == p.nk,
                    tup@ == rt,
                    good(p, rt),
                    kr == krow(p, rt),
                    i <= nk,
                    row@.len() == i,
                    svals_ok(row@),
                    forall|x: int| 0 <= x < i ==> (#[trigger] row@[x])@ == kr[x],
                decreases nk - i,
            {
                let x = match kf_eval(&cr.p.keys[i], &tup) {
                    Some(x) => x,
                    None => { return None; },
                };
                proof {
                    lemma_kf_rng(p.keys@[i as int], rt);
                }
                let v = match kf_value(&cr.p.keys[i], x, &tup) {
                    Some(v) => v,
                    None => { return None; },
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
            let ghost before = row@;
            row.push(SVal::Int(d));
            let ghost arow_o = seq![Val::Int(d as int)];
            proof {
                assert forall|q: int| 0 <= q < n implies #[trigger] row_not_distinct(ks[q], kr) == (gidx(p, ids_tuple(iv, q)) == g as int) by {
                    let t = ids_tuple(iv, q);
                    assert(cgood(gc, t));
                    lemma_key_match(p, t, rt);
                }
                lemma_group_value(gc, iv, ks, gargs, kr, g as int, n as int, ex, av, d);
                assert forall|y: int| 0 <= y < row@.len() implies sval_ok(#[trigger] row@[y]) by {
                    if y < nk { assert(row@[y] == before[y]); }
                }
                assert(svals_view(row@) =~= kr + arow_o) by {
                    assert forall|y: int| 0 <= y < nk implies svals_view(row@)[y] == kr[y] by {
                        assert(row@[y] == before[y]);
                    }
                }
            }
            let ghost op = pos;
            out.push(row);
            proof {
                pos = pos.push(g as int);
                outkeys = outkeys.push(kr);
                aggrows = aggrows.push(arow_o);
                outs = outs.push(kr + arow_o);
                assert forall|g2: int| 0 <= g2 < g + 1 && dcs@[g2] > 0 implies exists|o: int| 0 <= o < pos.len() && #[trigger] pos[o] == g2 by {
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
    let m = crate::agent::relations::sources::rows_to_mrel(out, w, Ghost(outs));
    proof {
        assert forall|o: int| 0 <= o < np implies #[trigger] mrel_rows(&m)[o] == outkeys[o] + aggrows[o] by {}
        assert forall|q: int| 0 <= q < n implies outkeys.contains(#[trigger] ks[q]) by {
            let t = ids_tuple(iv, q);
            assert(cgood(gc, t));
            lemma_digs_ok(p, t);
            let gq = gidx(p, t);
            assert(bok(gc, iv, 0, n as int, dcs@, reps@, gq));
            lemma_vset_has(gc, iv, gq, n as int, q);
            lemma_vset_finite(gc, iv, gq, n as int);
            if vset(gc, iv, gq, n as int).len() == 0 {
                assert(vset(gc, iv, gq, n as int).contains(dval(gc, t)));
            }
            assert(dcs@[gq] > 0);
            let o = choose|o: int| 0 <= o < pos.len() && #[trigger] pos[o] == gq;
            let rt = ids_tuple(iv, reps@[gq] as int);
            lemma_key_match(p, t, rt);
            assert(outkeys[o] == ks[q]);
        }
        assert forall|o: int| 0 <= o < np implies ks.contains(#[trigger] outkeys[o]) by {
            assert(bok(gc, iv, 0, n as int, dcs@, reps@, pos[o]));
            let r = reps@[pos[o]] as int;
            assert(0 <= r < n);
            assert(ks[r] == outkeys[o]);
        }
        assert forall|o1: int, o2: int| 0 <= o1 < np && 0 <= o2 < np && o1 != o2 implies outkeys[o1] != outkeys[o2] by {
            assert(bok(gc, iv, 0, n as int, dcs@, reps@, pos[o1]));
            assert(bok(gc, iv, 0, n as int, dcs@, reps@, pos[o2]));
            let t1 = ids_tuple(iv, reps@[pos[o1]] as int);
            let t2 = ids_tuple(iv, reps@[pos[o2]] as int);
            lemma_key_match(p, t1, t2);
            if o1 < o2 { assert(pos[o1] < pos[o2]); } else { assert(pos[o2] < pos[o1]); }
        }
        let tags = Seq::new(nk as nat, |i: int| kf_tag(p.keys@[i]));
        assert(rows_tagged(ks, n as int, tags)) by {
            assert forall|q: int, i: int| 0 <= q < n && 0 <= i < tags.len() implies has_tag(#[trigger] ks[q][i], tags[i]) by {
                let t = ids_tuple(iv, q);
                assert(cgood(gc, t));
                assert(kf_int(p.keys@[i], t) is Some);
                lemma_kf_rng(p.keys@[i], t);
                lemma_kf_tag(p.keys@[i], kf_int(p.keys@[i], t)->Some_0);
            }
        }
        if bag_ok(db, c, input, rows) {
            assert forall|q: int| 0 <= q < rows.len() implies #[trigger] group_input(db, c + rows[q], kv, av) is Ok by {}
            lemma_group_link(db, c, rows, input, kv, av, tags, outkeys, aggrows, mrel_rows(&m));
        }
    }
    Some(m)
}

} // verus!
