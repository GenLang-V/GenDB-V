//! Pass 2 of `partitioned_hash_group_by`: one worker per partition (in rounds, each worker's buffers reused). The partition's entries of
//! every chunk are gathered in chunk order (tuple indices strictly increase), ordered by (masked hash, distinct
//! offset) through LSD radix passes (`partition_radix_sort`: only the rearrangement is proved, the order reached is checked
//! during the scan), and scanned: a run of equal masked hashes is one group, every member's key row checked equal to
//! the run's first one (a collision fails the partition), its aggregates accumulated along the run (`dense_group_by::cellv`)
//! and its distinct values counted where the distinct offset changes (`vals_set`). The key rows are compared through
//! words gathered with the entries (`ew_ok`: per key the row, and the value's words when that key's rows rise along
//! the entries), so a member costs no id-list read and at most one read of the column.
//!
//! Meaning (`part_ok`): in the scan order `src` (tuple indices, distinct, of this partition) the groups are the
//! runs `gst[g] .. gst[g + 1]`; every member has the key row of the group's representative `rq[g]`, two groups'
//! representatives have different key rows, and the cells hold the aggregates of the run's values.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::gendb_entry::parallel::WorkerTask;
use crate::agent::aggregation::dense::dense_group_by::{
    astep_exec, argval, cellv, agg_shape, lemma_cellv_step, lemma_cellv_empty
};
use crate::agent::aggregation::dense::radix_sort_pass::{inj_below};
use crate::agent::aggregation::hash::stored_key_hashing::{
    hkeys_wf, hkey_wf, hkeys_in, hhash, hkrow, xval, lemma_xval, kenc, kenc_exec, tcol_text, tbytes, bytes_eq, hval
};
use crate::agent::storage_access::base_tables::{TCol, tcol_wf, tcol_value};
use crate::agent::aggregation::hash::partitioned_hash_group_by::{
    HPlan, HChunk, chunk_ok, tgood, hpart, txi, targ, lemma_off_le, hplan_wf, pent
};
use crate::agent::aggregation::hash::partition_radix_sort::sort_by;
use crate::agent::aggregation::count_distinct::count_distinct_by_sorting::{vals_set, lemma_vals_set};
use crate::agent::support::radix_digits::RADIX;
use crate::agent::support::zeroed_buffers::{zv_i128, zv_i64, zv_u32, zv_u64};
use crate::agent::relations::tuple_lists::{ids_tuple, ids_len_ok};

verus! {

/// The hash bits ordered and compared (the others only pick the partition).
pub open spec fn hmask() -> u64 {
    0x7f_ffff_ffff_ffffu64
}

pub open spec fn outs_ok(pl: HPlan, iv: Seq<Vec<u32>>, n: int, np: int, sh: u32, outs: Seq<HChunk>) -> bool {
    &&& forall|t: int| 0 <= t < outs.len() ==> (#[trigger] outs[t]).ok && chunk_ok(pl, iv, np, sh, outs[t])
            && outs[t].hi <= n
    &&& forall|t1: int, t2: int| 0 <= t1 < t2 < outs.len() ==> (#[trigger] outs[t1]).hi <= (#[trigger] outs[t2]).lo
}

/// Gathered entry `i`: a good tuple of the partition with its masked hash, distinct offset and evaluated arguments
/// (argument `a` at `a * m + i`).
#[verifier::opaque]
pub open spec fn gent(pl: HPlan, iv: Seq<Vec<u32>>, n: int, p: int, sh: u32, xlo: int, m: int, eq: Seq<u32>, eh: Seq<u64>,
    ex: Seq<u64>, ea: Seq<i64>, i: int) -> bool {
    let t = ids_tuple(iv, eq[i] as int);
    &&& (eq[i] as int) < n
    &&& tgood(pl, t)
    &&& eh[i] == hhash(pl.keys@, t) & hmask()
    &&& hpart(hhash(pl.keys@, t), sh) == p
    &&& ex[i] as int == txi(pl, t) - xlo
    &&& forall|a: int| 0 <= a < pl.ev@.len() ==> #[trigger] ea[a * m + i] as int == targ(pl, a, t)
}

/// The argument of aggregate `j` on a tuple, as an integer (0 for COUNT(*)).
pub open spec fn ax(pl: HPlan, j: int, t: Seq<u32>) -> int {
    if pl.ops@[j] == 0 { 0 } else { targ(pl, pl.eix@[j] as int, t) }
}

pub open spec fn aval(pl: HPlan, j: int, t: Seq<u32>) -> Val {
    if pl.ops@[j] == 5 { xval(pl.xcol, txi(pl, t)) } else { argval(pl.ops@[j], pl.tys@[j], ax(pl, j, t)) }
}

pub open spec fn gvals(pl: HPlan, iv: Seq<Vec<u32>>, src: Seq<int>, j: int, a: int, b: int) -> Seq<Val> {
    Seq::new((b - a) as nat, |r: int| aval(pl, j, ids_tuple(iv, src[a + r])))
}

/// Group `g`'s cells over the run `a .. b`: its row count, every aggregate's accumulator (`ga[g * na + j]`), its
/// distinct count, and the key row of every member equal to the representative's.
#[verifier::opaque]
pub open spec fn grp_ok(pl: HPlan, iv: Seq<Vec<u32>>, src: Seq<int>, a: int, b: int, rq: int, gc: int, ga: Seq<i128>,
    gbase: int, gd: int) -> bool {
    &&& 0 <= a < b <= src.len()
    &&& rq == src[a]
    &&& gc == b - a
    &&& forall|y: int| a <= y < b ==> #[trigger] hkrow(pl.keys@, ids_tuple(iv, src[y])) == hkrow(pl.keys@, ids_tuple(iv, rq))
    &&& forall|j: int| 0 <= j < pl.na && #[trigger] pl.ops@[j] != 5 ==>
            cellv(pl.av@[j], pl.tys@[j], gc, gc, ga[gbase + j] as int, gvals(pl, iv, src, j, a, b))
    &&& gd == vals_set(dvals(pl, iv, src, a, b)).len()
}

pub open spec fn dvals(pl: HPlan, iv: Seq<Vec<u32>>, src: Seq<int>, a: int, b: int) -> Seq<Val> {
    Seq::new((b - a) as nat, |r: int| xval(pl.xcol, txi(pl, ids_tuple(iv, src[a + r]))))
}

pub proof fn lemma_gvals_dis(pl: HPlan, iv: Seq<Vec<u32>>, src: Seq<int>, j: int, a: int, b: int)
    requires 0 <= j < pl.ops@.len(), pl.ops@[j] == 5, a <= b,
    ensures gvals(pl, iv, src, j, a, b) == dvals(pl, iv, src, a, b),
{
    assert(gvals(pl, iv, src, j, a, b) =~= dvals(pl, iv, src, a, b));
}

pub open spec fn part_ok(pl: HPlan, iv: Seq<Vec<u32>>, n: int, p: int, sh: u32, m: int, ng: int, src: Seq<int>,
    gst: Seq<int>, rq: Seq<u32>, gc: Seq<i64>, ga: Seq<i128>, gd: Seq<i64>) -> bool {
    &&& src.len() == m
    &&& 0 <= ng <= m
    &&& rq.len() >= ng && gc.len() >= ng && gd.len() >= ng && ga.len() >= ng * pl.na
    &&& forall|y: int| 0 <= y < m ==> 0 <= #[trigger] src[y] < n && tgood(pl, ids_tuple(iv, src[y]))
            && hpart(hhash(pl.keys@, ids_tuple(iv, src[y])), sh) == p
    &&& forall|y1: int, y2: int| 0 <= y1 < m && 0 <= y2 < m && y1 != y2 ==> #[trigger] src[y1] != #[trigger] src[y2]
    &&& gst.len() == ng + 1
    &&& gst[0] == 0
    &&& gst[ng] == m
    &&& forall|g: int| 0 <= g < ng ==> #[trigger] gst[g] < gst[g + 1]
    &&& forall|g: int| 0 <= g < ng ==> #[trigger] grp_ok(pl, iv, src, gst[g], gst[g + 1], rq[g] as int, gc[g] as int, ga,
            g * pl.na, gd[g] as int)
    &&& forall|g1: int, g2: int| 0 <= g1 < ng && 0 <= g2 < ng && g1 != g2 ==>
            hkrow(pl.keys@, ids_tuple(iv, #[trigger] rq[g1] as int)) != hkrow(pl.keys@, ids_tuple(iv, #[trigger] rq[g2] as int))
}

// =========================================================================================== gathering

/// The smallest and largest distinct integers of partition `p` over the chunks (`(i64::MAX, i64::MIN)` for none).
fn part_range(outs: &Vec<HChunk>, p: usize, Ghost(pl): Ghost<HPlan>, Ghost(iv): Ghost<Seq<Vec<u32>>>, Ghost(n): Ghost<int>,
    np: usize, Ghost(sh): Ghost<u32>) -> (r: (i64, i64))
    requires
        outs_ok(pl, iv, n, np as int, sh, outs@),
        p < np,
    no_unwind
{
    let nt = outs.len();
    let mut xlo: i64 = i64::MAX;
    let mut xhi: i64 = i64::MIN;
    let mut t: usize = 0;
    while t < nt
        invariant
            nt == outs@.len(),
            outs_ok(pl, iv, n, np as int, sh, outs@),
            p < np,
            t <= nt,
        decreases nt - t,
    {
        let c = &outs[t];
        proof {
            assert(chunk_ok(pl, iv, np as int, sh, outs@[t as int]));
            lemma_off_le(c.off@, np as int, p as int, p as int + 1);
            lemma_off_le(c.off@, np as int, p as int + 1, np as int);
        }
        let a = c.off[p];
        let z = c.off[p + 1];
        let mut e = a;
        while e < z
            invariant
                a <= e <= z,
                z <= c.px@.len(),
            decreases z - e,
        {
            let x = c.px[e];
            if x < xlo {
                xlo = x;
            }
            if x > xhi {
                xhi = x;
            }
            e = e + 1;
        }
        t = t + 1;
    }
    (xlo, xhi)
}

pub open spec fn gath_ok(pl: HPlan, iv: Seq<Vec<u32>>, n: int, p: int, sh: u32, xlo: int, m: int, eq: Seq<u32>,
    eh: Seq<u64>, ex: Seq<u64>, ea: Seq<i64>, i: int, bound: int) -> bool {
    &&& forall|i2: int| 0 <= i2 < i ==> #[trigger] gent(pl, iv, n, p, sh, xlo, m, eq, eh, ex, ea, i2)
    &&& forall|i2: int| 0 <= i2 < i ==> (#[trigger] eq[i2] as int) < bound
    &&& forall|i1: int, i2: int| 0 <= i1 < i2 < i ==> #[trigger] eq[i1] < #[trigger] eq[i2]
}

proof fn lemma_gent_new(pl: HPlan, iv: Seq<Vec<u32>>, n: int, p: int, sh: u32, xlo: int, m: int, eq: Seq<u32>, eh: Seq<u64>,
    ex: Seq<u64>, ea: Seq<i64>, i: int, c: HChunk, np: int, e: int)
    requires
        hplan_wf(pl),
        chunk_ok(pl, iv, np, sh, c),
        c.hi <= n,
        0 <= p < np,
        c.off@[p] <= e < c.off@[p + 1],
        0 <= i < m,
        eq[i] == c.pq@[e],
        eh[i] == c.ph@[e] & hmask(),
        ex[i] as int == c.px@[e] as int - xlo,
        forall|a: int| 0 <= a < pl.ev@.len() ==> #[trigger] ea[a * m + i] == c.pa@[a * (c.hi - c.lo) + e],
    ensures
        gent(pl, iv, n, p, sh, xlo, m, eq, eh, ex, ea, i),
        c.lo <= eq[i] < c.hi,
{
    assert(pent(pl, iv, c.lo as int, c.hi as int, sh, p, c.pq@, c.ph@, c.px@, c.pa@, e));
    reveal(pent);
    reveal(gent);
}

proof fn lemma_gath_bound(pl: HPlan, iv: Seq<Vec<u32>>, n: int, p: int, sh: u32, xlo: int, m: int, eq: Seq<u32>,
    eh: Seq<u64>, ex: Seq<u64>, ea: Seq<i64>, i: int, b0: int, b1: int)
    requires gath_ok(pl, iv, n, p, sh, xlo, m, eq, eh, ex, ea, i, b0), b0 <= b1,
    ensures gath_ok(pl, iv, n, p, sh, xlo, m, eq, eh, ex, ea, i, b1),
{
}

proof fn lemma_pent_in(pl: HPlan, iv: Seq<Vec<u32>>, c: HChunk, np: int, sh: u32, p: int, e: int)
    requires chunk_ok(pl, iv, np, sh, c), 0 <= p < np, c.off@[p] <= e < c.off@[p + 1],
    ensures c.lo <= c.pq@[e] < c.hi,
{
    assert(pent(pl, iv, c.lo as int, c.hi as int, sh, p, c.pq@, c.ph@, c.px@, c.pa@, e));
    reveal(pent);
}

proof fn lemma_gent_frame(pl: HPlan, iv: Seq<Vec<u32>>, n: int, p: int, sh: u32, xlo: int, m: int, eq0: Seq<u32>,
    eh0: Seq<u64>, ex0: Seq<u64>, ea0: Seq<i64>, eq1: Seq<u32>, eh1: Seq<u64>, ex1: Seq<u64>, ea1: Seq<i64>, i: int)
    requires
        gent(pl, iv, n, p, sh, xlo, m, eq0, eh0, ex0, ea0, i),
        eq1[i] == eq0[i], eh1[i] == eh0[i], ex1[i] == ex0[i],
        forall|a: int| 0 <= a < pl.ev@.len() ==> #[trigger] ea1[a * m + i] == ea0[a * m + i],
    ensures gent(pl, iv, n, p, sh, xlo, m, eq1, eh1, ex1, ea1, i),
{
    reveal(gent);
}

/// The entries of partition `p` of every chunk, in chunk order, with their masked hashes, offsets from `xlo` and
/// evaluated arguments (`false`: not `m` entries).
#[verifier::spinoff_prover]
fn gather(outs: &Vec<HChunk>, p: usize, m: usize, xlo: i64, ne: usize, Ghost(pl): Ghost<HPlan>, Ghost(iv): Ghost<Seq<Vec<u32>>>,
    Ghost(n): Ghost<int>, np: usize, Ghost(sh): Ghost<u32>, eq: &mut Vec<u32>, eh: &mut Vec<u64>, ex: &mut Vec<u64>,
    ea: &mut Vec<i64>) -> (ok: bool)
    requires
        hplan_wf(pl),
        ne == pl.ev@.len(),
        outs_ok(pl, iv, n, np as int, sh, outs@),
        p < np,
        m <= old(eq)@.len(),
        m <= old(eh)@.len(),
        m <= old(ex)@.len(),
        pl.ev@.len() * m <= old(ea)@.len(),
        old(ea)@.len() <= usize::MAX,
    ensures
        final(eq)@.len() == old(eq)@.len(),
        final(eh)@.len() == old(eh)@.len(),
        final(ex)@.len() == old(ex)@.len(),
        final(ea)@.len() == old(ea)@.len(),
        ok ==> gath_ok(pl, iv, n, p as int, sh, xlo as int, m as int, final(eq)@, final(eh)@, final(ex)@, final(ea)@,
            m as int, n),
    no_unwind
{
    let nt = outs.len();
    let ghost (lq, lh, lx, la) = (eq@.len(), eh@.len(), ex@.len(), ea@.len());
    let mut i: usize = 0;
    let mut t: usize = 0;
    while t < nt
        invariant
            hplan_wf(pl),
            nt == outs@.len(),
            ne == pl.ev@.len(),
            outs_ok(pl, iv, n, np as int, sh, outs@),
            p < np,
            t <= nt,
            i <= m,
            eq@.len() == lq, eh@.len() == lh, ex@.len() == lx, ea@.len() == la,
            lq == old(eq)@.len(), lh == old(eh)@.len(), lx == old(ex)@.len(), la == old(ea)@.len(),
            m <= lq, m <= lh, m <= lx, ne * m <= la, la <= usize::MAX,
            gath_ok(pl, iv, n, p as int, sh, xlo as int, m as int, eq@, eh@, ex@, ea@, i as int,
                if t < nt { outs@[t as int].lo as int } else { n }),
        decreases nt - t,
    {
        let c = &outs[t];
        let clen = c.hi - c.lo;
        proof {
            assert(chunk_ok(pl, iv, np as int, sh, outs@[t as int]));
            lemma_off_le(c.off@, np as int, p as int, p as int + 1);
            lemma_off_le(c.off@, np as int, p as int + 1, np as int);
        }
        let a = c.off[p];
        let z = c.off[p + 1];
        let _pal = c.pa.len();
        proof {
            let b0 = outs@[t as int].lo as int;
            let b1 = if a < z { c.pq@[a as int] as int } else if t + 1 < nt { outs@[t + 1].lo as int } else { n };
            assert(b0 <= b1) by {
                if a < z {
                    lemma_pent_in(pl, iv, *c, np as int, sh, p as int, a as int);
                } else if t + 1 < nt {
                    assert(outs@[t as int].hi <= outs@[t + 1].lo);
                }
            }
            lemma_gath_bound(pl, iv, n, p as int, sh, xlo as int, m as int, eq@, eh@, ex@, ea@, i as int, b0, b1);
        }
        let mut e = a;
        while e < z
            invariant
                hplan_wf(pl),
                ne == pl.ev@.len(),
                outs_ok(pl, iv, n, np as int, sh, outs@),
                chunk_ok(pl, iv, np as int, sh, *c),
                *c == outs@[t as int],
                c.hi <= n,
                p < np,
                t < nt,
                nt == outs@.len(),
                clen == c.hi - c.lo,
                a == c.off@[p as int],
                z == c.off@[p as int + 1],
                z <= clen,
                a <= e <= z,
                i <= m,
                eq@.len() == lq, eh@.len() == lh, ex@.len() == lx, ea@.len() == la,
                lq == old(eq)@.len(), lh == old(eh)@.len(), lx == old(ex)@.len(), la == old(ea)@.len(),
                m <= lq, m <= lh, m <= lx, ne * m <= la, la <= usize::MAX,
                c.pa@.len() == ne * clen,
                ne * clen <= usize::MAX,
                gath_ok(pl, iv, n, p as int, sh, xlo as int, m as int, eq@, eh@, ex@, ea@, i as int,
                    if e < z { c.pq@[e as int] as int } else if t + 1 < nt { outs@[t + 1].lo as int } else { n }),
            decreases z - e,
        {
            if i >= m {
                return false;
            }
            let x = c.px[e];
            let d = (x as i128) - (xlo as i128);
            if d < 0 || d >= 0x1_0000_0000_0000 {
                return false;
            }
            let ghost (q0, h0, x0, a0) = (eq@, eh@, ex@, ea@);
            eq[i] = c.pq[e];
            eh[i] = c.ph[e] & 0x7f_ffff_ffff_ffffu64;
            ex[i] = d as u64;
            let mut e2: usize = 0;
            while e2 < ne
                invariant
                    hplan_wf(pl),
                    ne == pl.ev@.len(),
                    i < m,
                    e < clen,
                    c.pa@.len() == ne * clen,
                    ne * clen <= usize::MAX,
                    ea@.len() == la,
                    a0.len() == la,
                    ne * m <= la,
                    la <= usize::MAX,
                    e2 <= ne,
                    forall|a2: int| 0 <= a2 < e2 ==> #[trigger] ea@[a2 * m + i] == c.pa@[a2 * clen + e],
                    forall|a2: int, i2: int| 0 <= a2 < ne && 0 <= i2 < m && i2 != i ==> #[trigger] ea@[a2 * m + i2] == a0[a2 * m + i2],
                decreases ne - e2,
            {
                proof {
                    crate::agent::aggregation::general_group_by::lemma_grid(e2 as int, i as int, m as int, ne as int);
                    crate::agent::aggregation::general_group_by::lemma_grid(e2 as int, e as int, clen as int, ne as int);
                }
                let ghost ea1 = ea@;
                ea[e2 * m + i] = c.pa[e2 * clen + e];
                proof {
                    assert forall|a2: int| 0 <= a2 < e2 + 1 implies #[trigger] ea@[a2 * m + i] == c.pa@[a2 * clen + e] by {
                        if a2 < e2 {
                            assert(a2 * m + i != e2 * m + i) by (nonlinear_arith) requires a2 < e2, m > 0;
                            assert(ea@[a2 * m + i] == ea1[a2 * m + i]);
                        }
                    }
                    assert forall|a2: int, i2: int| 0 <= a2 < ne && 0 <= i2 < m && i2 != i implies #[trigger] ea@[a2 * m + i2] == a0[a2 * m + i2] by {
                        crate::agent::aggregation::general_group_by::lemma_grid(a2, i2, m as int, ne as int);
                        if a2 * m + i2 == e2 * m + i {
                            crate::agent::aggregation::general_group_by::lemma_grid_inj(a2, i2, e2 as int, i as int, m as int);
                        }
                        assert(ea@[a2 * m + i2] == ea1[a2 * m + i2]);
                    }
                }
                e2 = e2 + 1;
            }
            proof {
                lemma_gent_new(pl, iv, n, p as int, sh, xlo as int, m as int, eq@, eh@, ex@, ea@, i as int, *c, np as int, e as int);
                let bound0 = c.pq@[e as int] as int;
                let bound1 = if e + 1 < z { c.pq@[e + 1] as int } else if t + 1 < nt { outs@[t + 1].lo as int } else { n };
                assert(bound0 < bound1) by {
                    if e + 1 < z {
                        assert(c.off@[p as int] <= e < e + 1 < c.off@[p as int + 1]);
                        assert(c.pq@[e as int] < c.pq@[e + 1]);
                    } else if t + 1 < nt {
                        assert(outs@[t as int].hi <= outs@[t + 1].lo);
                        lemma_pent_in(pl, iv, *c, np as int, sh, p as int, e as int);
                    } else {
                        lemma_pent_in(pl, iv, *c, np as int, sh, p as int, e as int);
                    }
                }
                assert forall|i2: int| 0 <= i2 < i + 1 implies #[trigger] gent(pl, iv, n, p as int, sh, xlo as int, m as int, eq@, eh@, ex@, ea@, i2) by {
                    if i2 < i {
                        assert(gent(pl, iv, n, p as int, sh, xlo as int, m as int, q0, h0, x0, a0, i2));
                        lemma_gent_frame(pl, iv, n, p as int, sh, xlo as int, m as int, q0, h0, x0, a0, eq@, eh@, ex@, ea@, i2);
                    }
                }
                assert forall|i2: int| 0 <= i2 < i + 1 implies (#[trigger] eq@[i2] as int) < bound1 by {
                    if i2 < i {
                        assert(eq@[i2] == q0[i2]);
                    }
                }
                assert forall|i1: int, i2: int| 0 <= i1 < i2 < i + 1 implies #[trigger] eq@[i1] < #[trigger] eq@[i2] by {
                    assert(eq@[i1] == q0[i1]);
                    if i2 < i {
                        assert(eq@[i2] == q0[i2]);
                    }
                }
            }
            i = i + 1;
            e = e + 1;
        }
        t = t + 1;
    }
    i == m
}

// =========================================================================================== the scan

proof fn lemma_vals_push(pl: HPlan, iv: Seq<Vec<u32>>, src: Seq<int>, a: int, y: int)
    requires a <= y,
    ensures
        forall|j: int| #[trigger] gvals(pl, iv, src, j, a, y + 1) == gvals(pl, iv, src, j, a, y).push(aval(pl, j, ids_tuple(iv, src[y]))),
        dvals(pl, iv, src, a, y + 1) == dvals(pl, iv, src, a, y).push(xval(pl.xcol, txi(pl, ids_tuple(iv, src[y])))),
{
    assert forall|j: int| #[trigger] gvals(pl, iv, src, j, a, y + 1) == gvals(pl, iv, src, j, a, y).push(aval(pl, j, ids_tuple(iv, src[y]))) by {
        assert(gvals(pl, iv, src, j, a, y + 1) =~= gvals(pl, iv, src, j, a, y).push(aval(pl, j, ids_tuple(iv, src[y]))));
    }
    assert(dvals(pl, iv, src, a, y + 1) =~= dvals(pl, iv, src, a, y).push(xval(pl.xcol, txi(pl, ids_tuple(iv, src[y])))));
}

/// The cells of one group (`ga[gbase .. gbase + na]`, `c0` rows so far) with one more tuple `t` whose evaluated
/// arguments are `ea[a * m + i]` (`false`: an `i128` overflow).
pub fn cells_add(pl: &HPlan, ea: &Vec<i64>, m: usize, i: usize, ga: &mut Vec<i128>, gbase: usize, c0: i64,
    Ghost(t): Ghost<Seq<u32>>, Ghost(vs): Ghost<spec_fn(int) -> Seq<Val>>) -> (ok: bool)
    requires
        hplan_wf(*pl),
        i < m,
        pl.ev@.len() * m <= ea@.len(),
        gbase + pl.na <= old(ga)@.len(),
        0 <= c0 < i64::MAX,
        forall|a: int| 0 <= a < pl.ev@.len() ==> #[trigger] ea@[a * m + i] as int == targ(*pl, a, t),
        forall|j: int| 0 <= j < pl.na && #[trigger] pl.ops@[j] != 5 ==>
            cellv(pl.av@[j], pl.tys@[j], c0 as int, c0 as int, old(ga)@[gbase + j] as int, vs(j)),
    ensures
        final(ga)@.len() == old(ga)@.len(),
        forall|x: int| 0 <= x < old(ga)@.len() && !(gbase <= x < gbase + pl.na) ==> #[trigger] final(ga)@[x] == old(ga)@[x],
        ok ==> forall|j: int| 0 <= j < pl.na && #[trigger] pl.ops@[j] != 5 ==>
            cellv(pl.av@[j], pl.tys@[j], c0 + 1, c0 + 1, final(ga)@[gbase + j] as int, vs(j).push(aval(*pl, j, t))),
    no_unwind
{
    let ghost g0 = ga@;
    let na = pl.na;
    let _el = ea.len();
    let _gl = ga.len();
    let mut j: usize = 0;
    while j < na
        invariant
            hplan_wf(*pl),
            na == pl.na,
            i < m,
            pl.ev@.len() * m <= ea@.len(),
            ea@.len() <= usize::MAX,
            g0 == old(ga)@,
            g0.len() <= usize::MAX,
            gbase + na <= g0.len(),
            ga@.len() == g0.len(),
            0 <= c0 < i64::MAX,
            j <= na,
            forall|a: int| 0 <= a < pl.ev@.len() ==> #[trigger] ea@[a * m + i] as int == targ(*pl, a, t),
            forall|j2: int| 0 <= j2 < na && #[trigger] pl.ops@[j2] != 5 ==>
                cellv(pl.av@[j2], pl.tys@[j2], c0 as int, c0 as int, g0[gbase + j2] as int, vs(j2)),
            forall|x: int| 0 <= x < g0.len() && !(gbase <= x < gbase + j) ==> #[trigger] ga@[x] == g0[x],
            forall|j2: int| 0 <= j2 < j && #[trigger] pl.ops@[j2] != 5 ==>
                cellv(pl.av@[j2], pl.tys@[j2], c0 + 1, c0 + 1, ga@[gbase + j2] as int, vs(j2).push(aval(*pl, j2, t))),
        decreases na - j,
    {
        let op = pl.ops[j];
        if op != 5 {
            let x: i128 = if op == 0 {
                0
            } else {
                let a = pl.eix[j];
                proof {
                    assert(1 <= pl.ops@[j as int] <= 4);
                    crate::agent::aggregation::general_group_by::lemma_grid(a as int, i as int, m as int, pl.ev@.len() as int);
                }
                ea[a * m + i] as i128
            };
            let s0 = ga[gbase + j];
            let z = match astep_exec(op, c0 == 0, s0, x) {
                Some(z) => z,
                None => { return false; },
            };
            let ghost ga1 = ga@;
            ga[gbase + j] = z;
            proof {
                assert(x as int == ax(*pl, j as int, t));
                assert(agg_shape(pl.av@[j as int], pl.tys@[j as int], pl.ops@[j as int]));
                assert(s0 == g0[gbase + j]);
                lemma_cellv_step(pl.av@[j as int], pl.tys@[j as int], op, c0 as int, c0 as int, s0 as int, vs(j as int), x as int);
                assert(aval(*pl, j as int, t) == argval(op, pl.tys@[j as int], x as int));
                assert forall|j2: int| 0 <= j2 < j + 1 && #[trigger] pl.ops@[j2] != 5 implies
                    cellv(pl.av@[j2], pl.tys@[j2], c0 + 1, c0 + 1, ga@[gbase + j2] as int, vs(j2).push(aval(*pl, j2, t))) by {
                    if j2 < j {
                        assert(ga@[gbase + j2] == ga1[gbase + j2]);
                    }
                }
                assert forall|x2: int| 0 <= x2 < g0.len() && !(gbase <= x2 < gbase + j + 1) implies #[trigger] ga@[x2] == g0[x2] by {
                    assert(ga@[x2] == ga1[x2]);
                }
            }
        }
        j = j + 1;
    }
    true
}

proof fn lemma_grp_frame(pl: HPlan, iv: Seq<Vec<u32>>, src: Seq<int>, a: int, b: int, rq: int, gc: int, ga0: Seq<i128>,
    ga1: Seq<i128>, gbase: int, gd: int)
    requires
        grp_ok(pl, iv, src, a, b, rq, gc, ga0, gbase, gd),
        forall|j: int| 0 <= j < pl.na ==> #[trigger] ga1[gbase + j] == ga0[gbase + j],
    ensures grp_ok(pl, iv, src, a, b, rq, gc, ga1, gbase, gd),
{
    reveal(grp_ok);
    assert forall|j: int| 0 <= j < pl.na && #[trigger] pl.ops@[j] != 5 implies
        cellv(pl.av@[j], pl.tys@[j], gc, gc, ga1[gbase + j] as int, gvals(pl, iv, src, j, a, b)) by {
        assert(ga1[gbase + j] == ga0[gbase + j]);
    }
}

/// The scan order: position `y` is entry `va[y]`.
pub open spec fn sorder(eq: Seq<u32>, va: Seq<u32>, m: int) -> Seq<int> {
    Seq::new(m as nat, |y: int| eq[va[y] as int] as int)
}

#[verifier::opaque]
pub open spec fn spre(pl: HPlan, iv: Seq<Vec<u32>>, n: int, p: int, sh: u32, xlo: int, m: int, eq: Seq<u32>, eh: Seq<u64>,
    ex: Seq<u64>, ea: Seq<i64>, va: Seq<u32>) -> bool {
    gath_ok(pl, iv, n, p, sh, xlo, m, eq, eh, ex, ea, m, n) && inj_below(va, m)
}

proof fn lemma_ex_upto(pl: HPlan, iv: Seq<Vec<u32>>, n: int, p: int, sh: u32, xlo: int, m: int, eq: Seq<u32>, eh: Seq<u64>,
    ex: Seq<u64>, ea: Seq<i64>, va: Seq<u32>, y: int)
    requires spre(pl, iv, n, p, sh, xlo, m, eq, eh, ex, ea, va), 0 <= y < m,
    ensures forall|z: int| 0 <= z <= y ==> #[trigger] ex[va[z] as int] as int == txi(pl, ids_tuple(iv, sorder(eq, va, m)[z])) - xlo,
{
    assert forall|z: int| 0 <= z <= y implies #[trigger] ex[va[z] as int] as int == txi(pl, ids_tuple(iv, sorder(eq, va, m)[z])) - xlo by {
        lemma_pos(pl, iv, n, p, sh, xlo, m, eq, eh, ex, ea, va, z);
    }
}

proof fn lemma_pos(pl: HPlan, iv: Seq<Vec<u32>>, n: int, p: int, sh: u32, xlo: int, m: int, eq: Seq<u32>, eh: Seq<u64>,
    ex: Seq<u64>, ea: Seq<i64>, va: Seq<u32>, y: int)
    requires
        spre(pl, iv, n, p, sh, xlo, m, eq, eh, ex, ea, va),
        0 <= y < m,
    ensures ({
        let i = va[y] as int;
        let t = ids_tuple(iv, sorder(eq, va, m)[y]);
        &&& 0 <= i < m
        &&& sorder(eq, va, m)[y] == eq[i] as int
        &&& (eq[i] as int) < n
        &&& tgood(pl, t)
        &&& eh[i] == hhash(pl.keys@, t) & hmask()
        &&& hpart(hhash(pl.keys@, t), sh) == p
        &&& ex[i] as int == txi(pl, t) - xlo
        &&& forall|a: int| 0 <= a < pl.ev@.len() ==> #[trigger] ea[a * m + i] as int == targ(pl, a, t)
    }),
{
    reveal(spre);
    let i = va[y] as int;
    assert(gent(pl, iv, n, p, sh, xlo, m, eq, eh, ex, ea, i));
    reveal(gent);
}

proof fn lemma_grp_first(pl: HPlan, iv: Seq<Vec<u32>>, src: Seq<int>, y: int, ga: Seq<i128>, gbase: int)
    requires
        0 <= y < src.len(),
        forall|j: int| 0 <= j < pl.na && #[trigger] pl.ops@[j] != 5 ==>
            cellv(pl.av@[j], pl.tys@[j], 1, 1, ga[gbase + j] as int, gvals(pl, iv, src, j, y, y).push(aval(pl, j, ids_tuple(iv, src[y])))),
    ensures grp_ok(pl, iv, src, y, y + 1, src[y], 1, ga, gbase, 1),
{
    lemma_vals_push(pl, iv, src, y, y);
    reveal(grp_ok);
    let d = dvals(pl, iv, src, y, y + 1);
    assert(dvals(pl, iv, src, y, y) =~= Seq::<Val>::empty());
    assert(vals_set(d) == vals_set(Seq::<Val>::empty()).insert(d.last())) by {
        assert(d.drop_last() =~= Seq::<Val>::empty());
    }
    assert(vals_set(Seq::<Val>::empty()) == Set::<Val>::empty());
    assert(Set::<Val>::empty().insert(d.last()).len() == 1) by {
        vstd::set::lemma_set_insert_len(Set::<Val>::empty(), d.last());
    }
    assert forall|j: int| 0 <= j < pl.na && #[trigger] pl.ops@[j] != 5 implies
        cellv(pl.av@[j], pl.tys@[j], 1, 1, ga[gbase + j] as int, gvals(pl, iv, src, j, y, y + 1)) by {
    }
}

#[verifier::spinoff_prover]
proof fn lemma_grp_next(pl: HPlan, iv: Seq<Vec<u32>>, src: Seq<int>, a: int, y: int, rq: int, gc: int, ga0: Seq<i128>,
    ga1: Seq<i128>, gbase: int, gd: int, newx: bool, xs: spec_fn(int) -> int)
    requires
        hplan_wf(pl),
        grp_ok(pl, iv, src, a, y, rq, gc, ga0, gbase, gd),
        y < src.len(),
        hkrow(pl.keys@, ids_tuple(iv, src[y])) == hkrow(pl.keys@, ids_tuple(iv, rq)),
        forall|j: int| 0 <= j < pl.na && #[trigger] pl.ops@[j] != 5 ==>
            cellv(pl.av@[j], pl.tys@[j], gc + 1, gc + 1, ga1[gbase + j] as int, gvals(pl, iv, src, j, a, y).push(aval(pl, j, ids_tuple(iv, src[y])))),
        forall|z: int| a <= z <= y ==> #[trigger] xs(z) == txi(pl, ids_tuple(iv, src[z])),
        forall|z: int| a <= z < y ==> #[trigger] xs(z) <= xs(y - 1),
        xs(y - 1) <= xs(y),
        newx == (xs(y) != xs(y - 1)),
    ensures grp_ok(pl, iv, src, a, y + 1, rq, gc + 1, ga1, gbase, gd + (if newx { 1int } else { 0int })),
{
    reveal(grp_ok);
    lemma_vals_push(pl, iv, src, a, y);
    let d0 = dvals(pl, iv, src, a, y);
    let v = xval(pl.xcol, txi(pl, ids_tuple(iv, src[y])));
    let d1 = dvals(pl, iv, src, a, y + 1);
    assert(d1.drop_last() =~= d0);
    assert(vals_set(d1) == vals_set(d0).insert(v));
    lemma_vals_set(d0);
    vstd::set::lemma_set_insert_len(vals_set(d0), v);
    if newx {
        assert(!d0.contains(v)) by {
            if d0.contains(v) {
                let r = choose|r: int| 0 <= r < d0.len() && d0[r] == v;
                assert(d0[r] == xval(pl.xcol, txi(pl, ids_tuple(iv, src[a + r]))));
                lemma_xval(pl.xcol, txi(pl, ids_tuple(iv, src[a + r])), txi(pl, ids_tuple(iv, src[y])));
                assert(xs(a + r) == xs(y));
                assert(xs(a + r) <= xs(y - 1));
            }
        }
    } else {
        assert(d0[y - 1 - a] == xval(pl.xcol, txi(pl, ids_tuple(iv, src[y - 1]))));
        assert(d0.contains(v));
    }
    assert forall|z: int| a <= z < y + 1 implies #[trigger] hkrow(pl.keys@, ids_tuple(iv, src[z])) == hkrow(pl.keys@, ids_tuple(iv, rq)) by {}
}

/// The scan state after positions `0 .. y`: closed groups `g' < g`, the open group `g` over `gst[g] .. y`, the runs'
/// masked hashes strictly increasing, the open run's offsets bounded by the last one.
#[verifier::opaque]
pub open spec fn scan_ok(pl: HPlan, iv: Seq<Vec<u32>>, src: Seq<int>, eh: Seq<u64>, ex: Seq<u64>, va: Seq<u32>, y: int,
    g: int, gst: Seq<int>, rq: Seq<u32>, gc: Seq<i64>, ga: Seq<i128>, gd: Seq<i64>) -> bool {
    &&& 0 <= g < y
    &&& gst.len() == g + 1
    &&& gst[0] == 0
    &&& gst[g] < y
    &&& forall|g2: int| 0 <= g2 < g ==> #[trigger] gst[g2] < gst[g2 + 1]
    &&& forall|g2: int| 0 <= g2 < g ==> #[trigger] grp_ok(pl, iv, src, gst[g2], gst[g2 + 1], rq[g2] as int, gc[g2] as int, ga,
            g2 * pl.na, gd[g2] as int)
    &&& grp_ok(pl, iv, src, gst[g], y, rq[g] as int, gc[g] as int, ga, g * pl.na, gd[g] as int)
    &&& forall|g1: int, g2: int| 0 <= g1 < g2 <= g ==> eh[va[#[trigger] gst[g1]] as int] < eh[va[#[trigger] gst[g2]] as int]
    &&& forall|z: int| gst[g] <= z < y ==> #[trigger] eh[va[z] as int] == eh[va[gst[g]] as int]
    &&& forall|z: int| gst[g] <= z < y ==> #[trigger] ex[va[z] as int] <= ex[va[y - 1] as int]
}

proof fn lemma_open_one(pl: HPlan, iv: Seq<Vec<u32>>, src: Seq<int>, a: int, b: int, rq: int, gc: int, a0: Seq<i128>,
    a1: Seq<i128>, g2: int, g: int, gd: int)
    requires
        grp_ok(pl, iv, src, a, b, rq, gc, a0, g2 * pl.na, gd),
        0 <= g2 <= g,
        forall|x: int| 0 <= x < (g + 1) * pl.na ==> #[trigger] a1[x] == a0[x],
    ensures grp_ok(pl, iv, src, a, b, rq, gc, a1, g2 * pl.na, gd),
{
    let na = pl.na as int;
    assert forall|j: int| 0 <= j < pl.na implies #[trigger] a1[g2 * na + j] == a0[g2 * na + j] by {
        assert(g2 * na + j < (g + 1) * na) by (nonlinear_arith) requires 0 <= g2 <= g, 0 <= j < na;
        assert(0 <= g2 * na) by (nonlinear_arith) requires 0 <= g2, 0 <= na;
    }
    lemma_grp_frame(pl, iv, src, a, b, rq, gc, a0, a1, g2 * pl.na, gd);
}

#[verifier::spinoff_prover]
proof fn lemma_scan_open(pl: HPlan, iv: Seq<Vec<u32>>, src: Seq<int>, eh: Seq<u64>, ex: Seq<u64>, va: Seq<u32>, y: int,
    g: int, gst0: Seq<int>, r0: Seq<u32>, c0: Seq<i64>, a0: Seq<i128>, d0: Seq<i64>, gst: Seq<int>, r1: Seq<u32>,
    c1: Seq<i64>, a1: Seq<i128>, d1: Seq<i64>)
    requires
        scan_ok(pl, iv, src, eh, ex, va, y, g, gst0, r0, c0, a0, d0),
        y < src.len(),
        eh[va[y - 1] as int] < eh[va[y] as int],
        gst == gst0.push(y),
        r1.len() == r0.len(), c1.len() == c0.len(), d1.len() == d0.len(),
        g + 1 < r0.len(), g + 1 < c0.len(), g + 1 < d0.len(),
        forall|g2: int| 0 <= g2 <= g ==> #[trigger] r1[g2] == r0[g2],
        forall|g2: int| 0 <= g2 <= g ==> #[trigger] c1[g2] == c0[g2],
        forall|g2: int| 0 <= g2 <= g ==> #[trigger] d1[g2] == d0[g2],
        r1[g + 1] as int == src[y],
        c1[g + 1] == 1,
        d1[g + 1] == 1,
        forall|x: int| 0 <= x < (g + 1) * pl.na ==> #[trigger] a1[x] == a0[x],
        grp_ok(pl, iv, src, y, y + 1, src[y], 1, a1, (g + 1) * pl.na, 1),
    ensures
        scan_ok(pl, iv, src, eh, ex, va, y + 1, g + 1, gst, r1, c1, a1, d1),
{
    reveal(scan_ok);
    let na = pl.na as int;
    assert forall|g2: int| 0 <= g2 < g + 1 implies #[trigger] grp_ok(pl, iv, src, gst[g2], gst[g2 + 1], r1[g2] as int,
        c1[g2] as int, a1, g2 * pl.na, d1[g2] as int) by {
        let (a, b) = if g2 < g { (gst0[g2], gst0[g2 + 1]) } else { (gst0[g], y) };
        assert(gst[g2] == a && gst[g2 + 1] == b);
        assert(grp_ok(pl, iv, src, a, b, r0[g2] as int, c0[g2] as int, a0, g2 * pl.na, d0[g2] as int));
        lemma_open_one(pl, iv, src, a, b, r0[g2] as int, c0[g2] as int, a0, a1, g2, g, d0[g2] as int);
        assert(r1[g2] == r0[g2]);
        assert(c1[g2] == c0[g2]);
        assert(d1[g2] == d0[g2]);
    }
    assert forall|g2: int| 0 <= g2 < g + 1 implies #[trigger] gst[g2] < gst[g2 + 1] by {
        if g2 < g {
            assert(gst[g2] == gst0[g2] && gst[g2 + 1] == gst0[g2 + 1]);
        }
    }
    assert(eh[va[gst0[g]] as int] == eh[va[y - 1] as int]) by {
        assert(gst0[g] <= y - 1 < y);
    }
    assert forall|g1: int, g2: int| 0 <= g1 < g2 <= g + 1 implies eh[va[#[trigger] gst[g1]] as int] < eh[va[#[trigger] gst[g2]] as int] by {
        assert(gst[g1] == gst0[g1]);
        if g2 <= g {
            assert(gst[g2] == gst0[g2]);
        } else {
            if g1 < g {
                assert(eh[va[gst0[g1]] as int] < eh[va[gst0[g]] as int]);
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_scan_same(pl: HPlan, iv: Seq<Vec<u32>>, src: Seq<int>, eh: Seq<u64>, ex: Seq<u64>, va: Seq<u32>, y: int,
    g: int, gst: Seq<int>, r0: Seq<u32>, c0: Seq<i64>, a0: Seq<i128>, d0: Seq<i64>, r1: Seq<u32>, c1: Seq<i64>,
    a1: Seq<i128>, d1: Seq<i64>, newx: bool, xlo: int)
    requires
        hplan_wf(pl),
        scan_ok(pl, iv, src, eh, ex, va, y, g, gst, r0, c0, a0, d0),
        y < src.len(),
        eh[va[y] as int] == eh[va[y - 1] as int],
        ex[va[y - 1] as int] <= ex[va[y] as int],
        newx == (ex[va[y] as int] != ex[va[y - 1] as int]),
        forall|z: int| 0 <= z <= y ==> #[trigger] ex[va[z] as int] as int == txi(pl, ids_tuple(iv, src[z])) - xlo,
        hkrow(pl.keys@, ids_tuple(iv, src[y])) == hkrow(pl.keys@, ids_tuple(iv, src[gst[g]])),
        g < r0.len(), g < c0.len(), g < d0.len(),
        r1 == r0,
        c1 == c0.update(g, (c0[g] + 1) as i64),
        d1 == d0.update(g, (d0[g] + if newx { 1int } else { 0int }) as i64),
        0 <= c0[g] + 1 <= i64::MAX,
        0 <= d0[g] + 1 <= i64::MAX,
        forall|x: int| 0 <= x < a0.len() && !(g * pl.na <= x < g * pl.na + pl.na) ==> #[trigger] a1[x] == a0[x],
        a1.len() == a0.len(),
        (g + 1) * pl.na <= a0.len(),
        forall|j: int| 0 <= j < pl.na && #[trigger] pl.ops@[j] != 5 ==>
            cellv(pl.av@[j], pl.tys@[j], c0[g] + 1, c0[g] + 1, a1[g * pl.na + j] as int,
                gvals(pl, iv, src, j, gst[g], y).push(aval(pl, j, ids_tuple(iv, src[y])))),
    ensures
        scan_ok(pl, iv, src, eh, ex, va, y + 1, g, gst, r1, c1, a1, d1),
{
    reveal(scan_ok);    let na = pl.na as int;
    let a = gst[g];
    assert(grp_ok(pl, iv, src, a, y, r0[g] as int, c0[g] as int, a0, g * na, d0[g] as int));
    assert(r0[g] as int == src[a]) by { reveal(grp_ok); }
    let xs = |z: int| txi(pl, ids_tuple(iv, src[z]));
    assert forall|z: int| a <= z <= y implies #[trigger] xs(z) == txi(pl, ids_tuple(iv, src[z])) by {}
    assert forall|z: int| a <= z < y implies #[trigger] xs(z) <= xs(y - 1) by {
        assert(ex[va[z] as int] <= ex[va[y - 1] as int]);
        assert(ex[va[z] as int] as int == txi(pl, ids_tuple(iv, src[z])) - xlo);
        assert(ex[va[y - 1] as int] as int == txi(pl, ids_tuple(iv, src[y - 1])) - xlo);
    }
    assert(ex[va[y] as int] as int == txi(pl, ids_tuple(iv, src[y])) - xlo);
    assert(ex[va[y - 1] as int] as int == txi(pl, ids_tuple(iv, src[y - 1])) - xlo);
    lemma_grp_next(pl, iv, src, a, y, r0[g] as int, c0[g] as int, a0, a1, g * na, d0[g] as int, newx, xs);
    assert forall|g2: int| 0 <= g2 < g implies #[trigger] grp_ok(pl, iv, src, gst[g2], gst[g2 + 1], r1[g2] as int,
        c1[g2] as int, a1, g2 * pl.na, d1[g2] as int) by {
        assert(c1[g2] == c0[g2] && d1[g2] == d0[g2]);
        assert(grp_ok(pl, iv, src, gst[g2], gst[g2 + 1], r0[g2] as int, c0[g2] as int, a0, g2 * pl.na, d0[g2] as int));
        assert forall|j: int| 0 <= j < pl.na implies #[trigger] a1[g2 * na + j] == a0[g2 * na + j] by {
            assert(g2 * na + j < g * na) by (nonlinear_arith) requires 0 <= g2 < g, 0 <= j < na;
            assert(0 <= g2 * na + j) by (nonlinear_arith) requires 0 <= g2, 0 <= j, 0 <= na;
            assert(g * na <= (g + 1) * na) by (nonlinear_arith) requires 0 <= g, 0 <= na;
        }
        lemma_grp_frame(pl, iv, src, gst[g2], gst[g2 + 1], r0[g2] as int, c0[g2] as int, a0, a1, g2 * pl.na, d0[g2] as int);
    }
    assert(c1[g] as int == c0[g] + 1);
    assert(d1[g] as int == d0[g] + if newx { 1int } else { 0int });
    assert forall|z: int| gst[g] <= z < y + 1 implies #[trigger] eh[va[z] as int] == eh[va[gst[g]] as int] by {}
    assert forall|z: int| gst[g] <= z < y + 1 implies #[trigger] ex[va[z] as int] <= ex[va[y] as int] by {
        if z < y {
            assert(ex[va[z] as int] <= ex[va[y - 1] as int]);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_scan_done(pl: HPlan, iv: Seq<Vec<u32>>, n: int, p: int, sh: u32, xlo: int, m: int, eq: Seq<u32>,
    eh: Seq<u64>, ex: Seq<u64>, ea: Seq<i64>, va: Seq<u32>, g: int, gst: Seq<int>, rq: Seq<u32>, gc: Seq<i64>,
    ga: Seq<i128>, gd: Seq<i64>)
    requires
        hplan_wf(pl),
        spre(pl, iv, n, p, sh, xlo, m, eq, eh, ex, ea, va),
        scan_ok(pl, iv, sorder(eq, va, m), eh, ex, va, m, g, gst, rq, gc, ga, gd),
        m <= rq.len(), m <= gc.len(), m <= gd.len(), m * pl.na <= ga.len(),
    ensures
        part_ok(pl, iv, n, p, sh, m, g + 1, sorder(eq, va, m), gst.push(m), rq, gc, ga, gd),
{
    reveal(scan_ok);
    reveal(spre);
    let src = sorder(eq, va, m);
    let gf = gst.push(m);
    let na = pl.na as int;
    assert forall|y: int| 0 <= y < m implies 0 <= #[trigger] src[y] < n && tgood(pl, ids_tuple(iv, src[y]))
        && hpart(hhash(pl.keys@, ids_tuple(iv, src[y])), sh) == p by {
        lemma_pos(pl, iv, n, p, sh, xlo, m, eq, eh, ex, ea, va, y);
    }
    assert forall|y1: int, y2: int| 0 <= y1 < m && 0 <= y2 < m && y1 != y2 implies #[trigger] src[y1] != #[trigger] src[y2] by {
        let i1 = va[y1] as int;
        let i2 = va[y2] as int;
        assert(i1 != i2);
        if i1 < i2 {
            assert(eq[i1] < eq[i2]);
        } else {
            assert(eq[i2] < eq[i1]);
        }
    }
    assert(m * na >= (g + 1) * na) by (nonlinear_arith) requires g < m, 0 <= na;
    assert forall|g2: int| 0 <= g2 < g + 1 implies #[trigger] gf[g2] < gf[g2 + 1] by {
        if g2 < g {
            assert(gst[g2] < gst[g2 + 1]);
        }
    }
    assert forall|g2: int| 0 <= g2 < g + 1 implies #[trigger] grp_ok(pl, iv, src, gf[g2], gf[g2 + 1], rq[g2] as int, gc[g2] as int, ga,
        g2 * pl.na, gd[g2] as int) by {
        if g2 < g {
            assert(grp_ok(pl, iv, src, gst[g2], gst[g2 + 1], rq[g2] as int, gc[g2] as int, ga, g2 * pl.na, gd[g2] as int));
        }
    }
    // the representatives' masked hashes increase, so their key rows differ
    assert forall|g2: int| 0 <= g2 <= g implies (#[trigger] rq[g2]) as int == src[gst[g2]]
        && eh[va[gst[g2]] as int] == hhash(pl.keys@, ids_tuple(iv, rq[g2] as int)) & hmask() by {
        if g2 < g {
            assert(grp_ok(pl, iv, src, gst[g2], gst[g2 + 1], rq[g2] as int, gc[g2] as int, ga, g2 * pl.na, gd[g2] as int));
            assert(gst[g2] < gst[g2 + 1]);
        }
        reveal(grp_ok);
        assert(0 <= gst[g2] < m) by {
            if g2 < g {
                lemma_gst_lt(gst, g, g2);
            }
        }
        lemma_pos(pl, iv, n, p, sh, xlo, m, eq, eh, ex, ea, va, gst[g2]);
    }
    assert forall|g1: int, g2: int| 0 <= g1 < g + 1 && 0 <= g2 < g + 1 && g1 != g2 implies
        hkrow(pl.keys@, ids_tuple(iv, #[trigger] rq[g1] as int)) != hkrow(pl.keys@, ids_tuple(iv, #[trigger] rq[g2] as int)) by {
        assert(tgood(pl, ids_tuple(iv, rq[g1] as int)) && tgood(pl, ids_tuple(iv, rq[g2] as int))) by {
            assert(0 <= gst[g1] < m && 0 <= gst[g2] < m) by {
                if g1 < g { lemma_gst_lt(gst, g, g1); }
                if g2 < g { lemma_gst_lt(gst, g, g2); }
            }
        }
        reveal(tgood);
        if hkrow(pl.keys@, ids_tuple(iv, rq[g1] as int)) == hkrow(pl.keys@, ids_tuple(iv, rq[g2] as int)) {
            crate::agent::aggregation::hash::stored_key_hashing::lemma_hhash_eq(pl.keys@, ids_tuple(iv, rq[g1] as int), ids_tuple(iv, rq[g2] as int));
        }
        if g1 < g2 {
            assert(eh[va[gst[g1]] as int] < eh[va[gst[g2]] as int]);
        } else {
            assert(eh[va[gst[g2]] as int] < eh[va[gst[g1]] as int]);
        }
    }
}

proof fn lemma_gst_lt(gst: Seq<int>, g: int, g2: int)
    requires 0 <= g2 < g, gst.len() == g + 1, gst[0] == 0, forall|x: int| 0 <= x < g ==> #[trigger] gst[x] < gst[x + 1],
    ensures 0 <= gst[g2] < gst[g],
    decreases g - g2,
{
    if g2 + 1 < g {
        lemma_gst_lt(gst, g, g2 + 1);
    }
    lemma_gst_ge0(gst, g, g2);
}

proof fn lemma_gst_ge0(gst: Seq<int>, g: int, g2: int)
    requires 0 <= g2 <= g, gst.len() == g + 1, gst[0] == 0, forall|x: int| 0 <= x < g ==> #[trigger] gst[x] < gst[x + 1],
    ensures 0 <= gst[g2],
    decreases g2,
{
    if g2 > 0 {
        lemma_gst_ge0(gst, g, g2 - 1);
    }
}

proof fn lemma_scan_cells(pl: HPlan, iv: Seq<Vec<u32>>, src: Seq<int>, eh: Seq<u64>, ex: Seq<u64>, va: Seq<u32>, y: int,
    g: int, gst: Seq<int>, rq: Seq<u32>, gc: Seq<i64>, ga: Seq<i128>, gd: Seq<i64>)
    requires scan_ok(pl, iv, src, eh, ex, va, y, g, gst, rq, gc, ga, gd),
    ensures
        0 <= gst[g] < y,
        rq[g] as int == src[gst[g]],
        gc[g] as int == y - gst[g],
        forall|j: int| 0 <= j < pl.na && #[trigger] pl.ops@[j] != 5 ==>
            cellv(pl.av@[j], pl.tys@[j], gc[g] as int, gc[g] as int, ga[g * pl.na + j] as int, gvals(pl, iv, src, j, gst[g], y)),
{
    reveal(scan_ok);
    reveal(grp_ok);
}

/// Group `g1` opened with the tuple of entry `i` (scan position `y`): its representative, one row, its cells.
fn open_group(pl: &HPlan, ea: &Vec<i64>, m: usize, i: usize, eq: &Vec<u32>, rq: &mut Vec<u32>, gc: &mut Vec<i64>,
    ga: &mut Vec<i128>, gd: &mut Vec<i64>, g1: usize, Ghost(iv): Ghost<Seq<Vec<u32>>>, Ghost(src): Ghost<Seq<int>>,
    Ghost(y): Ghost<int>) -> (ok: bool)
    requires
        hplan_wf(*pl),
        i < m,
        i < eq@.len(),
        0 <= y < src.len(),
        src[y] == eq@[i as int] as int,
        pl.ev@.len() * m <= ea@.len(),
        forall|a: int| 0 <= a < pl.ev@.len() ==> #[trigger] ea@[a * m + i] as int == targ(*pl, a, ids_tuple(iv, src[y])),
        g1 < m,
        m <= old(rq)@.len(), m <= old(gc)@.len(), m <= old(gd)@.len(),
        m * pl.na <= old(ga)@.len(),
        old(ga)@.len() <= usize::MAX,
    ensures
        final(rq)@.len() == old(rq)@.len(),
        final(gc)@.len() == old(gc)@.len(),
        final(ga)@.len() == old(ga)@.len(),
        final(gd)@.len() == old(gd)@.len(),
        ok ==> {
            &&& forall|g2: int| 0 <= g2 < g1 ==> #[trigger] final(rq)@[g2] == old(rq)@[g2]
            &&& forall|g2: int| 0 <= g2 < g1 ==> #[trigger] final(gc)@[g2] == old(gc)@[g2]
            &&& forall|g2: int| 0 <= g2 < g1 ==> #[trigger] final(gd)@[g2] == old(gd)@[g2]
            &&& final(rq)@[g1 as int] as int == src[y]
            &&& final(gc)@[g1 as int] == 1
            &&& final(gd)@[g1 as int] == 1
            &&& forall|x: int| 0 <= x < g1 * pl.na ==> #[trigger] final(ga)@[x] == old(ga)@[x]
            &&& grp_ok(*pl, iv, src, y, y + 1, src[y], 1, final(ga)@, g1 * pl.na, 1)
        },
    no_unwind
{
    let na = pl.na;
    let ghost a0 = ga@;
    proof {
        assert(g1 * na + na <= m * na) by (nonlinear_arith) requires g1 < m, na >= 0;
        assert(0 <= g1 * na) by (nonlinear_arith) requires g1 >= 0, na >= 0;
    }
    rq[g1] = eq[i];
    gc[g1] = 0;
    gd[g1] = 1;
    let la = ga.len();
    let mut j1: usize = 0;
    while j1 < na
        invariant
            j1 <= na, na == pl.na, ga@.len() == la, la == a0.len(), g1 < m, g1 * na + na <= m * na, m * na <= la,
            la <= usize::MAX, 0 <= g1 * na,
            forall|j: int| 0 <= j < j1 ==> #[trigger] ga@[g1 * na + j] == 0,
            forall|x: int| 0 <= x < g1 * na ==> #[trigger] ga@[x] == a0[x],
        decreases na - j1,
    {
        ga[g1 * na + j1] = 0;
        j1 = j1 + 1;
    }
    let ghost a1 = ga@;
    let ghost vs1 = |j: int| gvals(*pl, iv, src, j, y, y);
    proof {
        assert forall|j: int| 0 <= j < pl.na && #[trigger] pl.ops@[j] != 5 implies
            cellv(pl.av@[j], pl.tys@[j], 0, 0, ga@[g1 * na + j] as int, vs1(j)) by {
            assert(vs1(j) =~= Seq::<Val>::empty());
            lemma_cellv_empty(pl.av@[j], pl.tys@[j], pl.ops@[j]);
        }
    }
    if !cells_add(pl, ea, m, i, ga, g1 * na, 0, Ghost(ids_tuple(iv, src[y])), Ghost(vs1)) {
        return false;
    }
    gc[g1] = 1;
    proof {
        lemma_grp_first(*pl, iv, src, y, ga@, g1 * na);
        assert forall|x: int| 0 <= x < g1 * pl.na implies #[trigger] ga@[x] == a0[x] by {
            assert(ga@[x] == a1[x]);
        }
    }
    true
}

/// The groups of the partition's entries in the order `va` (`false`: a hash collision or an order not reached).
#[verifier::spinoff_prover]
fn scan(pl: &HPlan, ids: &Vec<Vec<u32>>, Ghost(n): Ghost<int>, m: usize, Ghost(p): Ghost<int>, Ghost(sh): Ghost<u32>,
    Ghost(xlo): Ghost<int>, eq: &Vec<u32>, eh: &Vec<u64>, ex: &Vec<u64>, ea: &Vec<i64>, va: &Vec<u32>, kw: &Vec<i64>, km: &Vec<bool>,
    rq: &mut Vec<u32>, gc: &mut Vec<i64>, ga: &mut Vec<i128>, gd: &mut Vec<i64>) -> (r: (usize, bool, Ghost<Seq<int>>))
    requires
        hplan_wf(*pl),
        ids_len_ok(ids@, n),
        km@.len() == pl.keys@.len(),
        forall|i: int, kp: int| 0 <= i < m && 0 <= kp < pl.keys@.len() ==> #[trigger] ew_ok(*pl, ids@, eq@, kw@, km@, i, kp),
        1 <= m < 0x1_0000_0000,
        m <= eq@.len(), m <= eh@.len(), m <= ex@.len(),
        pl.ev@.len() * m <= ea@.len(),
        inj_below(va@, m as int),
        gath_ok(*pl, ids@, n, p, sh, xlo, m as int, eq@, eh@, ex@, ea@, m as int, n),
        m <= old(rq)@.len(), m <= old(gc)@.len(), m <= old(gd)@.len(),
        m * pl.na <= old(ga)@.len(),
        old(ga)@.len() <= usize::MAX,
    ensures
        final(rq)@.len() == old(rq)@.len(),
        final(gc)@.len() == old(gc)@.len(),
        final(ga)@.len() == old(ga)@.len(),
        final(gd)@.len() == old(gd)@.len(),
        r.1 ==> part_ok(*pl, ids@, n, p, sh, m as int, r.0 as int, sorder(eq@, va@, m as int), r.2@, final(rq)@, final(gc)@,
            final(ga)@, final(gd)@),
    no_unwind
{
    let ghost iv = ids@;
    let ghost src = sorder(eq@, va@, m as int);
    let na = pl.na;
    let ghost (lr, lc, la, ld) = (rq@.len(), gc@.len(), ga@.len(), gd@.len());
    proof {
        reveal(spre);
        assert(spre(*pl, iv, n, p, sh, xlo, m as int, eq@, eh@, ex@, ea@, va@));
    }
    // position 0 opens group 0
    let i0 = va[0] as usize;
    proof {
        lemma_pos(*pl, iv, n, p, sh, xlo, m as int, eq@, eh@, ex@, ea@, va@, 0);
        assert(na <= m * na) by (nonlinear_arith) requires m >= 1, na >= 0;
    }
    rq[0] = eq[i0];
    gc[0] = 0;
    gd[0] = 1;
    let mut j0: usize = 0;
    while j0 < na
        invariant j0 <= na, na == pl.na, ga@.len() == la, na <= m * na, m * na <= la,
            forall|j: int| 0 <= j < j0 ==> #[trigger] ga@[0 + j] == 0,
        decreases na - j0,
    {
        ga[j0] = 0;
        j0 = j0 + 1;
    }
    let ghost vs0 = |j: int| gvals(*pl, iv, src, j, 0, 0);
    proof {
        assert forall|j: int| 0 <= j < pl.na && #[trigger] pl.ops@[j] != 5 implies
            cellv(pl.av@[j], pl.tys@[j], 0, 0, ga@[0 + j] as int, vs0(j)) by {
            assert(vs0(j) =~= Seq::<Val>::empty());
            lemma_cellv_empty(pl.av@[j], pl.tys@[j], pl.ops@[j]);
        }
    }
    if !cells_add(pl, ea, m, i0, ga, 0, 0, Ghost(ids_tuple(iv, src[0])), Ghost(vs0)) {
        return (0, false, Ghost(Seq::empty()));
    }
    gc[0] = 1;
    let ghost mut gst: Seq<int> = seq![0int];
    proof {
        lemma_grp_first(*pl, iv, src, 0, ga@, 0);
        reveal(scan_ok);
        assert(scan_ok(*pl, iv, src, eh@, ex@, va@, 1, 0, gst, rq@, gc@, ga@, gd@));
    }
    let mut g: usize = 0;
    let mut first: usize = i0;
    let mut y: usize = 1;
    while y < m
        invariant
            hplan_wf(*pl),
            iv == ids@,
            ids_len_ok(ids@, n),
            src == sorder(eq@, va@, m as int),
            na == pl.na,
            1 <= y <= m,
            m < 0x1_0000_0000,
            m <= eq@.len(), m <= eh@.len(), m <= ex@.len(),
            pl.ev@.len() * m <= ea@.len(),
            va@.len() >= m,
            spre(*pl, iv, n, p, sh, xlo, m as int, eq@, eh@, ex@, ea@, va@),
            gst.len() == g + 1,
            rq@.len() == lr, gc@.len() == lc, ga@.len() == la, gd@.len() == ld,
            lr == old(rq)@.len(), lc == old(gc)@.len(), la == old(ga)@.len(), ld == old(gd)@.len(),
            m <= lr, m <= lc, m <= ld, m * na <= la, la <= usize::MAX,
            first == va@[gst[g as int]] as int,
            km@.len() == pl.keys@.len(),
            forall|i2: int, kp: int| 0 <= i2 < m && 0 <= kp < pl.keys@.len() ==> #[trigger] ew_ok(*pl, iv, eq@, kw@, km@, i2, kp),
            g < y,
            gc@[g as int] as int == y - gst[g as int],
            0 <= gd@[g as int] <= y,
            scan_ok(*pl, iv, src, eh@, ex@, va@, y as int, g as int, gst, rq@, gc@, ga@, gd@),
        decreases m - y,
    {
        let i = va[y] as usize;
        let ip = va[y - 1] as usize;
        proof {
            lemma_pos(*pl, iv, n, p, sh, xlo, m as int, eq@, eh@, ex@, ea@, va@, y as int);
            lemma_pos(*pl, iv, n, p, sh, xlo, m as int, eq@, eh@, ex@, ea@, va@, y - 1);
        }
        let h = eh[i];
        let hp = eh[ip];
        let ghost (r0, c0s, a0, d0, gst0) = (rq@, gc@, ga@, gd@, gst);
        proof {
            lemma_scan_cells(*pl, iv, src, eh@, ex@, va@, y as int, g as int, gst, rq@, gc@, ga@, gd@);
            assert(g * na + na <= m * na) by (nonlinear_arith) requires g < m, na >= 0;
            assert(0 <= g * na) by (nonlinear_arith) requires g >= 0, na >= 0;
            assert((g + 1) * na == g * na + na) by (nonlinear_arith);
        }
        if h != hp {
            if hp > h {
                return (0, false, Ghost(Seq::empty()));
            }
            let g1 = g + 1;
            if !open_group(pl, ea, m, i, eq, rq, gc, ga, gd, g1, Ghost(iv), Ghost(src), Ghost(y as int)) {
                return (0, false, Ghost(Seq::empty()));
            }
            proof {
                gst = gst0.push(y as int);
                lemma_scan_open(*pl, iv, src, eh@, ex@, va@, y as int, g as int, gst0, r0, c0s, a0, d0, gst, rq@, gc@, ga@, gd@);
            }
            g = g1;
            first = i;
        } else {
            if ex[ip] > ex[i] {
                return (0, false, Ghost(Seq::empty()));
            }
            proof {
                lemma_pos(*pl, iv, n, p, sh, xlo, m as int, eq@, eh@, ex@, ea@, va@, gst[g as int]);
            }
            if !key_eq_w(pl, ids, kw, km, first, i, Ghost(n), Ghost(eq@)) {
                return (0, false, Ghost(Seq::empty()));
            }
            let newx = ex[i] != ex[ip];
            let c0 = gc[g];
            let ghost vs2 = |j: int| gvals(*pl, iv, src, j, gst[g as int], y as int);
            if !cells_add(pl, ea, m, i, ga, g * na, c0, Ghost(ids_tuple(iv, src[y as int])), Ghost(vs2)) {
                return (0, false, Ghost(Seq::empty()));
            }
            gc[g] = c0 + 1;
            if newx {
                gd[g] = gd[g] + 1;
            }
            proof {
                assert(gd@ =~= d0.update(g as int, (d0[g as int] + if newx { 1int } else { 0int }) as i64));
                assert(gc@ =~= c0s.update(g as int, (c0s[g as int] + 1) as i64));
                lemma_ex_upto(*pl, iv, n, p, sh, xlo, m as int, eq@, eh@, ex@, ea@, va@, y as int);
                lemma_scan_same(*pl, iv, src, eh@, ex@, va@, y as int, g as int, gst, r0, c0s, a0, d0, rq@, gc@, ga@, gd@,
                    newx, xlo);
            }
        }
        y = y + 1;
    }
    let ng = g + 1;
    let ghost gfin = gst.push(m as int);
    proof {
        lemma_scan_done(*pl, iv, n, p, sh, xlo, m as int, eq@, eh@, ex@, ea@, va@, g as int, gst, rq@, gc@, ga@, gd@);
    }
    (ng, true, Ghost(gfin))
}

// =========================================================================================== the task

/// The buffers of one pass-2 worker (reused by its later rounds): the gathered entries, the sort arrays, and the
/// groups' representatives, counts, accumulators and distinct counts.
pub struct HBuf {
    pub eq: Vec<u32>,
    pub eh: Vec<u64>,
    pub ex: Vec<u64>,
    pub ea: Vec<i64>,
    pub ka: Vec<u32>,
    pub kb: Vec<u32>,
    pub va: Vec<u32>,
    pub vb: Vec<u32>,
    pub cnt: Vec<usize>,
    pub cur: Vec<usize>,
    pub rq: Vec<u32>,
    pub gc: Vec<i64>,
    pub ga: Vec<i128>,
    pub gd: Vec<i64>,
    pub kw: Vec<i64>,
    pub km: Vec<bool>,
}

pub open spec fn hbuf_ok(b: HBuf, cap: int, ne: int, na: int, nk: int) -> bool {
    &&& b.eq@.len() == cap && b.eh@.len() == cap && b.ex@.len() == cap && b.ea@.len() == ne * cap
    &&& b.ka@.len() == cap && b.kb@.len() == cap && b.va@.len() == cap && b.vb@.len() == cap
    &&& b.cnt@.len() == RADIX + 1 && b.cur@.len() == RADIX
    &&& b.rq@.len() == cap && b.gc@.len() == cap && b.gd@.len() == cap && b.ga@.len() == na * cap
    &&& b.kw@.len() == (3 * nk) * cap && b.km@.len() == nk
}

pub fn hbuf_new(cap: usize, ne: usize, na: usize, nk: usize) -> (b: HBuf)
    requires ne * cap <= usize::MAX, na * cap <= usize::MAX, nk < 0x100, (3 * nk) * cap <= usize::MAX,
    ensures hbuf_ok(b, cap as int, ne as int, na as int, nk as int),
{
    HBuf {
        eq: zv_u32(cap), eh: zv_u64(cap), ex: zv_u64(cap), ea: zv_i64(ne * cap),
        ka: zv_u32(cap), kb: zv_u32(cap), va: zv_u32(cap), vb: zv_u32(cap),
        cnt: vec![0usize; RADIX + 1], cur: vec![0usize; RADIX],
        rq: zv_u32(cap), gc: zv_i64(cap), ga: zv_i128(na * cap), gd: zv_i64(cap),
        kw: zv_i64((3 * nk) * cap), km: vec![false; nk],
    }
}

/// The groups of one partition (`ng` of them, in `buf`; the scan order and the group starts as ghosts).
pub struct HPart {
    pub ng: usize,
    pub buf: HBuf,
    pub ok: bool,
    pub gst: Ghost<Seq<int>>,
    pub src: Ghost<Seq<int>>,
}

/// The groups of partition `p` (`false`: a distinct range over `2^48`, a hash collision, or an order not reached).
#[verifier::spinoff_prover]
fn part_run(pl: &HPlan, ids: &Vec<Vec<u32>>, outs: &Vec<HChunk>, n: usize, p: usize, m: usize, np: usize, sh: u32,
    cap: usize, buf: &mut HBuf) -> (r: (usize, bool, Ghost<Seq<int>>))
    requires
        hplan_wf(*pl),
        ids_len_ok(ids@, n as int),
        n < 0x1_0000_0000,
        outs_ok(*pl, ids@, n as int, np as int, sh, outs@),
        p < np,
        m <= cap,
        m < 0x1_0000_0000,
        hbuf_ok(*old(buf), cap as int, pl.ev@.len() as int, pl.na as int, pl.keys@.len() as int),
    ensures
        hbuf_ok(*final(buf), cap as int, pl.ev@.len() as int, pl.na as int, pl.keys@.len() as int),
        r.1 ==> part_ok(*pl, ids@, n as int, p as int, sh, m as int, r.0 as int, sorder(final(buf).eq@, final(buf).va@, m as int),
            r.2@, final(buf).rq@, final(buf).gc@, final(buf).ga@, final(buf).gd@),
    no_unwind
{
    let ghost iv = ids@;
    let ne = pl.ev.len();
    let na = pl.na;
    if m == 0 {
        let ghost g0: Seq<int> = seq![0int];
        proof {
            let src = sorder(buf.eq@, buf.va@, 0);
            assert(src.len() == 0);
            assert(0 * pl.na == 0);
            assert(g0.len() == 1 && g0[0] == 0);
            assert(part_ok(*pl, ids@, n as int, p as int, sh, 0, 0, src, g0, buf.rq@, buf.gc@, buf.ga@, buf.gd@));
        }
        return (0, true, Ghost(g0));
    }
    let (xlo, xhi) = part_range(outs, p, Ghost(*pl), Ghost(iv), Ghost(n as int), np, Ghost(sh));
    if xhi < xlo {
        return (0, false, Ghost(Seq::empty()));
    }
    let span = (xhi as i128) - (xlo as i128);
    if span >= 0x1_0000_0000_0000 {
        return (0, false, Ghost(Seq::empty()));
    }
    let mut xb: u32 = 0;
    while xb < 48 && ((span as u64) >> xb) != 0
        invariant xb <= 48,
        decreases 48 - xb,
    {
        xb = xb + 1;
    }
    let _eal = buf.ea.len();
    proof {
        assert(ne * m <= ne * cap) by (nonlinear_arith) requires m <= cap, ne >= 0;
        assert(m * na <= na * cap) by (nonlinear_arith) requires m <= cap, na >= 0;
    }
    if !gather(outs, p, m, xlo, ne, Ghost(*pl), Ghost(iv), Ghost(n as int), np, Ghost(sh), &mut buf.eq, &mut buf.eh,
        &mut buf.ex, &mut buf.ea) {
        return (0, false, Ghost(Seq::empty()));
    }
    proof {
        lemma_eq_good(*pl, iv, n as int, p as int, sh, xlo as int, m as int, buf.eq@, buf.eh@, buf.ex@, buf.ea@);
        let nk = pl.keys@.len() as int;
        assert((3 * nk) * (m as int) <= (3 * nk) * (cap as int)) by (nonlinear_arith) requires 0 <= m <= cap, 0 <= nk;
    }
    if !entry_words(pl, ids, Ghost(n as int), m, &buf.eq, &mut buf.kw, &mut buf.km) {
        return (0, false, Ghost(Seq::empty()));
    }
    let mut y: usize = 0;
    while y < m
        invariant
            y <= m, m <= cap, buf.va@.len() == cap, m < 0x1_0000_0000,
            forall|y2: int| 0 <= y2 < y ==> #[trigger] buf.va@[y2] as int == y2,
        decreases m - y,
    {
        buf.va[y] = y as u32;
        y = y + 1;
    }
    proof {
        assert forall|i: int, j: int| 0 <= i < m && 0 <= j < m && i != j implies #[trigger] buf.va@[i] != #[trigger] buf.va@[j] by {
            assert(buf.va@[i] as int == i && buf.va@[j] as int == j);
        }
        assert forall|i: int| 0 <= i < m implies (#[trigger] buf.va@[i] as int) < m by {
            assert(buf.va@[i] as int == i);
        }
    }
    if !sort_by(&buf.ex, m, xb, &mut buf.ka, &mut buf.kb, &mut buf.va, &mut buf.vb, &mut buf.cnt, &mut buf.cur) {
        return (0, false, Ghost(Seq::empty()));
    }
    if !sort_by(&buf.eh, m, 55, &mut buf.ka, &mut buf.kb, &mut buf.va, &mut buf.vb, &mut buf.cnt, &mut buf.cur) {
        return (0, false, Ghost(Seq::empty()));
    }
    let _gal = buf.ga.len();
    scan(pl, ids, Ghost(n as int), m, Ghost(p as int), Ghost(sh), Ghost(xlo as int), &buf.eq, &buf.eh, &buf.ex, &buf.ea,
        &buf.va, &buf.kw, &buf.km, &mut buf.rq, &mut buf.gc, &mut buf.ga, &mut buf.gd)
}

// =========================================================================================== key words

/// Slot of key `kp` of group `g` (two words each).
pub open spec fn kslot(g: int, kp: int, nk: int) -> int {
    2 * (g * nk + kp)
}

/// The words of key `kp` of group `g` stand for its value on the group's representative.
pub open spec fn kw_ok(pl: HPlan, iv: Seq<Vec<u32>>, rq: Seq<u32>, kw: Seq<i64>, g: int, kp: int) -> bool {
    let s = kslot(g, kp, pl.keys@.len() as int);
    let hk = pl.keys@[kp];
    &&& 0 <= s && s + 1 < kw.len()
    &&& kenc(hk.col, ids_tuple(iv, rq[g] as int)[hk.k as int] as int, kw[s], kw[s + 1])
}

proof fn lemma_rq_good(pl: HPlan, iv: Seq<Vec<u32>>, n: int, p: int, sh: u32, m: int, ng: int, src: Seq<int>,
    gst: Seq<int>, rq: Seq<u32>, gc: Seq<i64>, ga: Seq<i128>, gd: Seq<i64>)
    requires part_ok(pl, iv, n, p, sh, m, ng, src, gst, rq, gc, ga, gd),
    ensures
        ng <= rq.len(),
        forall|g: int| 0 <= g < ng ==> (#[trigger] rq[g] as int) < n && tgood(pl, ids_tuple(iv, rq[g] as int)),
{
    assert forall|g: int| 0 <= g < ng implies (#[trigger] rq[g] as int) < n && tgood(pl, ids_tuple(iv, rq[g] as int)) by {
        assert(grp_ok(pl, iv, src, gst[g], gst[g + 1], rq[g] as int, gc[g] as int, ga, g * pl.na, gd[g] as int));
        reveal(grp_ok);
    }
}

pub proof fn lemma_kslot_lt(g2: int, kp2: int, g: int, kp: int, nk: int)
    requires 0 <= g2, 0 <= kp2 < nk, 0 <= kp < nk, g2 < g || (g2 == g && kp2 < kp),
    ensures kslot(g2, kp2, nk) + 1 < kslot(g, kp, nk),
{
    if g2 < g {
        assert(g2 * nk + nk <= g * nk) by (nonlinear_arith) requires g2 < g, 0 <= nk;
    }
}

proof fn lemma_eq_good(pl: HPlan, iv: Seq<Vec<u32>>, n: int, p: int, sh: u32, xlo: int, m: int, eq: Seq<u32>,
    eh: Seq<u64>, ex: Seq<u64>, ea: Seq<i64>)
    requires gath_ok(pl, iv, n, p, sh, xlo, m, eq, eh, ex, ea, m, n),
    ensures forall|i: int| 0 <= i < m ==> (#[trigger] eq[i] as int) < n && tgood(pl, ids_tuple(iv, eq[i] as int)),
{
    assert forall|i: int| 0 <= i < m implies (#[trigger] eq[i] as int) < n && tgood(pl, ids_tuple(iv, eq[i] as int)) by {
        assert(gent(pl, iv, n, p, sh, xlo, m, eq, eh, ex, ea, i));
        reveal(gent);
    }
}

pub proof fn lemma_kenc_same(c: TCol, n: int, i: int, j: int, w0: i64, w1: i64)
    requires kenc(c, i, w0, w1), kenc(c, j, w0, w1), tcol_wf(c, n), 0 <= i < n, 0 <= j < n,
    ensures tcol_value(c, i) == tcol_value(c, j),
{
    match c {
        TCol::Dk { codes, offs, bytes } => { crate::agent::storage_access::base_tables::lemma_dk_same(codes, offs@, bytes@, n, i, j); },
        TCol::Nul(_, _) => { assert(i == j); },
        TCol::N128(v, _) => { assert(i == j); },
        TCol::I32(v) => { assert(v@[i] == v@[j]); },
        TCol::N32(v, _) => { assert(v@[i] == v@[j]); },
        TCol::Date(v) => { assert(v@[i] == v@[j]); },
        _ => {},
    }
}

pub fn text_eq_w(c: &TCol, a1: i64, e1: i64, a2: i64, e2: i64) -> (r: bool)
    requires tcol_text(*c), crate::agent::aggregation::hash::stored_key_hashing::tcol_bok(*c), 0 <= a1 <= e1 <= tbytes(*c).len(), 0 <= a2 <= e2 <= tbytes(*c).len(),
    ensures r == (tbytes(*c).subrange(a1 as int, e1 as int) == tbytes(*c).subrange(a2 as int, e2 as int)),
    no_unwind
{
    match c {
        TCol::T64(_, b) => { bytes_eq(b, a1 as usize, e1 as usize, b, a2 as usize, e2 as usize) },
        TCol::T32(_, b) => { bytes_eq(b, a1 as usize, e1 as usize, b, a2 as usize, e2 as usize) },
        TCol::T64Z(_, b) => { bytes_eq(b, a1 as usize, e1 as usize, b, a2 as usize, e2 as usize) },
        TCol::Dict { codes, offs, bytes } => {
            bytes_eq(bytes, a1 as usize, e1 as usize, bytes, a2 as usize, e2 as usize)
        },
        _ => false,
    }
}

/// Slot of key `kp` of gathered entry `i` (three words each).
pub open spec fn eslot(i: int, kp: int, nk: int) -> int {
    3 * (i * nk + kp)
}

/// The words of key `kp` of gathered entry `i`: its row, and with mode `km[kp]` the words of its value.
pub open spec fn ew_ok(pl: HPlan, iv: Seq<Vec<u32>>, eq: Seq<u32>, kw: Seq<i64>, km: Seq<bool>, i: int, kp: int) -> bool {
    let s = eslot(i, kp, pl.keys@.len() as int);
    let hk = pl.keys@[kp];
    let x = ids_tuple(iv, eq[i] as int)[hk.k as int] as int;
    &&& 0 <= s && s + 2 < kw.len()
    &&& kw[s] as int == x
    &&& km[kp] ==> kenc(hk.col, x, kw[s + 1], kw[s + 2])
}

proof fn lemma_eslot_lt(g2: int, kp2: int, g: int, kp: int, nk: int)
    requires 0 <= g2, 0 <= kp2 < nk, 0 <= kp < nk, g2 < g || (g2 == g && kp2 < kp),
    ensures eslot(g2, kp2, nk) + 2 < eslot(g, kp, nk),
{
    if g2 < g {
        assert(g2 * nk + nk <= g * nk) by (nonlinear_arith) requires g2 < g, 0 <= nk;
    }
}

/// The words of the gathered entries `0 .. m`: per key its row, and its value's words when the rows of that key
/// rise along the entries (then read in column order; otherwise the scan compares rows and reads cells when they
/// differ). `false`: words beyond `i64`.
#[verifier::spinoff_prover]
fn entry_words(pl: &HPlan, ids: &Vec<Vec<u32>>, Ghost(n): Ghost<int>, m: usize, eq: &Vec<u32>, kw: &mut Vec<i64>,
    km: &mut Vec<bool>) -> (r: bool)
    requires
        hplan_wf(*pl),
        ids_len_ok(ids@, n),
        m <= eq@.len(),
        (3 * pl.keys@.len()) * m <= old(kw)@.len(),
        old(km)@.len() == pl.keys@.len(),
        forall|i: int| 0 <= i < m ==> (#[trigger] eq@[i] as int) < n && tgood(*pl, ids_tuple(ids@, eq@[i] as int)),
    ensures
        final(kw)@.len() == old(kw)@.len(),
        final(km)@.len() == old(km)@.len(),
        r ==> forall|i: int, kp: int| 0 <= i < m && 0 <= kp < pl.keys@.len() ==> #[trigger] ew_ok(*pl, ids@, eq@, final(kw)@, final(km)@, i, kp),
    no_unwind
{
    let ghost iv = ids@;
    let nk = pl.keys.len();
    let ghost kl = old(kw)@.len();
    let _kwl = kw.len();
    let nin = ids.len();
    // the modes: rows rising along the entries
    let mut kp0: usize = 0;
    while kp0 < nk
        invariant
            nk == pl.keys@.len(),
            kp0 <= nk,
            km@.len() == nk,
            nk == old(km)@.len(),
            ids@ == iv,
            nin == iv.len(),
            ids_len_ok(iv, n),
            m <= eq@.len(),
            forall|i: int| 0 <= i < m ==> (#[trigger] eq@[i] as int) < n,
        decreases nk - kp0,
    {
        let k = pl.keys[kp0].k;
        if k >= nin {
            return false;
        }
        let l = &ids[k];
        proof {
            assert(l@.len() == n);
        }
        let mut prev: u32 = 0;
        let mut mono = true;
        let mut i: usize = 0;
        while i < m && mono
            invariant
                i <= m,
                m <= eq@.len(),
                l@.len() == n,
                forall|i2: int| 0 <= i2 < m ==> (#[trigger] eq@[i2] as int) < n,
            decreases m - i,
        {
            let id = l[eq[i] as usize];
            if id < prev {
                mono = false;
            }
            prev = id;
            i = i + 1;
        }
        km[kp0] = mono;
        kp0 = kp0 + 1;
    }
    proof {
        reveal(hkeys_wf);
    }
    let mut s: usize = 0;
    let mut g: usize = 0;
    while g < m
        invariant
            hplan_wf(*pl),
            ids@ == iv,
            ids_len_ok(iv, n),
            nk == pl.keys@.len(),
            m <= eq@.len(),
            (3 * nk) * m <= kl,
            kw@.len() == kl,
            kl == old(kw)@.len(),
            kl <= usize::MAX,
            km@.len() == nk,
            nk == old(km)@.len(),
            g <= m,
            s == eslot(g as int, 0, nk as int),
            forall|g2: int| 0 <= g2 < m ==> (#[trigger] eq@[g2] as int) < n && tgood(*pl, ids_tuple(iv, eq@[g2] as int)),
            forall|g2: int, kp2: int| 0 <= g2 < g && 0 <= kp2 < nk ==> #[trigger] ew_ok(*pl, iv, eq@, kw@, km@, g2, kp2),
        decreases m - g,
    {
        let q = eq[g] as usize;
        let ghost t = ids_tuple(iv, q as int);
        proof {
            reveal(tgood);
            assert(tgood(*pl, t));
            assert(hkeys_in(pl.keys@, t));
        }
        let mut kp: usize = 0;
        while kp < nk
            invariant
                hplan_wf(*pl),
                ids@ == iv,
                ids_len_ok(iv, n),
                nk == pl.keys@.len(),
                (3 * nk) * m <= kl,
                kw@.len() == kl,
                kl == old(kw)@.len(),
                kl <= usize::MAX,
                km@.len() == nk,
                nk == old(km)@.len(),
                g < m,
                m <= eq@.len(),
                kp <= nk,
                (q as int) < n,
                q == eq@[g as int],
                t == ids_tuple(iv, q as int),
                t.len() == pl.nin,
                hkeys_in(pl.keys@, t),
                s == eslot(g as int, kp as int, nk as int),
                forall|g2: int, kp2: int| 0 <= g2 && 0 <= kp2 < nk && (g2 < g || (g2 == g && kp2 < kp)) ==>
                    #[trigger] ew_ok(*pl, iv, eq@, kw@, km@, g2, kp2),
            decreases nk - kp,
        {
            let hk = &pl.keys[kp];
            proof {
                reveal(hkeys_wf);
                assert(hkey_wf(pl.keys@[kp as int]));
                assert(pl.keys@[kp as int].k < pl.nin);
                assert(t[hk.k as int] == iv[hk.k as int]@[q as int]);
                crate::agent::aggregation::general_group_by::lemma_grid(g as int, kp as int, nk as int, m as int);
                assert((3 * nk) * m == 3 * (m * nk)) by (nonlinear_arith);
            }
            let id = ids[hk.k][q];
            let ghost k0 = kw@;
            kw[s] = id as i64;
            if km[kp] {
                let (w0, w1) = match kenc_exec(&hk.col, id as usize, hk.len) {
                    Some(w) => w,
                    None => { return false; },
                };
                kw[s + 1] = w0;
                kw[s + 2] = w1;
            }
            proof {
                assert forall|g2: int, kp2: int| 0 <= g2 && 0 <= kp2 < nk && (g2 < g || (g2 == g && kp2 < kp + 1)) implies
                    #[trigger] ew_ok(*pl, iv, eq@, kw@, km@, g2, kp2) by {
                    if g2 < g || kp2 < kp {
                        assert(ew_ok(*pl, iv, eq@, k0, km@, g2, kp2));
                        lemma_eslot_lt(g2, kp2, g as int, kp as int, nk as int);
                        let s2 = eslot(g2, kp2, nk as int);
                        assert(kw@[s2] == k0[s2]);
                        assert(kw@[s2 + 1] == k0[s2 + 1]);
                        assert(kw@[s2 + 2] == k0[s2 + 2]);
                    } else {
                        assert(g2 == g && kp2 == kp);
                    }
                }
            }
            s = s + 3;
            kp = kp + 1;
        }
        proof {
            crate::agent::aggregation::general_group_by::lemma_grid_succ(g as int, nk as int);
        }
        g = g + 1;
    }
    true
}

/// Gathered entries `i1` and `i2` have equal key rows: the same row, or (by mode) equal value words or equal text
/// bytes, or equal cells (`false` also for different integers in value mode).
#[verifier::spinoff_prover]
fn key_eq_w(pl: &HPlan, ids: &Vec<Vec<u32>>, kw: &Vec<i64>, km: &Vec<bool>, i1: usize, i2: usize, Ghost(n): Ghost<int>,
    Ghost(eq): Ghost<Seq<u32>>) -> (r: bool)
    requires
        hplan_wf(*pl),
        km@.len() == pl.keys@.len(),
        forall|kp: int| 0 <= kp < pl.keys@.len() ==> #[trigger] ew_ok(*pl, ids@, eq, kw@, km@, i1 as int, kp),
        forall|kp: int| 0 <= kp < pl.keys@.len() ==> #[trigger] ew_ok(*pl, ids@, eq, kw@, km@, i2 as int, kp),
        tgood(*pl, ids_tuple(ids@, eq[i1 as int] as int)),
        tgood(*pl, ids_tuple(ids@, eq[i2 as int] as int)),
    ensures
        r ==> hkrow(pl.keys@, ids_tuple(ids@, eq[i1 as int] as int)) == hkrow(pl.keys@, ids_tuple(ids@, eq[i2 as int] as int)),
    no_unwind
{
    let ghost iv = ids@;
    let ghost t1 = ids_tuple(iv, eq[i1 as int] as int);
    let ghost t2 = ids_tuple(iv, eq[i2 as int] as int);
    let nk = pl.keys.len();
    if nk == 0 {
        proof {
            assert(hkrow(pl.keys@, t1) =~= hkrow(pl.keys@, t2));
        }
        return true;
    }
    let _kwl = kw.len();
    proof {
        reveal(tgood);
        reveal(hkeys_wf);
        assert(ew_ok(*pl, iv, eq, kw@, km@, i1 as int, 0));
        assert(ew_ok(*pl, iv, eq, kw@, km@, i2 as int, 0));
    }
    let mut s1: usize = 3 * (i1 * nk);
    let mut s2: usize = 3 * (i2 * nk);
    let mut kp: usize = 0;
    while kp < nk
        invariant
            hplan_wf(*pl),
            nk == pl.keys@.len(),
            km@.len() == nk,
            kp <= nk,
            kw@.len() <= usize::MAX,
            s1 == eslot(i1 as int, kp as int, nk as int),
            s2 == eslot(i2 as int, kp as int, nk as int),
            forall|k2: int| 0 <= k2 < nk ==> #[trigger] ew_ok(*pl, iv, eq, kw@, km@, i1 as int, k2),
            forall|k2: int| 0 <= k2 < nk ==> #[trigger] ew_ok(*pl, iv, eq, kw@, km@, i2 as int, k2),
            hkeys_in(pl.keys@, t1),
            hkeys_in(pl.keys@, t2),
            t1 == ids_tuple(iv, eq[i1 as int] as int),
            t2 == ids_tuple(iv, eq[i2 as int] as int),
            forall|k2: int| 0 <= k2 < kp ==> hval(#[trigger] pl.keys@[k2], t1) == hval(pl.keys@[k2], t2),
        decreases nk - kp,
    {
        let hk = &pl.keys[kp];
        proof {
            reveal(hkeys_wf);
            assert(hkey_wf(pl.keys@[kp as int]));
            assert(ew_ok(*pl, iv, eq, kw@, km@, i1 as int, kp as int));
            assert(ew_ok(*pl, iv, eq, kw@, km@, i2 as int, kp as int));
        }
        let ghost x1 = t1[hk.k as int] as int;
        let ghost x2 = t2[hk.k as int] as int;
        let r1 = kw[s1];
        let r2 = kw[s2];
        if r1 != r2 {
            if km[kp] {
                let a1 = kw[s1 + 1];
                let e1 = kw[s1 + 2];
                let a2 = kw[s2 + 1];
                let e2 = kw[s2 + 2];
                if a1 == a2 && e1 == e2 {
                    proof {
                        lemma_kenc_same(hk.col, hk.len as int, x1, x2, a1, e1);
                    }
                } else {
                    match &hk.col {
                        TCol::N128(v, _) => {
                            if v[a1 as usize] != v[a2 as usize] {
                                return false;
                            }
                        },
                        TCol::I32(_) => { return false; },
                        TCol::I64(_) => { return false; },
                        TCol::N32(_, _) => { return false; },
                        TCol::N64(_, _) => { return false; },
                        TCol::Date(_) => { return false; },
                        TCol::Dk { .. } => { return false; },
                        TCol::Nul(_, _) => {
                            if !crate::agent::aggregation::hash::stored_key_hashing::cell_eq(&hk.col, r1 as usize, r2 as usize, hk.len) {
                                return false;
                            }
                        },
                        _ => {
                            if !text_eq_w(&hk.col, a1, e1, a2, e2) {
                                return false;
                            }
                        },
                    }
                }
            } else {
                if !crate::agent::aggregation::hash::stored_key_hashing::cell_eq(&hk.col, r1 as usize, r2 as usize, hk.len) {
                    return false;
                }
            }
        }
        proof {
            assert(hval(pl.keys@[kp as int], t1) == hval(pl.keys@[kp as int], t2));
        }
        s1 = s1 + 3;
        s2 = s2 + 3;
        kp = kp + 1;
    }
    proof {
        assert(hkrow(pl.keys@, t1) =~= hkrow(pl.keys@, t2));
    }
    true
}

/// The key words of the groups `0 .. ng` (`false`: words beyond `i64`).
#[verifier::spinoff_prover]
fn key_words(pl: &HPlan, ids: &Vec<Vec<u32>>, Ghost(n): Ghost<int>, ng: usize, rq: &Vec<u32>, kw: &mut Vec<i64>) -> (r: bool)
    requires
        hplan_wf(*pl),
        ids_len_ok(ids@, n),
        ng <= rq@.len(),
        (2 * pl.keys@.len()) * ng <= old(kw)@.len(),
        forall|g: int| 0 <= g < ng ==> (#[trigger] rq@[g] as int) < n && tgood(*pl, ids_tuple(ids@, rq@[g] as int)),
    ensures
        final(kw)@.len() == old(kw)@.len(),
        r ==> forall|g: int, kp: int| 0 <= g < ng && 0 <= kp < pl.keys@.len() ==> #[trigger] kw_ok(*pl, ids@, rq@, final(kw)@, g, kp),
    no_unwind
{
    let ghost iv = ids@;
    let nk = pl.keys.len();
    let ghost kl = old(kw)@.len();
    let _kwl = kw.len();
    proof {
        reveal(hkeys_wf);
    }
    let mut s: usize = 0;
    let mut g: usize = 0;
    while g < ng
        invariant
            hplan_wf(*pl),
            ids@ == iv,
            ids_len_ok(iv, n),
            nk == pl.keys@.len(),
            ng <= rq@.len(),
            (2 * nk) * ng <= kl,
            kw@.len() == kl,
            kl == old(kw)@.len(),
            kl <= usize::MAX,
            g <= ng,
            s == kslot(g as int, 0, nk as int),
            forall|g2: int| 0 <= g2 < ng ==> (#[trigger] rq@[g2] as int) < n && tgood(*pl, ids_tuple(iv, rq@[g2] as int)),
            forall|g2: int, kp2: int| 0 <= g2 < g && 0 <= kp2 < nk ==> #[trigger] kw_ok(*pl, iv, rq@, kw@, g2, kp2),
        decreases ng - g,
    {
        let q = rq[g] as usize;
        let ghost t = ids_tuple(iv, q as int);
        proof {
            reveal(tgood);
            assert(tgood(*pl, t));
            assert(hkeys_in(pl.keys@, t));
        }
        let mut kp: usize = 0;
        while kp < nk
            invariant
                hplan_wf(*pl),
                ids@ == iv,
                ids_len_ok(iv, n),
                nk == pl.keys@.len(),
                (2 * nk) * ng <= kl,
                kw@.len() == kl,
                kl == old(kw)@.len(),
                kl <= usize::MAX,
            kl <= usize::MAX,
                g < ng,
                kp <= nk,
                (q as int) < n,
                q == rq@[g as int],
                t == ids_tuple(iv, q as int),
                t.len() == pl.nin,
                hkeys_in(pl.keys@, t),
                s == kslot(g as int, kp as int, nk as int),
                forall|g2: int, kp2: int| 0 <= g2 && 0 <= kp2 < nk && (g2 < g || (g2 == g && kp2 < kp)) ==>
                    #[trigger] kw_ok(*pl, iv, rq@, kw@, g2, kp2),
            decreases nk - kp,
        {
            let hk = &pl.keys[kp];
            proof {
                reveal(hkeys_wf);
                assert(hkey_wf(pl.keys@[kp as int]));
                assert(pl.keys@[kp as int].k < pl.nin);
                assert(t[hk.k as int] == iv[hk.k as int]@[q as int]);
                crate::agent::aggregation::general_group_by::lemma_grid(g as int, kp as int, nk as int, ng as int);
                assert((2 * nk) * ng == 2 * (ng * nk)) by (nonlinear_arith);
            }
            let id = ids[hk.k][q] as usize;
            let (w0, w1) = match kenc_exec(&hk.col, id, hk.len) {
                Some(w) => w,
                None => { return false; },
            };
            let ghost k0 = kw@;
            kw[s] = w0;
            kw[s + 1] = w1;
            proof {
                assert forall|g2: int, kp2: int| 0 <= g2 && 0 <= kp2 < nk && (g2 < g || (g2 == g && kp2 < kp + 1)) implies
                    #[trigger] kw_ok(*pl, iv, rq@, kw@, g2, kp2) by {
                    if g2 < g || kp2 < kp {
                        assert(kw_ok(*pl, iv, rq@, k0, g2, kp2));
                        lemma_kslot_lt(g2, kp2, g as int, kp as int, nk as int);
                        let s2 = kslot(g2, kp2, nk as int);
                        assert(kw@[s2] == k0[s2]);
                        assert(kw@[s2 + 1] == k0[s2 + 1]);
                    } else {
                        assert(g2 == g && kp2 == kp);
                    }
                }
            }
            s = s + 2;
            kp = kp + 1;
        }
        proof {
            crate::agent::aggregation::general_group_by::lemma_grid_succ(g as int, nk as int);
        }
        g = g + 1;
    }
    true
}

/// One pass-2 task: partition `p` (`m` entries) with a worker's buffers.
pub struct HTask2 {
    pub plan: Arc<HPlan>,
    pub ids: Arc<Vec<Vec<u32>>>,
    pub outs: Arc<Vec<HChunk>>,
    pub n: usize,
    pub p: usize,
    pub m: usize,
    pub np: usize,
    pub sh: u32,
    pub cap: usize,
    pub buf: HBuf,
}

impl WorkerTask for HTask2 {
    type Output = HPart;

    open spec fn pre(&self) -> bool {
        &&& hplan_wf(*self.plan)
        &&& ids_len_ok((*self.ids)@, self.n as int)
        &&& self.n < 0x1_0000_0000
        &&& outs_ok(*self.plan, (*self.ids)@, self.n as int, self.np as int, self.sh, (*self.outs)@)
        &&& self.p < self.np
        &&& self.m <= self.cap
        &&& self.m < 0x1_0000_0000
        &&& hbuf_ok(self.buf, self.cap as int, self.plan.ev@.len() as int, self.plan.na as int, self.plan.keys@.len() as int)
    }

    open spec fn post(&self, out: HPart) -> bool {
        &&& hbuf_ok(out.buf, self.cap as int, self.plan.ev@.len() as int, self.plan.na as int, self.plan.keys@.len() as int)
        &&& out.ok ==> part_ok(*self.plan, (*self.ids)@, self.n as int, self.p as int, self.sh, self.m as int, out.ng as int,
                out.src@, out.gst@, out.buf.rq@, out.buf.gc@, out.buf.ga@, out.buf.gd@)
            && forall|g: int, kp: int| 0 <= g < out.ng && 0 <= kp < self.plan.keys@.len() ==>
                #[trigger] kw_ok(*self.plan, (*self.ids)@, out.buf.rq@, out.buf.kw@, g, kp)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.p as u64, self.p as u64)
    }

    fn run(self) -> (out: HPart) {
        let HTask2 { plan, ids, outs, n, p, m, np, sh, cap, buf } = self;
        let mut buf = buf;
        let pr: &HPlan = &*plan;
        let ir: &Vec<Vec<u32>> = &*ids;
        let orf: &Vec<HChunk> = &*outs;
        let (ng, ok, gst) = part_run(pr, ir, orf, n, p, m, np, sh, cap, &mut buf);
        if !ok {
            return HPart { ng, buf, ok: false, gst, src: Ghost(sorder(buf.eq@, buf.va@, m as int)) };
        }
        let ghost iv = (*ids)@;
        proof {
            lemma_rq_good(*pr, iv, n as int, p as int, sh, m as int, ng as int, sorder(buf.eq@, buf.va@, m as int), gst@,
                buf.rq@, buf.gc@, buf.ga@, buf.gd@);
            let nk = pr.keys@.len() as int;
            assert((2 * nk) * (ng as int) <= (3 * nk) * (cap as int)) by (nonlinear_arith) requires 0 <= ng <= cap, 0 <= nk;
        }
        let ok2 = key_words(pr, ir, Ghost(n as int), ng, &buf.rq, &mut buf.kw);
        HPart { ng, buf, ok: ok2, gst, src: Ghost(sorder(buf.eq@, buf.va@, m as int)) }
    }
}

} // verus!
