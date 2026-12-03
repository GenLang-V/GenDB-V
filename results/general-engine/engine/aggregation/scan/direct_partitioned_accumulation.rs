//! Direct phase 1 of the partitioned accumulation (`partitioned_accumulation`): each task writes the entry of every selected row
//! (row id, dense group, the summed arguments) straight into its partition's region of the task's buffer `B`
//! (partition `k` at `k * cap ..`, `ln[k]` entries), without the staging buffer `A` and its scatter pass: half the
//! memory touched per entry, one pass less. The regions are sized from the task's entry bound with slack; a
//! partition that fills its region stops the task (`DOVER`), and the caller then runs `partitioned_accumulation`'s staged phase 1.
//! Meaning: `rg_ok`: partition `k`'s rows of `s` (vstd `Seq::filter` by `pk(k)`) are the entries `k * cap ..
//! k * cap + ln[k]` (`partitioned_accumulation::ents`); one more selected row extends exactly its own partition's list
//! (`block_selection::lemma_filter_push`) and leaves every other region's entries in place, so a finished task's output
//! satisfies `partitioned_accumulation::p1g_ok`.
#![allow(unused_imports)]
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::work::put;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::filters::scan_kernels::{Kern, RPlan};
use crate::agent::filters::block_selection::{
    lemma_filter_push, sel_wf, fsel_rows, lemma_fsel_empty, select, lemma_fsel_split, lemma_fsel_props
};
use crate::agent::expressions::block_evaluation::{BW, padded, zeros_i64, zeros_u32};
use crate::agent::aggregation::dense::computed_key_group_by::{GPlan, gidx, good, plan_wf, DMAX_SPACE, al, asc};
use crate::agent::aggregation::general_group_by::{lemma_grid, lemma_grid_inj};
use crate::agent::aggregation::scan::fused_scan_aggregation::{hgood, plan_fast, fast_eval, blk_rows64, hing, ascale};
use crate::agent::aggregation::scan::partitioned_accumulation::{
    pk, ents, ent, lemma_ent_frame, PMAX_PARTS, PMAX_ALLOC, part_of, put_ent, p1g_ok, P1Out, PMAX_ENTRIES, PMIN_ALLOC
};
use vstd::arithmetic::power2::pow2;
use crate::agent::aggregation::dense::dense_group_by::cix;
use crate::agent::support::chunk_bounds::{chunk_lo, lemma_chunk};
use crate::agent::relations::tuple_lists::rt;

verus! {

/// Status of a direct task: done.
pub const DOK: u8 = 0;
/// Status of a direct task: a partition filled its region (the staged phase 1 may still succeed).
pub const DOVER: u8 = 1;
/// Status of a direct task: no fast evaluation or a row outside the plan (the staged phase 1 fails as well).
pub const DFAIL: u8 = 2;

/// Partition `k`'s rows of `s` are the entries `st[k] = k * cap ..` of `B`, `ln[k] <= cap` of them.
pub open spec fn rg_ok(p: GPlan, s: Seq<u32>, bx: Seq<u32>, bg: Seq<u32>, bv: Seq<i64>, st: Seq<usize>, ln: Seq<usize>,
    np: int, sh: nat, cap: int) -> bool {
    &&& hgood(p, s)
    &&& st.len() == np
    &&& ln.len() == np
    &&& forall|k: int| 0 <= k < np ==> #[trigger] st[k] as int == k * cap
    &&& forall|k: int| 0 <= k < np ==> #[trigger] ln[k] <= cap
    &&& forall|k: int| #![trigger pk(p, sh, k)] 0 <= k < np ==> ents(p, s.filter(pk(p, sh, k)), bx, bg, bv, st[k] as int)
            && ln[k] == s.filter(pk(p, sh, k)).len()
}

proof fn lemma_rg_empty(p: GPlan, bx: Seq<u32>, bg: Seq<u32>, bv: Seq<i64>, st: Seq<usize>, ln: Seq<usize>, np: int,
    sh: nat, cap: int)
    requires
        st.len() == np,
        ln.len() == np,
        cap >= 0,
        forall|k: int| 0 <= k < np ==> #[trigger] st[k] as int == k * cap,
        forall|k: int| 0 <= k < np ==> #[trigger] ln[k] == 0,
    ensures rg_ok(p, Seq::<u32>::empty(), bx, bg, bv, st, ln, np, sh, cap),
{
    assert forall|k: int| #![trigger pk(p, sh, k)] 0 <= k < np implies
        ents(p, Seq::<u32>::empty().filter(pk(p, sh, k)), bx, bg, bv, st[k] as int)
        && ln[k] == Seq::<u32>::empty().filter(pk(p, sh, k)).len() by {
        reveal(Seq::filter);
        assert(Seq::<u32>::empty().filter(pk(p, sh, k)) =~= Seq::<u32>::empty());
        assert(ln[k] == 0);
    }
}

proof fn lemma_rg_disjoint(k: int, i: int, kx: int, c: int, cap: int)
    requires 0 <= i < cap, 0 <= c < cap, k * cap + i == kx * cap + c, cap > 0,
    ensures k == kx && i == c,
{
    if k < kx {
        assert(k * cap + cap <= kx * cap) by (nonlinear_arith) requires k < kx, cap > 0;
    } else if k > kx {
        assert(kx * cap + cap <= k * cap) by (nonlinear_arith) requires kx < k, cap > 0;
    }
}

pub open spec fn frame_ok(p: GPlan, bx: Seq<u32>, bg: Seq<u32>, bv: Seq<i64>, bx2: Seq<u32>, bg2: Seq<u32>, bv2: Seq<i64>,
    e: int) -> bool {
    &&& bx2.len() == bx.len()
    &&& bg2.len() == bg.len()
    &&& bv2.len() == bv.len()
    &&& forall|e2: int| 0 <= e2 < bx.len() && e2 != e ==> #[trigger] bx2[e2] == bx[e2] && bg2[e2] == bg[e2]
            && forall|j: int| 0 <= j < p.na ==> #[trigger] bv2[cix(e2, j, p.na as int)] == bv[cix(e2, j, p.na as int)]
}

proof fn lemma_frame_ent(p: GPlan, x: u32, bx: Seq<u32>, bg: Seq<u32>, bv: Seq<i64>, bx2: Seq<u32>, bg2: Seq<u32>,
    bv2: Seq<i64>, e: int, e2: int)
    requires frame_ok(p, bx, bg, bv, bx2, bg2, bv2, e), ent(p, x, bx, bg, bv, e2), e2 != e,
    ensures ent(p, x, bx2, bg2, bv2, e2),
{
    assert(bx2[e2] == bx[e2] && bg2[e2] == bg[e2]);
    lemma_ent_frame(p, x, bx, bg, bv, bx2, bg2, bv2, e2);
}

#[verifier::spinoff_prover]
proof fn lemma_rg_one(p: GPlan, s: Seq<u32>, x: u32, kx: int, bx: Seq<u32>, bg: Seq<u32>, bv: Seq<i64>, bx2: Seq<u32>,
    bg2: Seq<u32>, bv2: Seq<i64>, st: Seq<usize>, ln: Seq<usize>, ln2: Seq<usize>, np: int, sh: nat, cap: int, e: int,
    k: int)
    requires
        rg_ok(p, s, bx, bg, bv, st, ln, np, sh, cap),
        0 <= kx < np,
        0 <= k < np,
        cap > 0,
        cap <= usize::MAX,
        gidx(p, rt(x)) / (pow2(sh) as int) == kx,
        ln[kx] < cap,
        e == kx * cap + ln[kx],
        ln2 == ln.update(kx, (ln[kx] + 1) as usize),
        ent(p, x, bx2, bg2, bv2, e),
        frame_ok(p, bx, bg, bv, bx2, bg2, bv2, e),
    ensures
        ents(p, s.push(x).filter(pk(p, sh, k)), bx2, bg2, bv2, st[k] as int),
        ln2[k] == s.push(x).filter(pk(p, sh, k)).len(),
{
    let f = pk(p, sh, k);
    lemma_filter_push(s, x, f);
    let l = s.filter(f);
    assert(ents(p, l, bx, bg, bv, st[k] as int) && ln[k] == l.len());
    assert(st[k] as int == k * cap);
    assert(ln[k] <= cap);
    assert forall|i: int| 0 <= i < l.len() implies #[trigger] ent(p, l[i], bx2, bg2, bv2, st[k] + i) by {
        assert(ent(p, l[i], bx, bg, bv, st[k] + i));
        if st[k] + i == e {
            lemma_rg_disjoint(k, i, kx, ln[kx] as int, cap);
            assert(false);
        }
        lemma_frame_ent(p, l[i], bx, bg, bv, bx2, bg2, bv2, e, st[k] + i);
    }
    if k == kx {
        assert(f(x));
        let l2 = l.push(x);
        assert(s.push(x).filter(f) == l2);
        assert(ln2[k] == ln[k] + 1);
        assert forall|i: int| 0 <= i < l2.len() implies #[trigger] ent(p, l2[i], bx2, bg2, bv2, st[k] + i) by {
            if i < l.len() {
                assert(l2[i] == l[i]);
            } else {
                assert(l2[i] == x);
                assert(st[k] + i == e);
            }
        }
    } else {
        assert(!f(x));
        assert(s.push(x).filter(f) == l);
        assert(ln2[k] == ln[k]);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_rg_push(p: GPlan, s: Seq<u32>, x: u32, kx: int, bx: Seq<u32>, bg: Seq<u32>, bv: Seq<i64>, bx2: Seq<u32>,
    bg2: Seq<u32>, bv2: Seq<i64>, st: Seq<usize>, ln: Seq<usize>, ln2: Seq<usize>, np: int, sh: nat, cap: int, e: int)
    requires
        rg_ok(p, s, bx, bg, bv, st, ln, np, sh, cap),
        0 <= kx < np,
        cap > 0,
        cap <= usize::MAX,
        gidx(p, rt(x)) / (pow2(sh) as int) == kx,
        ln[kx] < cap,
        e == kx * cap + ln[kx],
        ln2 == ln.update(kx, (ln[kx] + 1) as usize),
        ent(p, x, bx2, bg2, bv2, e),
        frame_ok(p, bx, bg, bv, bx2, bg2, bv2, e),
    ensures rg_ok(p, s.push(x), bx2, bg2, bv2, st, ln2, np, sh, cap),
{
    let s2 = s.push(x);
    assert forall|i: int| 0 <= i < s2.len() implies #[trigger] good(p, rt(s2[i])) by {
        if i < s.len() {
            assert(s2[i] == s[i]);
        } else {
            assert(s2[i] == x);
        }
    }
    assert forall|k: int| 0 <= k < np implies #[trigger] ln2[k] <= cap by {
        if k == kx {} else { assert(ln2[k] == ln[k]); }
    }
    assert forall|k: int| #![trigger pk(p, sh, k)] 0 <= k < np implies
        ents(p, s2.filter(pk(p, sh, k)), bx2, bg2, bv2, st[k] as int) && ln2[k] == s2.filter(pk(p, sh, k)).len() by {
        lemma_rg_one(p, s, x, kx, bx, bg, bv, bx2, bg2, bv2, st, ln, ln2, np, sh, cap, e, k);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_put_frame(p: GPlan, xa: Seq<u32>, ga: Seq<u32>, va: Seq<i64>, bx: Seq<u32>, bg: Seq<u32>, bv: Seq<i64>,
    e: int, alen: int)
    requires
        p.na < 0x1000,
        xa.len() == alen,
        ga.len() == alen,
        va.len() == alen * p.na,
        0 <= e < alen,
        bx == xa.update(e, bx[e]),
        bg == ga.update(e, bg[e]),
        bv.len() == va.len(),
        forall|y: int| 0 <= y < bv.len() && !(e * p.na <= y < e * p.na + p.na) ==> #[trigger] bv[y] == va[y],
    ensures frame_ok(p, xa, ga, va, bx, bg, bv, e),
{
    let na = p.na;
    assert forall|e2: int| 0 <= e2 < alen && e2 != e implies #[trigger] bx[e2] == xa[e2] && bg[e2] == ga[e2]
        && forall|j: int| 0 <= j < p.na ==> #[trigger] bv[cix(e2, j, p.na as int)] == va[cix(e2, j, p.na as int)] by {
        assert forall|j: int| 0 <= j < p.na implies #[trigger] bv[cix(e2, j, p.na as int)] == va[cix(e2, j, p.na as int)] by {
            lemma_grid(e2, j, na as int, alen);
            let y = cix(e2, j, na as int);
            if e * na <= y < e * na + na {
                lemma_grid_inj(e2, j, e, y - e * na, na as int);
            }
        }
    }
}

/// The pending selected rows `bl = wrap[0][0 .. f]` evaluated (fast path) and written to their partitions' regions.
#[verifier::spinoff_prover]
fn append_parts(p: &GPlan, wrap: &Vec<Vec<u32>>, sl: usize, f: usize, stk: &mut Vec<i128>, gix: &mut Vec<usize>,
    sw64: usize, bv64: &mut Vec<i64>, bx: &mut Vec<u32>, bg: &mut Vec<u32>, bv: &mut Vec<i64>, st: &Vec<usize>,
    ln: &mut Vec<usize>, np: usize, sh: usize, cap: usize, Ghost(cur): Ghost<Seq<u32>>, Ghost(bl): Ghost<Seq<u32>>)
    -> (r: u8)
    requires
        plan_wf(*p),
        plan_fast(*p, sw64 as int),
        old(bv64)@.len() == p.na * BW + sw64,
        wrap@.len() == 1,
        wrap@[0]@.len() == sl,
        f <= BW,
        f <= sl,
        bl == wrap@[0]@.subrange(0, f as int),
        forall|i: int| 0 <= i < f ==> #[trigger] bl[i] != NULL_ID,
        old(stk)@.len() == p.span * BW,
        old(gix)@.len() == BW,
        1 <= np <= PMAX_PARTS,
        sh < 32,
        cap > 0,
        np * cap <= old(bx)@.len(),
        old(bx)@.len() <= PMAX_ALLOC,
        old(bg)@.len() == old(bx)@.len(),
        old(bv)@.len() == old(bx)@.len() * p.na,
        rg_ok(*p, cur, old(bx)@, old(bg)@, old(bv)@, st@, old(ln)@, np as int, sh as nat, cap as int),
    ensures
        final(stk)@.len() == old(stk)@.len(),
        final(gix)@.len() == BW,
        final(bv64)@.len() == old(bv64)@.len(),
        final(bx)@.len() == old(bx)@.len(),
        final(bg)@.len() == old(bx)@.len(),
        final(bv)@.len() == old(bx)@.len() * p.na,
        final(ln)@.len() == np,
        r == DOK ==> rg_ok(*p, cur + bl, final(bx)@, final(bg)@, final(bv)@, st@, final(ln)@, np as int, sh as nat,
            cap as int),
    no_unwind
{
    if !fast_eval(p, wrap, sl, f, stk, gix, sw64, bv64, Ghost(bl)) {
        return DFAIL;
    }
    let na = p.na;
    let alen = bx.len();
    let mut i: usize = 0;
    proof {
        assert(cur + bl.take(0) =~= cur);
    }
    while i < f
        invariant
            plan_wf(*p),
            na == p.na,
            na < 0x1000,
            blk_rows64(*p, bl, gix@, bv64@),
            bv64@.len() >= p.na * BW,
            gix@.len() == BW,
            wrap@.len() == 1,
            wrap@[0]@.len() == sl,
            f <= BW,
            f <= sl,
            bl == wrap@[0]@.subrange(0, f as int),
            bl.len() == f,
            1 <= np <= PMAX_PARTS,
            sh < 32,
            cap > 0,
            np * cap <= alen,
            alen <= PMAX_ALLOC,
            i <= f,
            bx@.len() == alen,
            bg@.len() == alen,
            bv@.len() == alen * na,
            rg_ok(*p, cur + bl.take(i as int), bx@, bg@, bv@, st@, ln@, np as int, sh as nat, cap as int),
            ln@.len() == np,
            alen == old(bx)@.len(),
            stk@.len() == old(stk)@.len(),
            bv64@.len() == old(bv64)@.len(),
        decreases f - i,
    {
        let x = wrap[0][i];
        let g = gix[i];
        proof {
            assert(x == bl[i as int]);
            assert(g < p.space && hing(*p, g as int, bl[i as int]));
            assert(p.space <= DMAX_SPACE);
        }
        let k = part_of(g as u32, sh, Ghost(np as int));
        if k >= np {
            return DFAIL;
        }
        let c = ln[k];
        if c >= cap {
            return DOVER;
        }
        let s0 = st[k];
        proof {
            assert(s0 as int == k * cap);
            assert(k * cap + cap <= np * cap) by (nonlinear_arith) requires k < np, cap > 0;
        }
        let e = s0 + c;
        proof {
            assert((e + 1) * na <= alen * na) by (nonlinear_arith) requires e + 1 <= alen, 0 <= na;
            if na > 0 {
                assert(i + (na - 1) * BW < na * BW) by (nonlinear_arith) requires i < BW, na >= 1;
            }
        }
        let ghost xa = bx@;
        let ghost ga = bg@;
        let ghost va = bv@;
        let ghost la = ln@;
        put_ent(na, bx, bg, bv, e, x, g as u32, bv64, i, BW);
        put(ln, k, c + 1);
        proof {
            let ee = e as int;
            assert forall|j: int| 0 <= j < p.na && p.ops@[j] >= 2 implies
                #[trigger] bv@[cix(ee, j, p.na as int)] as int == al(*p, j, rt(x)) && asc(*p, j, rt(x)) == ascale(*p, j) by {
                assert(bv@[cix(ee, j, na as int)] == bv64@[i + j * BW]);
                assert(bv64@[j * BW + i] as int == al(*p, j, rt(bl[i as int])));
                assert(i + j * BW == j * BW + i);
            }
            assert(ent(*p, x, bx@, bg@, bv@, ee));
            lemma_put_frame(*p, xa, ga, va, bx@, bg@, bv@, ee, alen as int);
            assert(gidx(*p, rt(x)) == g as int);
            lemma_rg_push(*p, cur + bl.take(i as int), x, k as int, xa, ga, va, bx@, bg@, bv@, st@, la, ln@, np as int,
                sh as nat, cap as int, ee);
            assert(bl.take(i + 1) =~= bl.take(i as int).push(x));
            assert(cur + bl.take(i + 1) =~= (cur + bl.take(i as int)).push(x));
        }
        i = i + 1;
    }
    proof {
        assert(bl.take(f as int) =~= bl);
    }
    DOK
}

#[verifier::spinoff_prover]
#[verifier::loop_isolation(false)]
fn scan_parts(p: &GPlan, kn: &Option<Kern>, rp: &RPlan, n: usize, lo: usize, hi: usize, sel: &mut Vec<u32>,
    wrap: &mut Vec<Vec<u32>>, stk: &mut Vec<i128>, gix: &mut Vec<usize>, sw64: usize, bv64: &mut Vec<i64>,
    bx: &mut Vec<u32>, bg: &mut Vec<u32>, bv: &mut Vec<i64>, st: &Vec<usize>, ln: &mut Vec<usize>, np: usize, sh: usize,
    cap: usize) -> (r: u8)
    requires
        plan_wf(*p),
        plan_fast(*p, sw64 as int),
        old(bv64)@.len() == p.na * BW + sw64,
        sel_wf(*kn, *rp, n as nat),
        lo <= hi <= n,
        n < NULL_ID,
        old(sel)@.len() >= BW,
        old(wrap)@.len() == 1,
        old(wrap)@[0]@.len() == old(sel)@.len(),
        old(stk)@.len() == p.span * BW,
        old(gix)@.len() == BW,
        1 <= np <= PMAX_PARTS,
        sh < 32,
        cap > 0,
        np * cap <= old(bx)@.len(),
        old(bx)@.len() <= PMAX_ALLOC,
        old(bg)@.len() == old(bx)@.len(),
        old(bv)@.len() == old(bx)@.len() * p.na,
        rg_ok(*p, Seq::<u32>::empty(), old(bx)@, old(bg)@, old(bv)@, st@, old(ln)@, np as int, sh as nat, cap as int),
    ensures
        final(bx)@.len() == old(bx)@.len(),
        final(bg)@.len() == old(bx)@.len(),
        final(bv)@.len() == old(bx)@.len() * p.na,
        final(ln)@.len() == np,
        r == DOK ==> rg_ok(*p, fsel_rows(*kn, lo as int, hi as int), final(bx)@, final(bg)@, final(bv)@, st@, final(ln)@,
            np as int, sh as nat, cap as int),
    no_unwind
{
    let sl = sel.len();
    let alen = bx.len();
    let mut b: usize = lo;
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
            gix@.len() == BW,
            plan_fast(*p, sw64 as int),
            bv64@.len() == p.na * BW + sw64,
            1 <= np <= PMAX_PARTS,
            sh < 32,
            cap > 0,
            np * cap <= alen,
            alen <= PMAX_ALLOC,
            bx@.len() == alen,
            bg@.len() == alen,
            bv@.len() == alen * p.na,
            ln@.len() == np,
            rg_ok(*p, fsel_rows(*kn, lo as int, fb), bx@, bg@, bv@, st@, ln@, np as int, sh as nat, cap as int),
        decreases hi - b,
    {
        let e = if hi - b < BW { hi } else { b + BW };
        let c = select(kn, rp, n, b, e, sel);
        proof {
            lemma_fsel_split(*kn, fb, b as int, e as int);
            lemma_fsel_split(*kn, lo as int, fb, b as int);
        }
        if f + c > BW {
            let ghost cur = fsel_rows(*kn, lo as int, fb);
            let ghost bl = fsel_rows(*kn, fb, b as int);
            proof {
                lemma_fsel_props(*kn, fb, b as int);
                assert forall|i: int| 0 <= i < f implies #[trigger] bl[i] != NULL_ID by {
                    assert(bl[i] < b);
                }
            }
            let r = append_parts(p, wrap, sl, f, stk, gix, sw64, bv64, bx, bg, bv, st, ln, np, sh, cap, Ghost(cur),
                Ghost(bl));
            if r != DOK {
                return r;
            }
            f = 0;
            proof {
                assert(cur + bl == fsel_rows(*kn, lo as int, b as int));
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
        b = e;
    }
    let ghost cur = fsel_rows(*kn, lo as int, fb);
    let ghost bl = fsel_rows(*kn, fb, hi as int);
    proof {
        lemma_fsel_split(*kn, lo as int, fb, hi as int);
        lemma_fsel_props(*kn, fb, hi as int);
        assert forall|i: int| 0 <= i < f implies #[trigger] bl[i] != NULL_ID by {
            assert(bl[i] < hi);
        }
    }
    append_parts(p, wrap, sl, f, stk, gix, sw64, bv64, bx, bg, bv, st, ln, np, sh, cap, Ghost(cur), Ghost(bl))
}

/// One direct phase-1 task over rows `lo .. hi`.
pub struct P1DTask {
    pub plan: Arc<GPlan>,
    pub kn: Arc<Option<Kern>>,
    pub rp: Arc<RPlan>,
    pub n: usize,
    pub lo: usize,
    pub hi: usize,
    pub np: usize,
    pub sh: usize,
    pub cap: usize,
    pub sel: Vec<u32>,
    pub wrap: Vec<Vec<u32>>,
    pub stk: Vec<i128>,
    pub gix: Vec<usize>,
    pub sw64: usize,
    pub bv64: Vec<i64>,
    pub bx: Vec<u32>,
    pub bg: Vec<u32>,
    pub bv: Vec<i64>,
    pub st: Vec<usize>,
    pub ln: Vec<usize>,
}

/// A direct phase-1 output: `B` (ids, groups, values), the partitions' starts and lengths, the status.
pub type P1DOut = (Vec<u32>, Vec<u32>, Vec<i64>, Vec<usize>, Vec<usize>, u8);

impl WorkerTask for P1DTask {
    type Output = P1DOut;

    open spec fn pre(&self) -> bool {
        &&& plan_wf(*self.plan)
        &&& plan_fast(*self.plan, self.sw64 as int)
        &&& self.bv64@.len() == self.plan.na * BW + self.sw64
        &&& sel_wf(*self.kn, *self.rp, self.n as nat)
        &&& self.lo <= self.hi <= self.n
        &&& self.n < NULL_ID
        &&& 1 <= self.np <= PMAX_PARTS
        &&& self.sh < 32
        &&& self.cap > 0
        &&& self.sel@.len() >= BW
        &&& self.wrap@.len() == 1
        &&& self.wrap@[0]@.len() == self.sel@.len()
        &&& self.stk@.len() == self.plan.span * BW
        &&& self.gix@.len() == BW
        &&& self.np * self.cap <= self.bx@.len()
        &&& self.bx@.len() <= PMAX_ALLOC
        &&& self.bg@.len() == self.bx@.len()
        &&& self.bv@.len() == self.bx@.len() * self.plan.na
        &&& self.st@.len() == self.np
        &&& self.ln@.len() == self.np
        &&& forall|k: int| 0 <= k < self.np ==> #[trigger] self.st@[k] as int == k * self.cap
        &&& forall|k: int| 0 <= k < self.np ==> #[trigger] self.ln@[k] == 0
    }

    open spec fn post(&self, out: P1DOut) -> bool {
        out.5 == DOK ==> p1g_ok(*self.plan, fsel_rows(*self.kn, self.lo as int, self.hi as int), out.0@, out.1@, out.2@,
                out.3@, out.4@, self.np as int, self.sh as nat)
            && hgood(*self.plan, fsel_rows(*self.kn, self.lo as int, self.hi as int))
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: P1DOut) {
        let P1DTask { plan, kn, rp, n, lo, hi, np, sh, cap, sel, wrap, stk, gix, sw64, bv64, bx, bg, bv, st, ln } = self;
        let mut sel = sel;
        let mut wrap = wrap;
        let mut stk = stk;
        let mut gix = gix;
        let mut bv64 = bv64;
        let mut bx = bx;
        let mut bg = bg;
        let mut bv = bv;
        let mut ln = ln;
        let pr: &GPlan = &*plan;
        let kr: &Option<Kern> = &*kn;
        let rr: &RPlan = &*rp;
        proof {
            lemma_rg_empty(*pr, bx@, bg@, bv@, st@, ln@, np as int, sh as nat, cap as int);
        }
        let r = scan_parts(pr, kr, rr, n, lo, hi, &mut sel, &mut wrap, &mut stk, &mut gix, sw64, &mut bv64, &mut bx,
            &mut bg, &mut bv, &st, &mut ln, np, sh, cap);
        (bx, bg, bv, st, ln, r)
    }
}

/// Phase 1 of `partitioned_accumulation::run_part` through direct region writes: `(Some(outs), _)` every task's output for its rows;
/// `(None, false)`: not done here (a region filled up or no room), the staged phase 1 may run; `(None, true)`: a task
/// found no fast evaluation (the staged phase 1 would fail too).
#[verifier::spinoff_prover]
pub fn p1_direct(plan: &Arc<GPlan>, kn: &Arc<Option<Kern>>, rp: &Arc<RPlan>, n: usize, nt: usize, size: usize,
    np: usize, sh: usize, tcap: usize, sw: usize, ew: usize, sw64: usize, dispatch: &mut Dispatch,
    Ghost(ss): Ghost<Seq<Seq<u32>>>) -> (r: (Option<Vec<P1Out>>, bool))
    requires
        plan_wf(**plan),
        plan_fast(**plan, sw64 as int),
        sel_wf(**kn, **rp, n as nat),
        n < NULL_ID,
        1 <= nt <= MAX_WORKERS,
        size * nt <= n,
        1 <= np <= PMAX_PARTS,
        sh < 32,
        tcap <= PMAX_ENTRIES,
        plan.na < 0x1000,
        sw == plan.span * BW,
        ew == plan.na * BW + sw64,
        ss.len() == nt,
        forall|q: int| 0 <= q < nt ==> #[trigger] ss[q] == fsel_rows(**kn, chunk_lo(q, size as int, nt as int, n as int),
            chunk_lo(q + 1, size as int, nt as int, n as int)),
    ensures
        r.0 matches Some(outs) ==> outs@.len() == nt && forall|x: int| 0 <= x < nt ==> #[trigger] p1g_ok(**plan, ss[x],
            outs@[x].0@, outs@[x].1@, outs@[x].2@, outs@[x].3@, outs@[x].4@, np as int, sh as nat) && hgood(**plan, ss[x]),
{
    let p: &GPlan = &**plan;
    let ghost gp = *p;
    let kr0: &Option<Kern> = &**kn;
    let ghost gk = *kr0;
    let na = p.na;
    let mut tasks: Vec<P1DTask> = Vec::with_capacity(nt);
    let mut q: usize = 0;
    while q < nt
        invariant
            1 <= nt <= MAX_WORKERS,
            size * nt <= n,
            n < NULL_ID,
            q <= nt,
            **plan == gp,
            plan_wf(gp),
            **kn == gk,
            sel_wf(gk, **rp, n as nat),
            na == gp.na,
            na < 0x1000,
            sw == gp.span * BW,
            ew == gp.na * BW + sw64,
            plan_fast(gp, sw64 as int),
            1 <= np <= PMAX_PARTS,
            sh < 32,
            tcap <= PMAX_ENTRIES,
            tasks@.len() == q,
            forall|t: int| 0 <= t < q ==> (#[trigger] tasks@[t]).pre() && *tasks@[t].plan == gp && *tasks@[t].kn == gk
                && tasks@[t].np == np && tasks@[t].sh == sh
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
        // at most `lim` entries in all; each region holds 3/2 of an even share, at least one block more, and the
        // buffer at least PMIN_ALLOC entries (fresh zero pages: only the entries written are touched)
        let lim = if hi - lo < tcap { hi - lo } else { tcap };
        let mut cap = lim / 2 * 3 / np + 0x1000;
        if cap > lim + 1 {
            cap = lim + 1;
        }
        if cap < PMIN_ALLOC / np + 1 {
            cap = PMIN_ALLOC / np + 1;
        }
        if cap == 0 || cap > 0x400_1001 {
            return (None, false);
        }
        let tot = match np.checked_mul(cap) {
            Some(v) => v,
            None => { return (None, false); },
        };
        if tot > PMAX_ALLOC {
            return (None, false);
        }
        let cna = match tot.checked_mul(na) {
            Some(v) => v,
            None => { return (None, false); },
        };
        let sel: Vec<u32> = padded(BW, 0u32);
        let mut wrap: Vec<Vec<u32>> = Vec::with_capacity(8);
        wrap.push(padded(BW, 0u32));
        let stk: Vec<i128> = padded(sw, 0i128);
        let gix: Vec<usize> = padded(BW, 0usize);
        let bv64: Vec<i64> = padded(ew, 0i64);
        let bx: Vec<u32> = zeros_u32(tot);
        let bg: Vec<u32> = zeros_u32(tot);
        let bv: Vec<i64> = zeros_i64(cna);
        let mut st: Vec<usize> = Vec::with_capacity(np + 8);
        let mut k: usize = 0;
        while k < np
            invariant
                k <= np,
                np * cap == tot,
                st@.len() == k,
                forall|k2: int| 0 <= k2 < k ==> #[trigger] st@[k2] as int == k2 * cap,
            decreases np - k,
        {
            proof {
                assert(k * cap <= np * cap) by (nonlinear_arith) requires k <= np;
            }
            st.push(k * cap);
            k = k + 1;
        }
        let ln: Vec<usize> = padded(np, 0usize);
        tasks.push(P1DTask { plan: plan.clone(), kn: kn.clone(), rp: rp.clone(), n, lo, hi, np, sh, cap, sel, wrap, stk,
            gix, sw64, bv64, bx, bg, bv, st, ln });
        q = q + 1;
    }
    let ghost ts = tasks@;
    let outs: Vec<P1DOut> = if nt == 1 {
        let t0 = tasks.pop().unwrap();
        proof {
            assert(t0 == ts[0]);
        }
        let o0 = t0.run();
        let mut v: Vec<P1DOut> = Vec::with_capacity(1);
        v.push(o0);
        v
    } else {
        match fork_join(dispatch, tasks) {
            Ok(o) => o,
            Err(_) => { return (None, true); },
        }
    };
    // every task done, else the status of the first that is not
    let mut t: usize = 0;
    while t < nt
        invariant
            t <= nt,
            outs@.len() == nt,
            forall|x: int| 0 <= x < t ==> (#[trigger] outs@[x]).5 == DOK,
        decreases nt - t,
    {
        let st = outs[t].5;
        if st != DOK {
            return (None, st == DFAIL);
        }
        t = t + 1;
    }
    // the outputs, moved into the shared output type
    let mut res: Vec<P1Out> = Vec::with_capacity(nt);
    let mut rest: Vec<P1DOut> = outs;
    let ghost so = outs@;
    while rest.len() > 0
        invariant
            res@.len() + rest@.len() == nt,
            so.len() == nt,
            rest@ == so.subrange(res@.len() as int, nt as int),
            forall|x: int| 0 <= x < nt ==> (#[trigger] so[x]).5 == DOK,
            forall|x: int| 0 <= x < res@.len() ==> (#[trigger] res@[x]).0@ == so[x].0@ && res@[x].1@ == so[x].1@
                && res@[x].2@ == so[x].2@ && res@[x].3@ == so[x].3@ && res@[x].4@ == so[x].4@,
        decreases rest@.len(),
    {
        let o = rest.remove(0);
        proof {
            assert(o == so[res@.len() as int]);
            assert(rest@ =~= so.subrange(res@.len() as int + 1, nt as int));
        }
        let (bx, bg, bv, st, ln, _r) = o;
        res.push((bx, bg, bv, st, ln, true));
    }
    proof {
        assert forall|x: int| 0 <= x < nt implies #[trigger] p1g_ok(gp, ss[x], res@[x].0@, res@[x].1@, res@[x].2@,
            res@[x].3@, res@[x].4@, np as int, sh as nat) && hgood(gp, ss[x]) by {
            assert(ts[x].post(so[x]));
            assert(so[x].5 == DOK);
        }
        assert(res@.len() == nt);
        assert(gp == **plan);
        assert(forall|x: int| 0 <= x < nt ==> #[trigger] p1g_ok(**plan, ss[x], res@[x].0@, res@[x].1@, res@[x].2@,
            res@[x].3@, res@[x].4@, np as int, sh as nat) && hgood(**plan, ss[x]));
    }
    (Some(res), false)
}

} // verus!
