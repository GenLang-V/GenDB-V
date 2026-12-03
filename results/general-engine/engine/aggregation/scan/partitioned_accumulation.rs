//! Partitioned accumulation of the fused scan (`fused_scan_aggregation`) for many dense groups (fast path only: every aggregate's
//! argument evaluates in `i64` at its constant scale).
//!
//! With a large group space, task-local dense arrays cost a cache miss per row and accumulator array, and their merge
//! is serial. Instead the groups are cut into `np` partitions of `2^sh` consecutive dense indexes:
//! - phase 1 (one task per contiguous row range): select and evaluate as `fused_scan_aggregation` does, append one entry per selected
//!   row (row id, dense group, the summed arguments) to a task buffer `A`, count the entries per partition, then copy
//!   them partition by partition to a second task buffer `B` (`off[k] .. off[k + 1]` holds partition `k`);
//! - phase 2 (one task per partition): accumulate the partition's entries of every phase-1 task, in task order, into
//!   dense arrays covering only the partition's groups (cache-resident);
//! - the calling thread copies the partitions' arrays into the full arrays `fused_scan_aggregation` builds its rows from.
//!
//! Meaning: partition `k`'s entries of the task over rows `[lo, hi)` are the task's selected rows
//! (`block_selection::fsel_rows`) filtered by `pk(k)` (vstd `Seq::filter`); the entries of all tasks in task order are the
//! whole selection filtered by `pk(k)` (`lemma_catf`), and a group's accumulators over the rows of its partition are
//! its accumulators over the whole selection (`lemma_hpart`), so the result satisfies `fused_scan_aggregation::hacc_ok`.
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::work::{filled, put};
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::support::checked_arithmetic::add_ck;
use crate::agent::filters::scan_kernels::{Kern, RPlan};
use crate::agent::filters::block_selection::{
    lemma_filter_all, fsel_rows, lemma_fsel_empty, lemma_fsel_split, sel_wf, select, lemma_fsel_props,
    lemma_filter_push
};
use crate::agent::expressions::block_evaluation::{BW, padded, zeros_i64, zeros_u32};
use crate::agent::aggregation::dense::computed_key_group_by::{GPlan, gidx, good, al, asc, plan_wf, DMAX_SPACE, aadd};
use crate::agent::relations::tuple_lists::rt;
use crate::agent::aggregation::general_group_by::{lemma_grid, lemma_grid_inj};
use crate::agent::aggregation::scan::fused_scan_aggregation::{
    ascale, hcnt, hing, hsum, hmsc, lemma_hpush, plan_fast, fast_eval, blk_rows64, hgood, lemma_hmsc_nonneg, hacc_ok,
    fast_span, zeros_i128
};
use vstd::arithmetic::power2::{pow2, lemma_pow2_pos};
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_div_pos_is_pos};
use vstd::bits::lemma_u32_shr_is_div;
use crate::agent::aggregation::dense::dense_group_by::cix;
use crate::agent::support::chunk_bounds::{chunk_lo, lemma_chunk};
use crate::agent::filters::single_table_filter::FCHUNK;
use crate::agent::expressions::bounded_block_evaluation::MAX_SPAN;

verus! {

/// Smallest group space for the partitioned path.
pub const PMIN_SPACE: usize = 0x1_0000;
/// Largest number of buffered entries of all phase-1 tasks together.
pub const PMAX_ENTRIES: usize = 0x400_0000;
/// Smallest entry count of a phase-1 buffer allocation: its arrays exceed the allocator's largest heap chunk, so they
/// are fresh zero pages mapped on first touch (only the entries written cost memory).
pub const PMIN_ALLOC: usize = 0x90_0000;
/// Largest entry count of a phase-1 buffer allocation.
pub const PMAX_ALLOC: usize = 0x800_0000;
pub const PMAX_PARTS: usize = 64;

// =========================================================================================== meaning

/// Row `x`'s dense group lies in partition `k` (groups `k * 2^sh .. (k + 1) * 2^sh`).
pub open spec fn pk(p: GPlan, sh: nat, k: int) -> spec_fn(u32) -> bool {
    |x: u32| gidx(p, rt(x)) / (pow2(sh) as int) == k
}

/// Entry `e` of the buffers `(xs, gs, vs)` is row `x`: its id, its dense group, and per summed aggregate its value
/// (at the aggregate's constant scale).
pub open spec fn ent(p: GPlan, x: u32, xs: Seq<u32>, gs: Seq<u32>, vs: Seq<i64>, e: int) -> bool {
    &&& 0 <= e < xs.len()
    &&& e < gs.len()
    &&& (e + 1) * p.na <= vs.len()
    &&& xs[e] == x
    &&& good(p, rt(x))
    &&& gs[e] as int == gidx(p, rt(x))
    &&& forall|j: int| 0 <= j < p.na && p.ops@[j] >= 2 ==>
            #[trigger] vs[cix(e, j, p.na as int)] as int == al(p, j, rt(x)) && asc(p, j, rt(x)) == ascale(p, j)
}

pub open spec fn ents(p: GPlan, s: Seq<u32>, xs: Seq<u32>, gs: Seq<u32>, vs: Seq<i64>, a: int) -> bool {
    forall|i: int| 0 <= i < s.len() ==> #[trigger] ent(p, s[i], xs, gs, vs, a + i)
}

/// A phase-1 output for the rows `s`: partition `k`'s rows in order at `off[k] .. off[k + 1]`.
pub open spec fn p1_ok(p: GPlan, s: Seq<u32>, bx: Seq<u32>, bg: Seq<u32>, bv: Seq<i64>, off: Seq<usize>, np: int,
    sh: nat) -> bool {
    &&& off.len() == np + 1
    &&& forall|k: int| 0 <= k < np ==> (#[trigger] off[k]) <= off[k + 1]
    &&& forall|k: int| #![trigger pk(p, sh, k)] 0 <= k < np ==> ents(p, s.filter(pk(p, sh, k)), bx, bg, bv, off[k] as int)
            && off[k + 1] - off[k] == s.filter(pk(p, sh, k)).len()
}

/// A phase-1 output for the rows `s` in any layout: partition `k`'s rows in order at `st[k] .. st[k] + ln[k]`.
pub open spec fn p1g_ok(p: GPlan, s: Seq<u32>, bx: Seq<u32>, bg: Seq<u32>, bv: Seq<i64>, st: Seq<usize>, ln: Seq<usize>,
    np: int, sh: nat) -> bool {
    &&& st.len() >= np
    &&& ln.len() == np
    &&& forall|k: int| #![trigger pk(p, sh, k)] 0 <= k < np ==> ents(p, s.filter(pk(p, sh, k)), bx, bg, bv, st[k] as int)
            && ln[k] == s.filter(pk(p, sh, k)).len()
}

pub open spec fn catf(ss: Seq<Seq<u32>>, f: spec_fn(u32) -> bool, t: int) -> Seq<u32>
    decreases t,
{
    if t <= 0 { Seq::empty() } else { catf(ss, f, t - 1) + ss[t - 1].filter(f) }
}

/// The accumulators of the rows `s` for the groups `base .. base + len`.
pub open spec fn seg_ok(p: GPlan, s: Seq<u32>, base: int, len: int, cnt: Seq<i64>, rep: Seq<u32>, sum: Seq<i128>,
    msc: Seq<u32>) -> bool {
    &&& cnt.len() == len
    &&& rep.len() == len
    &&& sum.len() == len * p.na
    &&& msc.len() == len * p.na
    &&& forall|g: int| 0 <= g < len ==> #[trigger] cnt[g] as int == hcnt(p, s, base + g)
    &&& forall|g: int| 0 <= g < len && cnt[g] > 0 ==> s.contains(#[trigger] rep[g]) && hing(p, base + g, rep[g])
    &&& forall|g: int, j: int| #![trigger sum[cix(g, j, p.na as int)]] #![trigger msc[cix(g, j, p.na as int)]]
            0 <= g < len && 0 <= j < p.na ==>
            sum[cix(g, j, p.na as int)] as int == hsum(p, s, base + g, j)
            && msc[cix(g, j, p.na as int)] as int == hmsc(p, s, base + g, j)
}

// =========================================================================================== laws

pub proof fn lemma_hpart(p: GPlan, s: Seq<u32>, sh: nat, k: int, g: int, j: int)
    requires g / (pow2(sh) as int) == k,
    ensures
        hcnt(p, s.filter(pk(p, sh, k)), g) == hcnt(p, s, g),
        hsum(p, s.filter(pk(p, sh, k)), g, j) == hsum(p, s, g, j),
        hmsc(p, s.filter(pk(p, sh, k)), g, j) == hmsc(p, s, g, j),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let d = s.drop_last();
        let x = s.last();
        lemma_hpart(p, d, sh, k, g, j);
        assert(s.drop_last() == d);
        if pk(p, sh, k)(x) {
            assert(s.filter(pk(p, sh, k)) == d.filter(pk(p, sh, k)).push(x));
            lemma_hpush(p, d.filter(pk(p, sh, k)), x, g, j);
        } else {
            assert(s.filter(pk(p, sh, k)) == d.filter(pk(p, sh, k)));
            assert(!hing(p, g, x));
        }
    }
}

pub proof fn lemma_filter_contains(s: Seq<u32>, f: spec_fn(u32) -> bool, x: u32)
    requires s.filter(f).contains(x),
    ensures s.contains(x),
{
    let inl = |y: u32| s.contains(y);
    assert forall|i: int| 0 <= i < s.len() implies #[trigger] inl(s[i]) by {
        assert(s.contains(s[i]));
    }
    lemma_filter_all(s, f, inl);
    let i = choose|i: int| 0 <= i < s.filter(f).len() && s.filter(f)[i] == x;
    assert(inl(s.filter(f)[i]));
}

pub proof fn lemma_catf(kn: Option<Kern>, ss: Seq<Seq<u32>>, f: spec_fn(u32) -> bool, size: int, nt: int, n: int, t: int)
    requires
        0 <= t <= nt,
        1 <= nt,
        ss.len() == nt,
        0 <= size,
        size * nt <= n,
        forall|q: int| 0 <= q < nt ==> #[trigger] ss[q] == fsel_rows(kn, chunk_lo(q, size, nt, n), chunk_lo(q + 1, size, nt, n)),
    ensures catf(ss, f, t) == fsel_rows(kn, 0, chunk_lo(t, size, nt, n)).filter(f),
    decreases t,
{
    if t == 0 {
        lemma_chunk(0, size, nt, n);
        assert(0 * size == 0);
        assert(chunk_lo(0, size, nt, n) == 0);
        lemma_fsel_empty(kn, 0);
        reveal(Seq::filter);
        assert(Seq::<u32>::empty().filter(f) =~= Seq::<u32>::empty());
        assert(catf(ss, f, 0) == Seq::<u32>::empty());
    } else {
        lemma_catf(kn, ss, f, size, nt, n, t - 1);
        lemma_chunk(t - 1, size, nt, n);
        let a = chunk_lo(t - 1, size, nt, n);
        let b = chunk_lo(t, size, nt, n);
        lemma_fsel_split(kn, 0, a, b);
        Seq::filter_distributes_over_add(fsel_rows(kn, 0, a), fsel_rows(kn, a, b), f);
    }
}

pub proof fn lemma_ent_frame(p: GPlan, x: u32, xs: Seq<u32>, gs: Seq<u32>, vs: Seq<i64>, xs2: Seq<u32>, gs2: Seq<u32>,
    vs2: Seq<i64>, e: int)
    requires
        ent(p, x, xs, gs, vs, e),
        xs2.len() == xs.len(),
        gs2.len() == gs.len(),
        vs2.len() == vs.len(),
        xs2[e] == xs[e],
        gs2[e] == gs[e],
        forall|j: int| 0 <= j < p.na ==> #[trigger] vs2[cix(e, j, p.na as int)] == vs[cix(e, j, p.na as int)],
    ensures ent(p, x, xs2, gs2, vs2, e),
{
}

// =========================================================================================== entry writes

/// Entry `e` set to row `x` of group `g` with the values `src[sb + j * ss]` (`j < na`).
pub fn put_ent(na: usize, xs: &mut Vec<u32>, gs: &mut Vec<u32>, vs: &mut Vec<i64>, e: usize, x: u32, g: u32,
    src: &Vec<i64>, sb: usize, ss: usize)
    requires
        e < old(xs)@.len(),
        e < old(gs)@.len(),
        (e + 1) * na <= old(vs)@.len(),
        na < 0x1000,
        ss <= BW,
        na == 0 || sb + (na - 1) * ss < src@.len(),
    ensures
        final(xs)@ == old(xs)@.update(e as int, x),
        final(gs)@ == old(gs)@.update(e as int, g),
        final(vs)@.len() == old(vs)@.len(),
        forall|j: int| 0 <= j < na ==> #[trigger] final(vs)@[cix(e as int, j, na as int)] == src@[sb + j * ss],
        forall|y: int| 0 <= y < final(vs)@.len() && !(e * na <= y < e * na + na) ==> #[trigger] final(vs)@[y] == old(vs)@[y],
    no_unwind
{
    let _vl = vs.len();
    let _sl = src.len();
    put(xs, e, x);
    put(gs, e, g);
    proof {
        assert(e * na + na == (e + 1) * na) by (nonlinear_arith);
        assert(e * na <= old(vs)@.len());
    }
    let base = e * na;
    let mut j: usize = 0;
    let ghost v0 = vs@;
    while j < na
        invariant
            j <= na,
            na < 0x1000,
            ss <= BW,
            base == e * na,
            base + na <= vs@.len(),
            vs@.len() == v0.len(),
            na == 0 || sb + (na - 1) * ss < src@.len(),
            src@.len() == _sl,
            v0.len() == _vl,
            forall|q: int| 0 <= q < j ==> #[trigger] vs@[cix(e as int, q, na as int)] == src@[sb + q * ss],
            forall|y: int| 0 <= y < vs@.len() && !(base <= y < base + j) ==> #[trigger] vs@[y] == v0[y],
        decreases na - j,
    {
        proof {
            assert(j * ss <= (na - 1) * ss) by (nonlinear_arith) requires j <= na - 1, 0 <= ss;
            assert(sb + j * ss < src@.len());
            assert(base + j < vs@.len());
            assert(cix(e as int, j as int, na as int) == base + j);
        }
        let v = src[sb + j * ss];
        put(vs, base + j, v);
        j = j + 1;
    }
}

// =========================================================================================== phase 1

/// The pending selected rows `bl = wrap[0][0 .. f]` evaluated (fast path) and appended as entries `m .. m + f`
/// (`false`: no fast evaluation, or no room below `cap`).
#[verifier::spinoff_prover]
fn append_ents(p: &GPlan, wrap: &Vec<Vec<u32>>, sl: usize, f: usize, stk: &mut Vec<i128>, gix: &mut Vec<usize>,
    sw64: usize, bv64: &mut Vec<i64>, ax: &mut Vec<u32>, ag: &mut Vec<u32>, av: &mut Vec<i64>, m: usize,
    cap: usize, Ghost(cur): Ghost<Seq<u32>>, Ghost(bl): Ghost<Seq<u32>>) -> (ok: bool)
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
        cur.len() == m,
        m <= cap,
        cap <= old(ax)@.len(),
        old(ax)@.len() <= PMAX_ALLOC,
        old(ag)@.len() == old(ax)@.len(),
        old(av)@.len() == old(ax)@.len() * p.na,
        ents(*p, cur, old(ax)@, old(ag)@, old(av)@, 0),
    ensures
        final(stk)@.len() == old(stk)@.len(),
        final(gix)@.len() == BW,
        final(bv64)@.len() == old(bv64)@.len(),
        final(ax)@.len() == old(ax)@.len(),
        final(ag)@.len() == old(ax)@.len(),
        final(av)@.len() == old(ax)@.len() * p.na,
        ok ==> m + f <= cap && ents(*p, cur + bl, final(ax)@, final(ag)@, final(av)@, 0),
    no_unwind
{
    if m + f > cap {
        return false;
    }
    if !fast_eval(p, wrap, sl, f, stk, gix, sw64, bv64, Ghost(bl)) {
        return false;
    }
    let na = p.na;
    let alen = ax.len();
    let ghost x0 = ax@;
    let ghost g0 = ag@;
    let ghost v0 = av@;
    let mut i: usize = 0;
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
            m + f <= cap,
            cap <= alen,
            alen <= PMAX_ALLOC,
            i <= f,
            ax@.len() == alen,
            ag@.len() == alen,
            av@.len() == alen * na,
            cur.len() == m,
            ents(*p, cur, ax@, ag@, av@, 0),
            ents(*p, bl.take(i as int), ax@, ag@, av@, m as int),
        decreases f - i,
    {
        let x = wrap[0][i];
        let g = gix[i];
        proof {
            assert(x == bl[i as int]);
            assert(g < p.space && hing(*p, g as int, bl[i as int]));
            assert(p.space <= DMAX_SPACE);
            assert((m + i + 1) * na <= alen * na) by (nonlinear_arith) requires m + i + 1 <= alen, 0 <= na;
            if na > 0 {
                assert(i + (na - 1) * BW < na * BW) by (nonlinear_arith) requires i < BW, na >= 1;
            }
        }
        let ghost xa = ax@;
        let ghost ga = ag@;
        let ghost va = av@;
        put_ent(na, ax, ag, av, m + i, x, g as u32, bv64, i, BW);
        proof {
            let e = (m + i) as int;
            // the new entry
            assert forall|j: int| 0 <= j < p.na && p.ops@[j] >= 2 implies
                #[trigger] av@[cix(e, j, p.na as int)] as int == al(*p, j, rt(x)) && asc(*p, j, rt(x)) == ascale(*p, j) by {
                assert(av@[cix(e, j, na as int)] == bv64@[i + j * BW]);
                assert(bv64@[j * BW + i] as int == al(*p, j, rt(bl[i as int])));
                assert(i + j * BW == j * BW + i);
            }
            assert(ent(*p, x, ax@, ag@, av@, e));
            // the other entries keep their cells
            assert forall|e2: int| 0 <= e2 < alen && e2 != e implies
                ax@[e2] == xa[e2] && ag@[e2] == ga[e2]
                && forall|j: int| 0 <= j < p.na ==> #[trigger] av@[cix(e2, j, p.na as int)] == va[cix(e2, j, p.na as int)] by {
                assert forall|j: int| 0 <= j < p.na implies #[trigger] av@[cix(e2, j, p.na as int)] == va[cix(e2, j, p.na as int)] by {
                    lemma_grid(e2, j, na as int, alen as int);
                    let y = cix(e2, j, na as int);
                    if e * na <= y < e * na + na {
                        lemma_grid_inj(e2, j, e, y - e * na, na as int);
                    }
                }
            }
            assert forall|q: int| 0 <= q < cur.len() implies #[trigger] ent(*p, cur[q], ax@, ag@, av@, 0 + q) by {
                assert(ent(*p, cur[q], xa, ga, va, 0 + q));
                assert(ax@[q] == xa[q] && ag@[q] == ga[q]);
                lemma_ent_frame(*p, cur[q], xa, ga, va, ax@, ag@, av@, 0 + q);
            }
            let t2 = bl.take(i + 1);
            assert forall|q: int| 0 <= q < t2.len() implies #[trigger] ent(*p, t2[q], ax@, ag@, av@, m + q) by {
                if q < i {
                    assert(t2[q] == bl.take(i as int)[q]);
                    assert(ent(*p, bl.take(i as int)[q], xa, ga, va, m + q));
                    assert(ax@[m + q] == xa[m + q] && ag@[m + q] == ga[m + q]);
                    lemma_ent_frame(*p, t2[q], xa, ga, va, ax@, ag@, av@, m + q);
                } else {
                    assert(t2[q] == x);
                }
            }
        }
        i = i + 1;
    }
    proof {
        assert(bl.take(f as int) =~= bl);
        let s2 = cur + bl;
        assert forall|q: int| 0 <= q < s2.len() implies #[trigger] ent(*p, s2[q], ax@, ag@, av@, 0 + q) by {
            if q < cur.len() {
                assert(s2[q] == cur[q]);
            } else {
                assert(s2[q] == bl[q - cur.len()]);
                assert(ent(*p, bl[q - m], ax@, ag@, av@, m + (q - m)));
            }
        }
    }
    true
}

/// The selected rows of `[lo, hi)` as entries `0 .. m` of `(ax, ag, av)` (`None`: no fast evaluation, or more than
/// `cap` rows).
#[verifier::spinoff_prover]
#[verifier::loop_isolation(false)]
fn scan_ents(p: &GPlan, kn: &Option<Kern>, rp: &RPlan, n: usize, lo: usize, hi: usize, sel: &mut Vec<u32>,
    wrap: &mut Vec<Vec<u32>>, stk: &mut Vec<i128>, gix: &mut Vec<usize>, sw64: usize, bv64: &mut Vec<i64>,
    ax: &mut Vec<u32>, ag: &mut Vec<u32>, av: &mut Vec<i64>, cap: usize) -> (r: Option<usize>)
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
        cap <= old(ax)@.len(),
        old(ax)@.len() <= PMAX_ALLOC,
        old(ag)@.len() == old(ax)@.len(),
        old(av)@.len() == old(ax)@.len() * p.na,
    ensures
        final(ax)@.len() == old(ax)@.len(),
        final(ag)@.len() == old(ax)@.len(),
        final(av)@.len() == old(ax)@.len() * p.na,
        r matches Some(m) ==> m <= cap && m == fsel_rows(*kn, lo as int, hi as int).len()
            && ents(*p, fsel_rows(*kn, lo as int, hi as int), final(ax)@, final(ag)@, final(av)@, 0),
    no_unwind
{
    let sl = sel.len();
    let alen = ax.len();
    let mut b: usize = lo;
    let mut f: usize = 0;
    let mut m: usize = 0;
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
            cap <= alen,
            alen <= PMAX_ALLOC,
            ax@.len() == alen,
            ag@.len() == alen,
            av@.len() == alen * p.na,
            m <= cap,
            m == fsel_rows(*kn, lo as int, fb).len(),
            ents(*p, fsel_rows(*kn, lo as int, fb), ax@, ag@, av@, 0),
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
            if !append_ents(p, wrap, sl, f, stk, gix, sw64, bv64, ax, ag, av, m, cap, Ghost(cur), Ghost(bl)) {
                return None;
            }
            m = m + f;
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
    if !append_ents(p, wrap, sl, f, stk, gix, sw64, bv64, ax, ag, av, m, cap, Ghost(cur), Ghost(bl)) {
        return None;
    }
    Some(m + f)
}

pub fn part_of(g: u32, sh: usize, Ghost(np): Ghost<int>) -> (k: usize)
    requires sh < 32,
    ensures k as int == g as int / (pow2(sh as nat) as int),
    no_unwind
{
    proof {
        lemma_u32_shr_is_div(g, sh as u32);
    }
    (g >> (sh as u32)) as usize
}

/// The scatter invariant: partition `q`'s rows among the first `i` rows `s.take(i)` are the entries
/// `off[q] .. cur[q]` of `B`.
pub open spec fn scat_ok(p: GPlan, s: Seq<u32>, i: int, np: int, sh: nat, off: Seq<usize>, cur: Seq<usize>,
    bx: Seq<u32>, bg: Seq<u32>, bv: Seq<i64>) -> bool {
    forall|q: int| #![trigger pk(p, sh, q)] 0 <= q < np ==>
        ents(p, s.take(i).filter(pk(p, sh, q)), bx, bg, bv, off[q] as int)
        && cur[q] - off[q] == s.take(i).filter(pk(p, sh, q)).len()
}

pub open spec fn kept(p: GPlan, xa: Seq<u32>, ga: Seq<u32>, va: Seq<i64>, xb: Seq<u32>, gb: Seq<u32>, vb: Seq<i64>,
    c: int) -> bool {
    forall|e2: int| 0 <= e2 < xa.len() && e2 != c ==> #[trigger] xb[e2] == xa[e2] && gb[e2] == ga[e2]
        && forall|j: int| 0 <= j < p.na ==> #[trigger] vb[cix(e2, j, p.na as int)] == va[cix(e2, j, p.na as int)]
}

proof fn lemma_scatter_step(p: GPlan, s: Seq<u32>, i: int, np: int, sh: nat, off: Seq<usize>, cur: Seq<usize>,
    cur2: Seq<usize>, xa: Seq<u32>, ga: Seq<u32>, va: Seq<i64>, xb: Seq<u32>, gb: Seq<u32>, vb: Seq<i64>, q: int, c: int)
    requires
        0 <= i < s.len(),
        0 <= q < np,
        off.len() == np + 1,
        cur.len() == np,
        forall|q2: int| 0 <= q2 < np ==> (#[trigger] off[q2]) <= off[q2 + 1],
        forall|q2: int| 0 <= q2 < np ==> off[q2] <= #[trigger] cur[q2] <= off[q2 + 1],
        c == cur[q],
        c < off[q + 1],
        cur2 == cur.update(q, (c + 1) as usize),
        pk(p, sh, q)(s[i]),
        scat_ok(p, s, i, np, sh, off, cur, xa, ga, va),
        ent(p, s[i], xb, gb, vb, c),
        xb.len() == xa.len(),
        gb.len() == ga.len(),
        vb.len() == va.len(),
        kept(p, xa, ga, va, xb, gb, vb, c),
    ensures
        scat_ok(p, s, i + 1, np, sh, off, cur2, xb, gb, vb),
{
    let xi = s[i];
    assert(s.take(i + 1) =~= s.take(i).push(xi));
    assert forall|q2: int| #![trigger pk(p, sh, q2)] 0 <= q2 < np implies
        ents(p, s.take(i + 1).filter(pk(p, sh, q2)), xb, gb, vb, off[q2] as int)
        && cur2[q2] - off[q2] == s.take(i + 1).filter(pk(p, sh, q2)).len() by {
        let f2 = pk(p, sh, q2);
        let old_l = s.take(i).filter(f2);
        lemma_filter_push(s.take(i), xi, f2);
        assert(ents(p, old_l, xa, ga, va, off[q2] as int));
        // the old entries of partition q2 lie below its cursor, away from the new entry
        assert forall|t: int| 0 <= t < old_l.len() implies #[trigger] ent(p, old_l[t], xb, gb, vb, off[q2] + t) by {
            assert(ent(p, old_l[t], xa, ga, va, off[q2] + t));
            let e2 = off[q2] + t;
            assert(e2 < cur[q2]);
            if q2 < q {
                lemma_offs_le(off, q2 + 1, q);
            } else if q2 > q {
                lemma_offs_le(off, q + 1, q2);
            }
            assert(e2 != c);
            assert(xb[e2] == xa[e2]);
            lemma_ent_frame(p, old_l[t], xa, ga, va, xb, gb, vb, e2);
        }
        if q2 == q {
            let new_l = old_l.push(xi);
            assert forall|t: int| 0 <= t < new_l.len() implies #[trigger] ent(p, new_l[t], xb, gb, vb, off[q2] + t) by {
                if t < old_l.len() {
                    assert(new_l[t] == old_l[t]);
                } else {
                    assert(new_l[t] == xi);
                }
            }
        } else {
            assert(gidx(p, rt(xi)) / (pow2(sh) as int) == q);
            assert(!f2(xi));
        }
    }
}

/// Entries per partition of the groups `ag[0 .. m]`, their offsets `off` (fitting `cap`) and the write cursors
/// `cur = off[0 .. np]` (`false`: a group beyond the partitions, or more entries than room).
#[verifier::spinoff_prover]
#[verifier::loop_isolation(false)]
fn part_offsets(np: usize, sh: usize, ag: &Vec<u32>, m: usize, cap: usize, hist: &mut Vec<usize>, cur: &mut Vec<usize>,
    off: &mut Vec<usize>) -> (ok: bool)
    requires
        1 <= np <= PMAX_PARTS,
        sh < 32,
        m <= ag@.len(),
        m <= cap,
        cap <= PMAX_ALLOC,
        old(hist)@.len() == np,
        old(cur)@.len() == np,
        old(off)@.len() == np + 1,
    ensures
        final(hist)@.len() == np,
        final(cur)@.len() == np,
        final(off)@.len() == np + 1,
        ok ==> final(off)@[np as int] <= cap
            && (forall|q: int| 0 <= q < np ==> (#[trigger] final(off)@[q]) <= final(off)@[q + 1])
            && (forall|q: int| 0 <= q < np ==> #[trigger] final(cur)@[q] == final(off)@[q]),
    no_unwind
{
    let mut k: usize = 0;
    while k < np
        invariant k <= np, hist@.len() == np, cur@.len() == np, off@.len() == np + 1,
            forall|q: int| 0 <= q < k ==> #[trigger] hist@[q] == 0,
        decreases np - k,
    {
        put(hist, k, 0);
        k = k + 1;
    }
    let mut i: usize = 0;
    while i < m
        invariant
            i <= m,
            m <= ag@.len(),
            sh < 32,
            hist@.len() == np,
            cur@.len() == np,
            off@.len() == np + 1,
            forall|q: int| 0 <= q < np ==> #[trigger] hist@[q] <= i,
        decreases m - i,
    {
        let q = part_of(ag[i], sh, Ghost(np as int));
        if q >= np {
            return false;
        }
        let h = hist[q];
        put(hist, q, h + 1);
        i = i + 1;
    }
    put(off, 0, 0);
    let mut k: usize = 0;
    while k < np
        invariant
            k <= np,
            hist@.len() == np,
            off@.len() == np + 1,
            cur@.len() == np,
            m <= cap,
            cap <= PMAX_ALLOC,
            forall|q: int| 0 <= q < np ==> #[trigger] hist@[q] <= m,
            off@[k as int] <= cap,
            forall|q: int| 0 <= q < k ==> (#[trigger] off@[q]) <= off@[q + 1],
            forall|q: int| 0 <= q < k ==> #[trigger] cur@[q] == off@[q],
        decreases np - k,
    {
        let o = off[k];
        let o2 = o + hist[k];
        if o2 > cap {
            return false;
        }
        put(cur, k, o);
        put(off, k + 1, o2);
        k = k + 1;
    }
    true
}

/// The entries `0 .. m` of `A` (the rows `s`) copied to their partitions' cursors in `B` (`false`: a group beyond
/// the partitions, or a partition overflowing its offsets).
#[verifier::spinoff_prover]
fn scatter_copy(p: &GPlan, np: usize, sh: usize, ax: &Vec<u32>, ag: &Vec<u32>, av: &Vec<i64>, m: usize,
    bx: &mut Vec<u32>, bg: &mut Vec<u32>, bv: &mut Vec<i64>, cur: &mut Vec<usize>, off: &Vec<usize>,
    Ghost(s): Ghost<Seq<u32>>) -> (ok: bool)
    requires
        plan_wf(*p),
        1 <= np <= PMAX_PARTS,
        sh < 32,
        s.len() == m,
        m <= ax@.len(),
        ax@.len() <= PMAX_ALLOC,
        ag@.len() == ax@.len(),
        av@.len() == ax@.len() * p.na,
        ents(*p, s, ax@, ag@, av@, 0),
        old(bx)@.len() == ax@.len(),
        old(bg)@.len() == ax@.len(),
        old(bv)@.len() == ax@.len() * p.na,
        old(cur)@.len() == np,
        off@.len() == np + 1,
        off@[np as int] <= ax@.len(),
        forall|q: int| 0 <= q < np ==> (#[trigger] off@[q]) <= off@[q + 1],
        forall|q: int| 0 <= q < np ==> #[trigger] old(cur)@[q] == off@[q],
    ensures
        final(bx)@.len() == ax@.len(),
        final(bg)@.len() == ax@.len(),
        final(bv)@.len() == ax@.len() * p.na,
        final(cur)@.len() == np,
        ok ==> scat_ok(*p, s, m as int, np as int, sh as nat, off@, final(cur)@, final(bx)@, final(bg)@, final(bv)@),
        ok ==> forall|q: int| 0 <= q < np ==> off@[q] <= #[trigger] final(cur)@[q] <= off@[q + 1],
    no_unwind
{
    let cap = ax.len();
    let _avl = av.len();
    let na = p.na;
    proof {
        assert(na < 0x1000);
        assert forall|q: int| #![trigger pk(*p, sh as nat, q)] 0 <= q < np implies
            ents(*p, s.take(0).filter(pk(*p, sh as nat, q)), bx@, bg@, bv@, off@[q] as int)
            && cur@[q] - off@[q] == s.take(0).filter(pk(*p, sh as nat, q)).len() by {
            reveal(Seq::filter);
            assert(s.take(0).filter(pk(*p, sh as nat, q)) =~= Seq::<u32>::empty());
        }
    }
    let mut i: usize = 0;
    while i < m
        invariant
            plan_wf(*p),
            na == p.na,
            na < 0x1000,
            1 <= np <= PMAX_PARTS,
            sh < 32,
            s.len() == m,
            i <= m,
            m <= cap,
            cap == ax@.len(),
            cap <= PMAX_ALLOC,
            ag@.len() == cap,
            av@.len() == cap * na,
            av@.len() == _avl,
            ents(*p, s, ax@, ag@, av@, 0),
            bx@.len() == cap,
            bg@.len() == cap,
            bv@.len() == cap * na,
            off@.len() == np + 1,
            cur@.len() == np,
            off@[np as int] <= cap,
            forall|q: int| 0 <= q < np ==> (#[trigger] off@[q]) <= off@[q + 1],
            forall|q: int| 0 <= q < np ==> off@[q] <= #[trigger] cur@[q] <= off@[q + 1],
            scat_ok(*p, s, i as int, np as int, sh as nat, off@, cur@, bx@, bg@, bv@),
        decreases m - i,
    {
        let x = ax[i];
        let g = ag[i];
        proof {
            assert(ent(*p, s[i as int], ax@, ag@, av@, 0 + i));
        }
        let q = part_of(g, sh, Ghost(np as int));
        if q >= np {
            return false;
        }
        let c = cur[q];
        if c >= off[q + 1] {
            return false;
        }
        proof {
            lemma_offs_le(off@, q as int + 1, np as int);
            assert((c + 1) * na <= cap * na) by (nonlinear_arith) requires c + 1 <= cap, 0 <= na;
            if na > 0 {
                assert(i * na + (na - 1) * 1 < cap * na) by (nonlinear_arith) requires i < cap, na >= 1;
            }
            assert(i * na <= cap * na) by (nonlinear_arith) requires i <= cap, 0 <= na;
        }
        let ghost xa = bx@;
        let ghost ga = bg@;
        let ghost va = bv@;
        let ghost cur0 = cur@;
        put_ent(na, bx, bg, bv, c, x, g, av, i * na, 1);
        put(cur, q, c + 1);
        proof {
            let xi = s[i as int];
            assert(x == xi);
            // the new entry
            assert(ent(*p, xi, bx@, bg@, bv@, c as int)) by {
                assert forall|j: int| 0 <= j < p.na && p.ops@[j] >= 2 implies
                    #[trigger] bv@[cix(c as int, j, p.na as int)] as int == al(*p, j, rt(xi)) && asc(*p, j, rt(xi)) == ascale(*p, j) by {
                    assert(bv@[cix(c as int, j, na as int)] == av@[i * na + j * 1]);
                    assert(i * na + j * 1 == cix(i as int, j, na as int));
                    assert(ent(*p, s[i as int], ax@, ag@, av@, 0 + i));
                }
            }
            // every other entry keeps its cells
            assert(kept(*p, xa, ga, va, bx@, bg@, bv@, c as int)) by {
                assert forall|e2: int| 0 <= e2 < xa.len() && e2 != c implies #[trigger] bx@[e2] == xa[e2] && bg@[e2] == ga[e2]
                    && forall|j: int| 0 <= j < p.na ==> #[trigger] bv@[cix(e2, j, p.na as int)] == va[cix(e2, j, p.na as int)] by {
                    assert(bx@[e2] == xa[e2]);
                    assert(bg@[e2] == ga[e2]);
                    assert forall|j: int| 0 <= j < p.na implies #[trigger] bv@[cix(e2, j, p.na as int)] == va[cix(e2, j, p.na as int)] by {
                        lemma_grid(e2, j, na as int, cap as int);
                        let y = cix(e2, j, na as int);
                        if c * na <= y < c * na + na {
                            lemma_grid_inj(e2, j, c as int, y - c * na, na as int);
                        }
                    }
                }
            }
            lemma_scatter_step(*p, s, i as int, np as int, sh as nat, off@, cur0, cur@, xa, ga, va, bx@, bg@, bv@,
                q as int, c as int);
        }
        i = i + 1;
    }
    true
}

/// The entries `0 .. m` of `A` (the rows `s`) copied partition by partition to `B`, partition `k` at
/// `off[k] .. off[k + 1]` (`false`: a group beyond the partitions, or more entries than room).
fn scatter(p: &GPlan, np: usize, sh: usize, ax: &Vec<u32>, ag: &Vec<u32>, av: &Vec<i64>, m: usize, bx: &mut Vec<u32>,
    bg: &mut Vec<u32>, bv: &mut Vec<i64>, hist: &mut Vec<usize>, cur: &mut Vec<usize>, off: &mut Vec<usize>,
    Ghost(s): Ghost<Seq<u32>>) -> (ok: bool)
    requires
        plan_wf(*p),
        1 <= np <= PMAX_PARTS,
        sh < 32,
        s.len() == m,
        m <= ax@.len(),
        ax@.len() <= PMAX_ALLOC,
        ag@.len() == ax@.len(),
        av@.len() == ax@.len() * p.na,
        ents(*p, s, ax@, ag@, av@, 0),
        old(bx)@.len() == ax@.len(),
        old(bg)@.len() == ax@.len(),
        old(bv)@.len() == ax@.len() * p.na,
        old(hist)@.len() == np,
        old(cur)@.len() == np,
        old(off)@.len() == np + 1,
    ensures
        final(bx)@.len() == ax@.len(),
        final(bg)@.len() == ax@.len(),
        final(bv)@.len() == ax@.len() * p.na,
        final(hist)@.len() == np,
        final(cur)@.len() == np,
        final(off)@.len() == np + 1,
        ok ==> p1_ok(*p, s, final(bx)@, final(bg)@, final(bv)@, final(off)@, np as int, sh as nat),
    no_unwind
{
    let cap = ax.len();
    if !part_offsets(np, sh, ag, m, cap, hist, cur, off) {
        return false;
    }
    if !scatter_copy(p, np, sh, ax, ag, av, m, bx, bg, bv, cur, off, Ghost(s)) {
        return false;
    }
    // every partition filled exactly
    let mut k: usize = 0;
    while k < np
        invariant
            k <= np,
            off@.len() == np + 1,
            cur@.len() == np,
            bx@.len() == ax@.len(),
            bg@.len() == ax@.len(),
            bv@.len() == ax@.len() * p.na,
            hist@.len() == np,
            forall|q: int| 0 <= q < k ==> #[trigger] cur@[q] == off@[q + 1],
        decreases np - k,
    {
        if cur[k] != off[k + 1] {
            return false;
        }
        k = k + 1;
    }
    proof {
        assert(s.take(m as int) =~= s);
        assert forall|q: int| #![trigger pk(*p, sh as nat, q)] 0 <= q < np implies
            ents(*p, s.filter(pk(*p, sh as nat, q)), bx@, bg@, bv@, off@[q] as int)
            && off@[q + 1] - off@[q] == s.filter(pk(*p, sh as nat, q)).len() by {
            assert(cur@[q] == off@[q + 1]);
        }
    }
    true
}

proof fn lemma_offs_le(off: Seq<usize>, a: int, b: int)
    requires
        0 <= a <= b < off.len(),
        forall|q: int| 0 <= q < off.len() - 1 ==> (#[trigger] off[q]) <= off[q + 1],
    ensures off[a] <= off[b],
    decreases b - a,
{
    if a < b {
        lemma_offs_le(off, a, b - 1);
        assert(off[b - 1] <= off[b]);
    }
}

proof fn lemma_ents_good(p: GPlan, s: Seq<u32>, xs: Seq<u32>, gs: Seq<u32>, vs: Seq<i64>)
    requires ents(p, s, xs, gs, vs, 0),
    ensures hgood(p, s),
{
    assert forall|i: int| 0 <= i < s.len() implies #[trigger] good(p, rt(s[i])) by {
        assert(ent(p, s[i], xs, gs, vs, 0 + i));
    }
}

/// One phase-1 task over rows `lo .. hi`.
pub struct P1Task {
    pub plan: Arc<GPlan>,
    pub kn: Arc<Option<Kern>>,
    pub rp: Arc<RPlan>,
    pub n: usize,
    pub lo: usize,
    pub hi: usize,
    pub np: usize,
    pub sh: usize,
    pub lim: usize,
    pub sel: Vec<u32>,
    pub wrap: Vec<Vec<u32>>,
    pub stk: Vec<i128>,
    pub gix: Vec<usize>,
    pub sw64: usize,
    pub bv64: Vec<i64>,
    pub ax: Vec<u32>,
    pub ag: Vec<u32>,
    pub av: Vec<i64>,
    pub bx: Vec<u32>,
    pub bg: Vec<u32>,
    pub bv: Vec<i64>,
    pub hist: Vec<usize>,
    pub cur: Vec<usize>,
    pub off: Vec<usize>,
    pub ln: Vec<usize>,
}

/// A phase-1 output: `B` (ids, groups, values), the partitions' starts and lengths, success.
pub type P1Out = (Vec<u32>, Vec<u32>, Vec<i64>, Vec<usize>, Vec<usize>, bool);

impl WorkerTask for P1Task {
    type Output = P1Out;

    open spec fn pre(&self) -> bool {
        &&& plan_wf(*self.plan)
        &&& plan_fast(*self.plan, self.sw64 as int)
        &&& self.bv64@.len() == self.plan.na * BW + self.sw64
        &&& sel_wf(*self.kn, *self.rp, self.n as nat)
        &&& self.lo <= self.hi <= self.n
        &&& self.n < NULL_ID
        &&& 1 <= self.np <= PMAX_PARTS
        &&& self.sh < 32
        &&& self.sel@.len() >= BW
        &&& self.wrap@.len() == 1
        &&& self.wrap@[0]@.len() == self.sel@.len()
        &&& self.stk@.len() == self.plan.span * BW
        &&& self.gix@.len() == BW
        &&& self.lim <= self.ax@.len()
        &&& self.ax@.len() <= PMAX_ALLOC
        &&& self.ag@.len() == self.ax@.len()
        &&& self.av@.len() == self.ax@.len() * self.plan.na
        &&& self.bx@.len() == self.ax@.len()
        &&& self.bg@.len() == self.ax@.len()
        &&& self.bv@.len() == self.ax@.len() * self.plan.na
        &&& self.hist@.len() == self.np
        &&& self.cur@.len() == self.np
        &&& self.off@.len() == self.np + 1
        &&& self.ln@.len() == self.np
    }

    open spec fn post(&self, out: P1Out) -> bool {
        out.5 ==> p1g_ok(*self.plan, fsel_rows(*self.kn, self.lo as int, self.hi as int), out.0@, out.1@, out.2@, out.3@,
                out.4@, self.np as int, self.sh as nat)
            && hgood(*self.plan, fsel_rows(*self.kn, self.lo as int, self.hi as int))
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: P1Out) {
        let P1Task { plan, kn, rp, n, lo, hi, np, sh, lim, sel, wrap, stk, gix, sw64, bv64, ax, ag, av, bx, bg, bv, hist,
            cur, off, ln } = self;
        let mut ln = ln;
        let mut sel = sel;
        let mut wrap = wrap;
        let mut stk = stk;
        let mut gix = gix;
        let mut bv64 = bv64;
        let mut ax = ax;
        let mut ag = ag;
        let mut av = av;
        let mut bx = bx;
        let mut bg = bg;
        let mut bv = bv;
        let mut hist = hist;
        let mut cur = cur;
        let mut off = off;
        let pr: &GPlan = &*plan;
        let kr: &Option<Kern> = &*kn;
        let rr: &RPlan = &*rp;
        let m = match scan_ents(pr, kr, rr, n, lo, hi, &mut sel, &mut wrap, &mut stk, &mut gix, sw64, &mut bv64,
            &mut ax, &mut ag, &mut av, lim) {
            Some(m) => m,
            None => { return (bx, bg, bv, off, ln, false); },
        };
        let ghost s = fsel_rows(*kr, lo as int, hi as int);
        let ok = scatter(pr, np, sh, &ax, &ag, &av, m, &mut bx, &mut bg, &mut bv, &mut hist, &mut cur, &mut off,
            Ghost(s));
        proof {
            lemma_ents_good(*pr, s, ax@, ag@, av@);
        }
        if !ok {
            return (bx, bg, bv, off, ln, false);
        }
        let mut k: usize = 0;
        while k < np
            invariant
                k <= np,
                1 <= np <= PMAX_PARTS,
                off@.len() == np + 1,
                ln@.len() == np,
                p1_ok(*pr, s, bx@, bg@, bv@, off@, np as int, sh as nat),
                forall|q: int| 0 <= q < k ==> #[trigger] ln@[q] == off@[q + 1] - off@[q],
            decreases np - k,
        {
            let v = off[k + 1] - off[k];
            put(&mut ln, k, v);
            k = k + 1;
        }
        proof {
            assert forall|q: int| #![trigger pk(*pr, sh as nat, q)] 0 <= q < np implies
                ents(*pr, s.filter(pk(*pr, sh as nat, q)), bx@, bg@, bv@, off@[q] as int)
                && ln@[q] == s.filter(pk(*pr, sh as nat, q)).len() by {
                assert(ln@[q] == off@[q + 1] - off@[q]);
            }
        }
        (bx, bg, bv, off, ln, true)
    }
}

// =========================================================================================== phase 2

/// Row `x` (entry `e` of `(xs, gs, vs)`, group `base + gl`) accumulated onto the groups `base .. base + len` of the
/// rows `s` (`false`: a count or sum outside its representation).
#[verifier::spinoff_prover]
fn acc_ent(p: &GPlan, x: u32, gl: usize, base: usize, len: usize, vs: &Vec<i64>, e: usize, cnt: &mut Vec<i64>,
    rep: &mut Vec<u32>, sum: &mut Vec<i128>, msc: &mut Vec<u32>, Ghost(s): Ghost<Seq<u32>>, Ghost(xs): Ghost<Seq<u32>>,
    Ghost(gs): Ghost<Seq<u32>>) -> (ok: bool)
    requires
        plan_wf(*p),
        ent(*p, x, xs, gs, vs@, e as int),
        gidx(*p, rt(x)) == base + gl,
        gl < len,
        base + len <= p.space,
        seg_ok(*p, s, base as int, len as int, old(cnt)@, old(rep)@, old(sum)@, old(msc)@),
    ensures
        final(cnt)@.len() == len,
        final(rep)@.len() == len,
        final(sum)@.len() == len * p.na,
        final(msc)@.len() == len * p.na,
        ok ==> seg_ok(*p, s.push(x), base as int, len as int, final(cnt)@, final(rep)@, final(sum)@, final(msc)@),
    no_unwind
{
    let _vl = vs.len();
    let na = p.na;
    let ghost s2 = s.push(x);
    let ghost gg = (base + gl) as int;
    proof {
        assert(hing(*p, gg, x));
        assert(len * na <= 0x1000_0000) by (nonlinear_arith) requires len <= p.space, p.space * (na + 1) <= 0x1000_0000, na >= 0;
    }
    let c0 = cnt[gl];
    if c0 == 0x7fff_ffff_ffff_ffff {
        return false;
    }
    let ghost r0 = rep@;
    if c0 == 0 {
        put(rep, gl, x);
    }
    put(cnt, gl, c0 + 1);
    proof {
        assert forall|g2: int| 0 <= g2 < len implies #[trigger] cnt@[g2] as int == hcnt(*p, s2, base + g2) by {
            lemma_hpush(*p, s, x, base + g2, 0);
        }
        assert forall|g2: int| 0 <= g2 < len && cnt@[g2] > 0 implies s2.contains(#[trigger] rep@[g2]) && hing(*p, base + g2, rep@[g2]) by {
            lemma_hpush(*p, s, x, base + g2, 0);
            if g2 == gl && c0 == 0 {
                assert(s2[s.len() as int] == x);
            } else {
                assert(rep@[g2] == r0[g2]);
                let i = choose|i: int| 0 <= i < s.len() && s[i] == r0[g2];
                assert(s2[i] == s[i]);
            }
        }
        // the other groups' cells are already those of `s2`
        assert forall|g2: int, j2: int| #![trigger hsum(*p, s2, base + g2, j2)] 0 <= g2 < len && 0 <= j2 < na && g2 != gl implies
            hsum(*p, s2, base + g2, j2) == hsum(*p, s, base + g2, j2) && hmsc(*p, s2, base + g2, j2) == hmsc(*p, s, base + g2, j2) by {
            lemma_hpush(*p, s, x, base + g2, j2);
        }
    }
    let ghost sum0 = sum@;
    let ghost msc0 = msc@;
    let mut j: usize = 0;
    while j < na
        invariant
            plan_wf(*p),
            na == p.na,
            gl < len,
            len * na <= 0x1000_0000,
            ent(*p, x, xs, gs, vs@, e as int),
            hing(*p, gg, x),
            gg == base + gl,
            s2 == s.push(x),
            j <= na,
            vs@.len() == _vl,
            cnt@.len() == len,
            rep@.len() == len,
            sum@.len() == len * na,
            msc@.len() == len * na,
            sum0.len() == len * na,
            msc0.len() == len * na,
            forall|g2: int, j2: int| #![trigger sum0[cix(g2, j2, na as int)]] #![trigger msc0[cix(g2, j2, na as int)]]
                0 <= g2 < len && 0 <= j2 < na ==>
                sum0[cix(g2, j2, na as int)] as int == hsum(*p, s, base + g2, j2)
                && msc0[cix(g2, j2, na as int)] as int == hmsc(*p, s, base + g2, j2),
            forall|g2: int, j2: int| #![trigger hsum(*p, s2, base + g2, j2)] 0 <= g2 < len && 0 <= j2 < na && g2 != gl ==>
                hsum(*p, s2, base + g2, j2) == hsum(*p, s, base + g2, j2) && hmsc(*p, s2, base + g2, j2) == hmsc(*p, s, base + g2, j2),
            forall|g2: int, j2: int| #![trigger sum@[cix(g2, j2, na as int)]] #![trigger msc@[cix(g2, j2, na as int)]]
                0 <= g2 < len && 0 <= j2 < na ==>
                if g2 == gl && j2 < j {
                    sum@[cix(g2, j2, na as int)] as int == hsum(*p, s2, base + g2, j2)
                    && msc@[cix(g2, j2, na as int)] as int == hmsc(*p, s2, base + g2, j2)
                } else {
                    sum@[cix(g2, j2, na as int)] == sum0[cix(g2, j2, na as int)]
                    && msc@[cix(g2, j2, na as int)] == msc0[cix(g2, j2, na as int)]
                },
        decreases na - j,
    {
        proof {
            lemma_grid(gl as int, j as int, na as int, len as int);
            lemma_hpush(*p, s, x, gg, j as int);
            lemma_hmsc_nonneg(*p, s, gg, j as int);
            assert(sum0[cix(gl as int, j as int, na as int)] as int == hsum(*p, s, base + gl, j as int));
            assert(msc0[cix(gl as int, j as int, na as int)] as int == hmsc(*p, s, base + gl, j as int));
        }
        if p.ops[j] >= 2 {
            let y = gl * na + j;
            proof {
                assert((e + 1) * na <= vs@.len());
                assert(e * na + j < (e + 1) * na) by (nonlinear_arith) requires j < na;
                assert(e * na + j < vs@.len());
                assert(vs@[cix(e as int, j as int, p.na as int)] as int == al(*p, j as int, rt(x)));
            }
            let v = vs[e * na + j] as i128;
            let ns = match add_ck(sum[y], v) {
                Some(z) => z,
                None => { return false; },
            };
            let ghost sb = sum@;
            let ghost mb = msc@;
            put(sum, y, ns);
            let sc: u32 = if p.ops[j] == 3 { p.sc[j] } else { 0 };
            if sc > msc[y] {
                put(msc, y, sc);
            }
            proof {
                assert(sc as int == ascale(*p, j as int));
                assert forall|g2: int, j2: int| 0 <= g2 < len && 0 <= j2 < na && cix(g2, j2, na as int) == y implies
                    g2 == gl && j2 == j by {
                    lemma_grid_inj(g2, j2, gl as int, j as int, na as int);
                }
            }
        } else {
            proof {
                assert(aadd(*p, j as int, rt(x)) == 0);
                assert(asc(*p, j as int, rt(x)) == 0);
            }
        }
        proof {
            assert forall|g2: int, j2: int| 0 <= g2 < len && 0 <= j2 < na && g2 == gl && j2 == j implies
                #[trigger] sum@[cix(g2, j2, na as int)] as int == hsum(*p, s2, base + g2, j2) by {
            }
            assert forall|g2: int, j2: int| 0 <= g2 < len && 0 <= j2 < na && !(g2 == gl && j2 == j) implies
                sum@[cix(g2, j2, na as int)] == #[trigger] sum0[cix(g2, j2, na as int)] || (g2 == gl && j2 < j) by {
                lemma_grid(g2, j2, na as int, len as int);
                if cix(g2, j2, na as int) == cix(gl as int, j as int, na as int) {
                    lemma_grid_inj(g2, j2, gl as int, j as int, na as int);
                }
            }
        }
        j = j + 1;
    }
    proof {
        assert forall|g2: int, j2: int| #![trigger sum@[cix(g2, j2, p.na as int)]] #![trigger msc@[cix(g2, j2, p.na as int)]]
            0 <= g2 < len && 0 <= j2 < p.na implies
            sum@[cix(g2, j2, p.na as int)] as int == hsum(*p, s2, base + g2, j2)
            && msc@[cix(g2, j2, p.na as int)] as int == hmsc(*p, s2, base + g2, j2) by {
            if g2 != gl {
                assert(sum@[cix(g2, j2, na as int)] == sum0[cix(g2, j2, na as int)]);
                assert(msc@[cix(g2, j2, na as int)] == msc0[cix(g2, j2, na as int)]);
            }
        }
    }
    true
}

/// Partition `k`'s entries of every phase-1 output (the rows `ss[t]`), in task order, accumulated into the groups
/// `base .. base + len` (`false`: an entry's group outside them, or a value outside its representation).
#[verifier::spinoff_prover]
fn seg_acc(p: &GPlan, outs: &Vec<P1Out>, nt: usize, np: usize, sh: usize, k: usize, base: usize, len: usize,
    cnt: &mut Vec<i64>, rep: &mut Vec<u32>, sum: &mut Vec<i128>, msc: &mut Vec<u32>, Ghost(ss): Ghost<Seq<Seq<u32>>>)
    -> (ok: bool)
    requires
        plan_wf(*p),
        outs@.len() == nt,
        ss.len() == nt,
        k < np,
        base + len <= p.space,
        forall|t: int| 0 <= t < nt ==> #[trigger] p1g_ok(*p, ss[t], outs@[t].0@, outs@[t].1@, outs@[t].2@, outs@[t].3@,
            outs@[t].4@, np as int, sh as nat),
        seg_ok(*p, Seq::<u32>::empty(), base as int, len as int, old(cnt)@, old(rep)@, old(sum)@, old(msc)@),
    ensures
        final(cnt)@.len() == len,
        final(rep)@.len() == len,
        final(sum)@.len() == len * p.na,
        final(msc)@.len() == len * p.na,
        ok ==> seg_ok(*p, catf(ss, pk(*p, sh as nat, k as int), nt as int), base as int, len as int, final(cnt)@,
            final(rep)@, final(sum)@, final(msc)@),
    no_unwind
{
    let ghost f = pk(*p, sh as nat, k as int);
    let mut t: usize = 0;
    proof {
        assert(catf(ss, f, 0) =~= Seq::<u32>::empty());
    }
    while t < nt
        invariant
            plan_wf(*p),
            outs@.len() == nt,
            ss.len() == nt,
            k < np,
            base + len <= p.space,
            f == pk(*p, sh as nat, k as int),
            forall|t2: int| 0 <= t2 < nt ==> #[trigger] p1g_ok(*p, ss[t2], outs@[t2].0@, outs@[t2].1@, outs@[t2].2@,
                outs@[t2].3@, outs@[t2].4@, np as int, sh as nat),
            t <= nt,
            seg_ok(*p, catf(ss, f, t as int), base as int, len as int, cnt@, rep@, sum@, msc@),
        decreases nt - t,
    {
        let o = &outs[t];
        let bx = &o.0;
        let bg = &o.1;
        let bv = &o.2;
        let st = &o.3;
        let lns = &o.4;
        proof {
            assert(p1g_ok(*p, ss[t as int], bx@, bg@, bv@, st@, lns@, np as int, sh as nat));
            assert(f == pk(*p, sh as nat, k as int));
        }
        let ghost l = ss[t as int].filter(f);
        let ghost pre = catf(ss, f, t as int);
        let _bl = bx.len();
        let a = st[k];
        let lk = lns[k];
        proof {
            assert(ents(*p, l, bx@, bg@, bv@, a as int) && lk == l.len());
            if lk > 0 {
                assert(ent(*p, l[lk - 1], bx@, bg@, bv@, a + (lk - 1)));
            }
        }
        let z = a + lk;
        proof {
            assert(ents(*p, l, bx@, bg@, bv@, a as int) && z - a == l.len());
            assert(pre + l.take(0) =~= pre);
        }
        let mut e: usize = a;
        while e < z
            invariant
                plan_wf(*p),
                base + len <= p.space,
                a <= e <= z,
                z - a == l.len(),
                ents(*p, l, bx@, bg@, bv@, a as int),
                seg_ok(*p, pre + l.take(e - a), base as int, len as int, cnt@, rep@, sum@, msc@),
            decreases z - e,
        {
            proof {
                assert(ent(*p, l[e - a], bx@, bg@, bv@, a + (e - a)));
            }
            let x = bx[e];
            let g = bg[e] as usize;
            if g < base || g - base >= len {
                return false;
            }
            let ghost cur = pre + l.take(e - a);
            if !acc_ent(p, x, g - base, base, len, bv, e, cnt, rep, sum, msc, Ghost(cur), Ghost(bx@), Ghost(bg@)) {
                return false;
            }
            proof {
                assert(l.take(e + 1 - a) =~= l.take(e - a).push(x));
                assert(cur.push(x) =~= pre + l.take(e + 1 - a));
            }
            e = e + 1;
        }
        proof {
            assert(l.take(z - a) =~= l);
            assert(catf(ss, f, t + 1) == pre + l);
        }
        t = t + 1;
    }
    true
}

/// One phase-2 task: partition `k` (groups `base .. base + len`).
pub struct P2Task {
    pub plan: Arc<GPlan>,
    pub outs: Arc<Vec<P1Out>>,
    pub nt: usize,
    pub np: usize,
    pub sh: usize,
    pub k: usize,
    pub base: usize,
    pub len: usize,
    pub cnt: Vec<i64>,
    pub rep: Vec<u32>,
    pub sum: Vec<i128>,
    pub msc: Vec<u32>,
    pub ss: Ghost<Seq<Seq<u32>>>,
}

/// A phase-2 output: the partition's accumulators, success.
pub type P2Out = (Vec<i64>, Vec<u32>, Vec<i128>, Vec<u32>, bool);

impl WorkerTask for P2Task {
    type Output = P2Out;

    open spec fn pre(&self) -> bool {
        &&& plan_wf(*self.plan)
        &&& (*self.outs)@.len() == self.nt
        &&& self.ss@.len() == self.nt
        &&& self.k < self.np
        &&& self.base + self.len <= self.plan.space
        &&& forall|t: int| 0 <= t < self.nt ==> #[trigger] p1g_ok(*self.plan, self.ss@[t], (*self.outs)@[t].0@,
                (*self.outs)@[t].1@, (*self.outs)@[t].2@, (*self.outs)@[t].3@, (*self.outs)@[t].4@, self.np as int,
                self.sh as nat)
        &&& seg_ok(*self.plan, Seq::<u32>::empty(), self.base as int, self.len as int, self.cnt@, self.rep@, self.sum@,
                self.msc@)
    }

    open spec fn post(&self, out: P2Out) -> bool {
        out.4 ==> seg_ok(*self.plan, catf(self.ss@, pk(*self.plan, self.sh as nat, self.k as int), self.nt as int),
            self.base as int, self.len as int, out.0@, out.1@, out.2@, out.3@)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.base as u64, if self.len <= usize::MAX - self.base { (self.base + self.len) as u64 } else { self.base as u64 })
    }

    fn run(self) -> (out: P2Out) {
        let P2Task { plan, outs, nt, np, sh, k, base, len, cnt, rep, sum, msc, ss } = self;
        let mut cnt = cnt;
        let mut rep = rep;
        let mut sum = sum;
        let mut msc = msc;
        let pr: &GPlan = &*plan;
        let ov: &Vec<P1Out> = &*outs;
        let ok = seg_acc(pr, ov, nt, np, sh, k, base, len, &mut cnt, &mut rep, &mut sum, &mut msc, ss);
        (cnt, rep, sum, msc, ok)
    }
}

// =========================================================================================== the scan

proof fn lemma_cat_good(p: GPlan, kn: Option<Kern>, ss: Seq<Seq<u32>>, size: int, nt: int, n: int, t: int)
    requires
        0 <= t <= nt,
        1 <= nt,
        ss.len() == nt,
        0 <= size,
        size * nt <= n,
        forall|q: int| 0 <= q < nt ==> #[trigger] ss[q] == fsel_rows(kn, chunk_lo(q, size, nt, n), chunk_lo(q + 1, size, nt, n)),
        forall|q: int| 0 <= q < nt ==> hgood(p, #[trigger] ss[q]),
    ensures hgood(p, fsel_rows(kn, 0, chunk_lo(t, size, nt, n))),
    decreases t,
{
    if t == 0 {
        lemma_chunk(0, size, nt, n);
        assert(0 * size == 0);
        assert(chunk_lo(0, size, nt, n) == 0);
        lemma_fsel_empty(kn, 0);
    } else {
        lemma_cat_good(p, kn, ss, size, nt, n, t - 1);
        lemma_chunk(t - 1, size, nt, n);
        let a = chunk_lo(t - 1, size, nt, n);
        let b = chunk_lo(t, size, nt, n);
        lemma_fsel_split(kn, 0, a, b);
        let l1 = fsel_rows(kn, 0, a);
        let l2 = ss[t - 1];
        assert(hgood(p, l2));
        assert forall|i: int| 0 <= i < (l1 + l2).len() implies #[trigger] good(p, rt((l1 + l2)[i])) by {
            if i < l1.len() {
                assert((l1 + l2)[i] == l1[i]);
            } else {
                assert((l1 + l2)[i] == l2[i - l1.len()]);
            }
        }
    }
}

fn pow2_exec(sh: usize) -> (r: usize)
    requires sh < 32,
    ensures r as int == pow2(sh as nat), r >= 1, r <= 0x8000_0000,
{
    let mut r: usize = 1;
    let mut i: usize = 0;
    proof {
        vstd::arithmetic::power2::lemma2_to64();
    }
    while i < sh
        invariant i <= sh, sh < 32, r as int == pow2(i as nat), r <= pow2(31),
        decreases sh - i,
    {
        proof {
            vstd::arithmetic::power2::lemma_pow2_unfold((i + 1) as nat);
            if i + 1 < 31 {
                vstd::arithmetic::power2::lemma_pow2_strictly_increases((i + 1) as nat, 31);
            }
            vstd::arithmetic::power2::lemma2_to64();
        }
        r = r * 2;
        i = i + 1;
    }
    proof {
        vstd::arithmetic::power2::lemma2_to64();
    }
    r
}

/// Phase 1 through a staging buffer per task (`A`, then scattered to `B` by partition).
#[verifier::spinoff_prover]
fn p1_old(plan: &Arc<GPlan>, kn: &Arc<Option<Kern>>, rp: &Arc<RPlan>, n: usize, nt: usize, size: usize, np: usize,
    sh: usize, tcap: usize, sw: usize, ew: usize, sw64: usize, dispatch: &mut Dispatch, Ghost(ss): Ghost<Seq<Seq<u32>>>)
    -> (r: Option<Vec<P1Out>>)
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
        r matches Some(outs) ==> outs@.len() == nt && forall|x: int| 0 <= x < nt ==> #[trigger] p1g_ok(**plan, ss[x],
            outs@[x].0@, outs@[x].1@, outs@[x].2@, outs@[x].3@, outs@[x].4@, np as int, sh as nat) && hgood(**plan, ss[x]),
{
    let p: &GPlan = &**plan;
    let ghost gp = *p;
    let kr0: &Option<Kern> = &**kn;
    let ghost gk = *kr0;
    let na = p.na;
    let mut tasks: Vec<P1Task> = Vec::with_capacity(nt);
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
        // at most `tcap` entries; allocations of at least PMIN_ALLOC entries (zero pages until touched)
        let lim = if hi - lo < tcap { hi - lo } else { tcap };
        let cap = if lim < PMIN_ALLOC { PMIN_ALLOC } else { lim };
        let cna = match cap.checked_mul(na) {
            Some(v) => v,
            None => { return None; },
        };
        let sel: Vec<u32> = padded(BW, 0u32);
        let mut wrap: Vec<Vec<u32>> = Vec::with_capacity(8);
        wrap.push(padded(BW, 0u32));
        let stk: Vec<i128> = padded(sw, 0i128);
        let gix: Vec<usize> = padded(BW, 0usize);
        let bv64: Vec<i64> = padded(ew, 0i64);
        let ax: Vec<u32> = zeros_u32(cap);
        let ag: Vec<u32> = zeros_u32(cap);
        let av: Vec<i64> = zeros_i64(cna);
        let bx: Vec<u32> = zeros_u32(cap);
        let bg: Vec<u32> = zeros_u32(cap);
        let bv: Vec<i64> = zeros_i64(cna);
        let hist: Vec<usize> = padded(np, 0usize);
        let cur: Vec<usize> = padded(np, 0usize);
        let off: Vec<usize> = padded(np + 1, 0usize);
        let ln: Vec<usize> = padded(np, 0usize);
        tasks.push(P1Task { plan: plan.clone(), kn: kn.clone(), rp: rp.clone(), n, lo, hi, np, sh, lim, sel, wrap, stk, gix,
            sw64, bv64, ax, ag, av, bx, bg, bv, hist, cur, off, ln });
        q = q + 1;
    }
    let ghost ts = tasks@;
    let outs: Vec<P1Out> = if nt == 1 {
        let t0 = tasks.pop().unwrap();
        proof {
            assert(t0 == ts[0]);
        }
        let o0 = t0.run();
        let mut v: Vec<P1Out> = Vec::with_capacity(1);
        v.push(o0);
        v
    } else {
        match fork_join(dispatch, tasks) {
            Ok(o) => o,
            Err(_) => { return None; },
        }
    };
    let mut t: usize = 0;
    while t < nt
        invariant
            t <= nt,
            outs@.len() == nt,
            ts.len() == nt,
            forall|x: int| 0 <= x < nt ==> (#[trigger] ts[x]).post(outs@[x]),
            forall|x: int| 0 <= x < t ==> (#[trigger] outs@[x]).5,
        decreases nt - t,
    {
        if !outs[t].5 {
            return None;
        }
        t = t + 1;
    }
    proof {
        assert forall|x: int| 0 <= x < nt implies #[trigger] p1g_ok(gp, ss[x], outs@[x].0@, outs@[x].1@, outs@[x].2@,
            outs@[x].3@, outs@[x].4@, np as int, sh as nat) && hgood(gp, ss[x]) by {
            assert(ts[x].post(outs@[x]));
            assert(outs@[x].5);
        }
    }
    Some(outs)
}

/// The accumulators of the selected rows of the whole table (`n` rows) through partitions (`None`: the path does not
/// apply, a buffer would overflow, a selected row is not good, or a value outside its representation; the caller
/// then uses `fused_scan_aggregation`'s dense path).
pub fn run_part(plan: &Arc<GPlan>, kn: &Arc<Option<Kern>>, rp: &Arc<RPlan>, n: usize, workers: usize,
    dispatch: &mut Dispatch) -> (r: Option<(Vec<i64>, Vec<u32>, Vec<i128>, Vec<u32>)>)
    requires
        plan_wf(**plan),
        sel_wf(**kn, **rp, n as nat),
        n < NULL_ID,
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some((c, rp, s, m)) ==> hacc_ok(**plan, fsel_rows(**kn, 0, n as int), c@, rp@, s@, m@)
            && hgood(**plan, fsel_rows(**kn, 0, n as int)),
{
    let p: &GPlan = &**plan;
    let ghost gp = *p;
    let kr0: &Option<Kern> = &**kn;
    let ghost gk = *kr0;
    let space = p.space;
    let na = p.na;
    if space < PMIN_SPACE || n == 0 {
        return None;
    }
    let sw64 = match fast_span(p) {
        Some(x) => x,
        None => { return None; },
    };
    proof {
        assert(space * na <= 0x1000_0000) by (nonlinear_arith) requires space * (na + 1) <= 0x1000_0000, space >= 1, na >= 0;
        assert(na < 0x1000);
    }
    // partitions of 2^sh groups, at most one per worker (64 on one worker)
    let pcap: usize = if workers > 1 && workers < PMAX_PARTS { workers } else { PMAX_PARTS };
    let mut sh: usize = 10;
    let mut seg: usize = pow2_exec(10);
    while sh < 24 && (space + seg - 1) / seg > pcap
        invariant 10 <= sh <= 24, seg as int == pow2(sh as nat), seg >= 1, seg <= 0x8000_0000, space <= DMAX_SPACE,
        decreases 24 - sh,
    {
        sh = sh + 1;
        seg = pow2_exec(sh);
    }
    let np = (space + seg - 1) / seg;
    if np > pcap || np == 0 {
        return None;
    }
    proof {
        let tot: int = (space + seg - 1) as int;
        let d: int = seg as int;
        lemma_fundamental_div_mod(tot, d);
        let qq: int = tot / d;
        let rr: int = tot % d;
        assert(np as int == qq);
        assert(np * seg >= space) by (nonlinear_arith)
            requires np as int == qq, d == seg as int, d >= 1, tot == d * qq + rr, 0 <= rr < d, tot == space + d - 1;
        assert((np - 1) * seg < space) by (nonlinear_arith)
            requires np as int == qq, d == seg as int, d >= 1, tot == d * qq + rr, 0 <= rr < d, tot == space + d - 1;
    }
    // phase 1: tasks over row ranges
    let mut nt = n / FCHUNK;
    if nt > workers {
        nt = workers;
    }
    if nt == 0 {
        nt = 1;
    }
    let size = n / nt;
    proof {
        assert(size * nt <= n) by (nonlinear_arith) requires size == n / nt, nt >= 1;
    }
    let tcap = PMAX_ENTRIES / nt;
    let span = p.span;
    proof {
        assert(span * BW <= MAX_SPAN * BW) by (nonlinear_arith) requires span <= MAX_SPAN;
        assert(na * BW < 0x1000_0000) by (nonlinear_arith) requires na < 0x1000;
    }
    let sw = span * BW;
    let aw = na * BW;
    proof {
        assert(sw64 <= crate::agent::aggregation::dense::dense_group_by::SPAN_CAP);
    }
    let ew = aw + sw64;
    let ghost ss: Seq<Seq<u32>> = Seq::new(nt as nat, |q: int| fsel_rows(gk, chunk_lo(q, size as int, nt as int, n as int),
        chunk_lo(q + 1, size as int, nt as int, n as int)));
    proof {
        assert forall|q: int| 0 <= q < nt implies #[trigger] ss[q] == fsel_rows(gk, chunk_lo(q, size as int, nt as int, n as int),
            chunk_lo(q + 1, size as int, nt as int, n as int)) by {}
    }
    let (dout, fatal) = crate::agent::aggregation::scan::direct_partitioned_accumulation::p1_direct(plan, kn, rp, n, nt, size, np, sh, tcap, sw, ew, sw64, dispatch,
        Ghost(ss));
    let outs: Vec<P1Out> = match dout {
        Some(o) => o,
        None => {
            if fatal {
                return None;
            }
            match p1_old(plan, kn, rp, n, nt, size, np, sh, tcap, sw, ew, sw64, dispatch, Ghost(ss)) {
                Some(o) => o,
                None => { return None; },
            }
        },
    };
    // phase 2: one task per partition
    proof {
        assert forall|x: int| 0 <= x < nt implies hgood(gp, #[trigger] ss[x]) by {
            assert(p1g_ok(gp, ss[x], outs@[x].0@, outs@[x].1@, outs@[x].2@, outs@[x].3@, outs@[x].4@, np as int, sh as nat));
        }
    }
    let aouts: Arc<Vec<P1Out>> = Arc::new(outs);
    let mut tasks2: Vec<P2Task> = Vec::with_capacity(np);
    let mut k: usize = 0;
    while k < np
        invariant
            k <= np,
            1 <= np <= PMAX_PARTS,
            np * seg >= space,
            (np - 1) * seg < space,
            seg as int == pow2(sh as nat),
            seg >= 1,
            space == gp.space,
            na == gp.na,
            na < 0x1000,
            space * na <= 0x1000_0000,
            **plan == gp,
            plan_wf(gp),
            (*aouts)@.len() == nt,
            ss.len() == nt,
            forall|x: int| 0 <= x < nt ==> #[trigger] p1g_ok(gp, ss[x], (*aouts)@[x].0@, (*aouts)@[x].1@, (*aouts)@[x].2@,
                (*aouts)@[x].3@, (*aouts)@[x].4@, np as int, sh as nat),
            tasks2@.len() == k,
            forall|x: int| 0 <= x < k ==> (#[trigger] tasks2@[x]).pre() && *tasks2@[x].plan == gp && tasks2@[x].k == x
                && tasks2@[x].nt == nt && tasks2@[x].np == np && tasks2@[x].sh == sh && tasks2@[x].ss@ == ss
                && tasks2@[x].base == x * seg
                && tasks2@[x].len == (if space - x * seg < seg { space - x * seg } else { seg as int }),
        decreases np - k,
    {
        proof {
            assert(k * seg <= (np - 1) * seg) by (nonlinear_arith) requires k <= np - 1, seg >= 0;
        }
        let base = k * seg;
        let len = if space - base < seg { space - base } else { seg };
        let cnt: Vec<i64> = zeros_i64(len);
        let rep: Vec<u32> = zeros_u32(len);
        proof {
            assert(len * na <= space * na) by (nonlinear_arith) requires len <= space, na >= 0;
        }
        let sum: Vec<i128> = zeros_i128(len * na);
        let msc: Vec<u32> = zeros_u32(len * na);
        let t2 = P2Task { plan: plan.clone(), outs: aouts.clone(), nt, np, sh, k, base, len, cnt, rep, sum, msc,
            ss: Ghost(ss) };
        proof {
            assert forall|g: int, j: int| #![trigger t2.sum@[cix(g, j, gp.na as int)]] #![trigger t2.msc@[cix(g, j, gp.na as int)]]
                0 <= g < len && 0 <= j < gp.na implies
                t2.sum@[cix(g, j, gp.na as int)] as int == hsum(gp, Seq::<u32>::empty(), base + g, j)
                && t2.msc@[cix(g, j, gp.na as int)] as int == hmsc(gp, Seq::<u32>::empty(), base + g, j) by {
                lemma_grid(g, j, na as int, len as int);
                assert(t2.sum@[cix(g, j, gp.na as int)] == 0i128);
                assert(t2.msc@[cix(g, j, gp.na as int)] == 0u32);
            }
        }
        proof {
            assert(*t2.plan == gp);
            assert((*t2.outs)@ == (*aouts)@);
            assert(t2.base + t2.len <= gp.space);
            assert forall|g: int| 0 <= g < len implies #[trigger] t2.cnt@[g] as int == hcnt(gp, Seq::<u32>::empty(), base + g) by {
                assert(t2.cnt@[g] == 0i64);
            }
            assert forall|g: int| 0 <= g < len && t2.cnt@[g] > 0 implies Seq::<u32>::empty().contains(#[trigger] t2.rep@[g])
                && hing(gp, base + g, t2.rep@[g]) by {
                assert(t2.cnt@[g] == 0i64);
            }
            assert(t2.sum@.len() == len * gp.na && t2.msc@.len() == len * gp.na);
            assert(seg_ok(gp, Seq::<u32>::empty(), base as int, len as int, t2.cnt@, t2.rep@, t2.sum@, t2.msc@));
            assert(t2.pre());
        }
        tasks2.push(t2);
        k = k + 1;
    }
    let ghost ts2 = tasks2@;
    let segs: Vec<P2Out> = if workers == 1 {
        // serially, in partition order
        let mut v: Vec<P2Out> = Vec::with_capacity(np);
        let mut rest: Vec<P2Task> = tasks2;
        while rest.len() > 0
            invariant
                v@.len() + rest@.len() == np,
                ts2.len() == np,
                rest@ == ts2.subrange(v@.len() as int, np as int),
                forall|x: int| 0 <= x < v@.len() ==> (#[trigger] ts2[x]).post(v@[x]),
                forall|x: int| 0 <= x < ts2.len() ==> (#[trigger] ts2[x]).pre(),
            decreases rest@.len(),
        {
            let t2 = rest.remove(0);
            proof {
                assert(t2 == ts2[v@.len() as int]);
            }
            let o = t2.run();
            v.push(o);
            proof {
                assert(rest@ =~= ts2.subrange(v@.len() as int, np as int));
            }
        }
        v
    } else {
        match fork_join(dispatch, tasks2) {
            Ok(o) => o,
            Err(_) => { return None; },
        }
    };
    let ghost sall = fsel_rows(gk, 0, n as int);
    proof {
        assert(chunk_lo(nt as int, size as int, nt as int, n as int) == n);
        lemma_cat_good(gp, gk, ss, size as int, nt as int, n as int, nt as int);
    }
    // the partitions' arrays appended in order (each partition's groups follow the previous partition's)
    let cells = space * na;
    let mut tc: Vec<i64> = Vec::with_capacity(space);
    let mut trep: Vec<u32> = Vec::with_capacity(space);
    let mut tsum: Vec<i128> = Vec::with_capacity(cells);
    let mut tmsc: Vec<u32> = Vec::with_capacity(cells);
    let mut rest: Vec<P2Out> = segs;
    let ghost so = segs@;
    let mut k: usize = 0;
    while k < np
        invariant
            k <= np,
            1 <= np <= PMAX_PARTS,
            np * seg >= space,
            (np - 1) * seg < space,
            seg as int == pow2(sh as nat),
            seg >= 1,
            sh < 32,
            space == gp.space,
            na == gp.na,
            na < 0x1000,
            cells == space * na,
            *p == gp,
            plan_wf(gp),
            so.len() == np,
            rest@ == so.subrange(k as int, np as int),
            ts2.len() == np,
            ss.len() == nt,
            1 <= nt,
            size * nt <= n,
            sall == fsel_rows(gk, 0, n as int),
            chunk_lo(nt as int, size as int, nt as int, n as int) == n,
            forall|q: int| 0 <= q < nt ==> #[trigger] ss[q] == fsel_rows(gk, chunk_lo(q, size as int, nt as int, n as int),
                chunk_lo(q + 1, size as int, nt as int, n as int)),
            forall|x: int| 0 <= x < np ==> (#[trigger] ts2[x]).post(so[x]) && ts2[x].plan == *plan && ts2[x].k == x
                && ts2[x].nt == nt && ts2[x].np == np && ts2[x].sh == sh && ts2[x].ss@ == ss && ts2[x].base == x * seg
                && ts2[x].len == (if space - x * seg < seg { space - x * seg } else { seg as int }),
            **plan == gp,
            pre_ok(gp, sall, k * seg, tc@, trep@, tsum@, tmsc@),
        decreases np - k,
    {
        proof {
            assert(k * seg <= (np - 1) * seg) by (nonlinear_arith) requires k <= np - 1, seg >= 0;
            assert((k + 1) * seg == k * seg + seg) by (nonlinear_arith);
        }
        let base = k * seg;
        let len = if space - base < seg { space - base } else { seg };
        let sg = rest.remove(0);
        proof {
            assert(sg == so[k as int]);
            assert(rest@ =~= so.subrange(k + 1, np as int));
        }
        let (mut c, mut r, mut su, mut m, ok) = sg;
        if !ok {
            return None;
        }
        proof {
            assert(ts2[k as int].post(so[k as int]));
            lemma_catf(gk, ss, pk(gp, sh as nat, k as int), size as int, nt as int, n as int, nt as int);
            assert(catf(ss, pk(gp, sh as nat, k as int), nt as int) == sall.filter(pk(gp, sh as nat, k as int)));
            assert(seg_ok(gp, sall.filter(pk(gp, sh as nat, k as int)), base as int, len as int, c@, r@, su@, m@));
        }
        let ghost c0 = tc@;
        let ghost r0 = trep@;
        let ghost s0 = tsum@;
        let ghost m0 = tmsc@;
        let ghost (cv, rv, sv, mv) = (c@, r@, su@, m@);
        tc.append(&mut c);
        trep.append(&mut r);
        tsum.append(&mut su);
        tmsc.append(&mut m);
        proof {
            lemma_pre_append(gp, sall, sh as nat, seg as int, k as int, base as int, len as int, c0, r0, s0, m0,
                cv, rv, sv, mv, tc@, trep@, tsum@, tmsc@);
            assert((k + 1) * seg == k * seg + seg) by (nonlinear_arith);
        }
        k = k + 1;
    }
    proof {
        assert(np * seg >= space);
    }
    Some((tc, trep, tsum, tmsc))
}

/// The arrays hold the accumulators of the rows `s` for the groups below `lim`, and nothing more.
pub open spec fn pre_ok(p: GPlan, s: Seq<u32>, lim: int, cnt: Seq<i64>, rep: Seq<u32>, sum: Seq<i128>, msc: Seq<u32>) -> bool {
    &&& lim < p.space ==> {
        &&& cnt.len() == lim
        &&& rep.len() == lim
        &&& sum.len() == lim * p.na
        &&& msc.len() == lim * p.na
        }
    &&& lim >= p.space ==> hacc_ok(p, s, cnt, rep, sum, msc)
    &&& forall|g: int| 0 <= g < lim && g < p.space ==> #[trigger] cnt[g] as int == hcnt(p, s, g)
    &&& forall|g: int| 0 <= g < lim && g < p.space && cnt[g] > 0 ==> s.contains(#[trigger] rep[g]) && hing(p, g, rep[g])
    &&& forall|g: int, j: int| #![trigger sum[cix(g, j, p.na as int)]] #![trigger msc[cix(g, j, p.na as int)]]
            0 <= g < lim && g < p.space && 0 <= j < p.na ==>
            sum[cix(g, j, p.na as int)] as int == hsum(p, s, g, j) && msc[cix(g, j, p.na as int)] as int == hmsc(p, s, g, j)
}

#[verifier::spinoff_prover]
proof fn lemma_pre_append(p: GPlan, s: Seq<u32>, sh: nat, seg: int, k: int, base: int, len: int, c0: Seq<i64>,
    r0: Seq<u32>, s0: Seq<i128>, m0: Seq<u32>, c: Seq<i64>, r: Seq<u32>, su: Seq<i128>, m: Seq<u32>, c1: Seq<i64>,
    r1: Seq<u32>, s1: Seq<i128>, m1: Seq<u32>)
    requires
        plan_wf(p),
        seg == pow2(sh),
        seg >= 1,
        0 <= k,
        base == k * seg,
        0 <= len <= seg,
        base + len <= p.space,
        len < seg ==> base + len == p.space,
        base < p.space,
        seg_ok(p, s.filter(pk(p, sh, k)), base, len, c, r, su, m),
        pre_ok(p, s, base, c0, r0, s0, m0),
        c1 == c0 + c,
        r1 == r0 + r,
        s1 == s0 + su,
        m1 == m0 + m,
    ensures
        pre_ok(p, s, base + seg, c1, r1, s1, m1),
{
    let na = p.na as int;
    let f = pk(p, sh, k);
    assert(p.space * na <= 0x1000_0000) by (nonlinear_arith) requires p.space * (na + 1) <= 0x1000_0000, p.space >= 1, na >= 0;
    assert((base + len) * na == base * na + len * na) by (nonlinear_arith);
    assert forall|g: int| 0 <= g < base + len implies #[trigger] c1[g] as int == hcnt(p, s, g) by {
        if g >= base {
            assert(c1[g] == c[g - base]);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(g, seg, k, g - base);
            lemma_hpart(p, s, sh, k, g, 0);
        } else {
            assert(c1[g] == c0[g]);
        }
    }
    assert forall|g: int| 0 <= g < base + len && c1[g] > 0 implies s.contains(#[trigger] r1[g]) && hing(p, g, r1[g]) by {
        if g >= base {
            assert(c1[g] == c[g - base]);
            assert(r1[g] == r[g - base]);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(g, seg, k, g - base);
            lemma_hpart(p, s, sh, k, g, 0);
            lemma_filter_contains(s, f, r[g - base]);
        } else {
            assert(c1[g] == c0[g]);
            assert(r1[g] == r0[g]);
        }
    }
    assert forall|g: int, j: int| #![trigger s1[cix(g, j, na)]] #![trigger m1[cix(g, j, na)]]
        0 <= g < base + len && 0 <= j < na implies
        s1[cix(g, j, na)] as int == hsum(p, s, g, j) && m1[cix(g, j, na)] as int == hmsc(p, s, g, j) by {
        if g >= base {
            let gl = g - base;
            lemma_grid(gl, j, na, len);
            assert(cix(g, j, na) == base * na + cix(gl, j, na)) by (nonlinear_arith) requires g == base + gl;
            assert(s1[cix(g, j, na)] == su[cix(gl, j, na)]);
            assert(m1[cix(g, j, na)] == m[cix(gl, j, na)]);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(g, seg, k, gl);
            lemma_hpart(p, s, sh, k, g, j);
        } else {
            lemma_grid(g, j, na, base);
            assert(s1[cix(g, j, na)] == s0[cix(g, j, na)]);
            assert(m1[cix(g, j, na)] == m0[cix(g, j, na)]);
        }
    }
}

} // verus!
