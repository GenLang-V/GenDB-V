//! Dense block accumulation of the fused scan (`fused_scan_aggregation`, fast path, few groups): a block of rows `[b0, e0)` most of
//! whose rows pass the WHERE condition is evaluated on ALL its rows (contiguous column slices, no gather by row id:
//! `bounded_block_evaluation::eval64` in dense mode) and accumulated by masked sums.
//!
//! The dense groups of the block's rows go into a per-row group buffer `gf` whose unselected rows hold `space` (a
//! group no sum asks for): when every key is a dictionary key of the table they come from the block's contiguous
//! codes for all rows at once (`dict_keys`, one vectorizable pass per key) and are copied for the selected rows
//! (`dense_groups_k`); otherwise from the selected rows' keys (`computed_key_group_by::blk_keys`, `dense_groups`). One
//! branch-free pass with one counter per group gives the block's counts (`mcnt8`); each summed aggregate then takes
//! ONE pass over contiguous slots with one accumulator per group (`msum4` over the at most four groups present in
//! the block, else `msum8` over the whole space; the arguments' block bounds `|v| <= DBOUND` keep the `i64` partial
//! sums exact), and its largest scale is the aggregate's constant scale when the group has a row.
//!
//! Meaning: the masked sum of rows `b0 .. b0 + t` is `hsum` over `fsel_rows(kn, b0, b0 + t)` (one more row is pushed
//! exactly when it is selected, `lemma_filter_push`), so the whole block adds `hsum` over its selected rows `bl`.
use vstd::prelude::*;
use crate::spec::numeric::pow10;
use crate::agent::expressions::compiled_expressions::{ax_spec, AExpr, nx_wf, nx_spec, NTy};
use crate::agent::relations::inputs_and_tuples::NULL_ID;
use crate::agent::expressions::block_evaluation::BW;
use crate::agent::aggregation::dense::computed_key_group_by::{
    GPlan, al, asc, plan_wf, keys_good, gidx, kpre, lemma_kpre0, lemma_kstep, lemma_prodr_take, rads, lemma_kfin, good,
    blk_keys, nonull, checks_good, args_good
};
use crate::agent::aggregation::general_group_by::{lemma_grid, lemma_grid_inj};
use crate::agent::filters::scan_kernels::{Kern, rng, lemma_rng_push, acc_true};
use crate::agent::filters::block_selection::{fsel_rows, lemma_fsel_props, lemma_filter_push, fpass, lemma_fsel_empty};
use crate::agent::aggregation::scan::fused_scan_aggregation::{
    hing, ascale, plan_fast, afast, arg_ne, blk_hing, hcnt, hsum, lemma_hpush, lemma_hcnt_bound, lemma_hmerge, col_ok,
    col_frame, hmsc, lemma_frame_at, hacc_ok, hgood, lemma_col_at, lemma_hcol_noop, lemma_hmsc_nonneg
};
use crate::agent::aggregation::scan::interleaved_lane_sums::{LBUF, const_scale, lemma_hmsc_const, lemma_fast_scale};
use crate::agent::expressions::bounded_block_evaluation::{eval64, srow};
use crate::agent::aggregation::dense::dense_group_by::cix;
use crate::agent::support::checked_arithmetic::add_ck;
use crate::agent::relations::tuple_lists::{ids_tuple, ids_len_ok, rt};
use crate::agent::expressions::key_expressions::{KFn, kf_int, kf_wf};

verus! {

/// Largest group space accumulated densely (one accumulator per group in a pass).
pub const DSPACE: usize = 8;
/// Largest magnitude of a densely summed value: a block of `BW` of them stays inside `i64`.
pub const DBOUND: i128 = 0x1f_ffff_ffff_ffff;

pub open spec fn drow(b0: int, t: int) -> u32 {
    (b0 + t) as u32
}

/// `gf[t]`: the dense group of selected row `b0 + t` (good, below `space`), or `space` for a row not selected.
pub open spec fn dgroups_ok(p: GPlan, kn: Option<Kern>, b0: int, len: int, gf: Seq<i64>) -> bool {
    &&& gf.len() >= len
    &&& forall|t: int| 0 <= t < len ==> (acc_true(kn, drow(b0, t)) ==> 0 <= #[trigger] gf[t] < p.space
            && hing(p, gf[t] as int, drow(b0, t))) && (!acc_true(kn, drow(b0, t)) ==> gf[t] == p.space)
}

/// Every argument has a value on every row of the block; the summed ones are in `bv[j * BW + t]`, aligned, of the
/// aggregate's constant scale and at most `DBOUND` in magnitude.
pub open spec fn dvals_ok(p: GPlan, b0: int, len: int, bv: Seq<i64>) -> bool {
    &&& bv.len() >= p.na * BW
    &&& forall|t: int, j: int| 0 <= t < len && 0 <= j < p.na && p.ops@[j] != 0 ==>
            #[trigger] ax_spec(p.args@[j], rt(drow(b0, t))) is Some
    &&& forall|t: int, j: int| 0 <= t < len && 0 <= j < p.na && p.ops@[j] >= 2 ==>
            #[trigger] bv[j * BW + t] as int == al(p, j, rt(drow(b0, t))) && asc(p, j, rt(drow(b0, t))) == ascale(p, j)
            && -DBOUND <= bv[j * BW + t] <= DBOUND
}

/// The arguments on every row of `[b0, b0 + len)`, aggregate `j`'s values in `bv[j * BW ..]` (`false`: a row
/// without a value, an overflow, or a summed value beyond `DBOUND`).
#[verifier::spinoff_prover]
#[inline(never)]
fn dense_args(p: &GPlan, ids: &Vec<u32>, b0: usize, len: usize, sw: usize, bv: &mut Vec<i64>) -> (ok: bool)
    requires
        plan_wf(*p),
        plan_fast(*p, sw as int),
        len <= BW,
        b0 + len < NULL_ID,
        old(bv)@.len() == p.na * BW + sw,
    ensures
        final(bv)@.len() == old(bv)@.len(),
        ok ==> dvals_ok(*p, b0 as int, len as int, final(bv)@),
    no_unwind
{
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
            len <= BW,
            b0 + len < NULL_ID,
            blen == p.na * BW + sw,
            blen == old(bv)@.len(),
            bv@.len() == blen,
            j <= na,
            forall|t: int, q: int| 0 <= t < len && 0 <= q < j && p.ops@[q] != 0 ==>
                #[trigger] ax_spec(p.args@[q], rt(drow(b0 as int, t))) is Some,
            forall|t: int, q: int| 0 <= t < len && 0 <= q < j && p.ops@[q] >= 2 ==>
                #[trigger] bv@[q * BW + t] as int == al(*p, q, rt(drow(b0 as int, t)))
                && asc(*p, q, rt(drow(b0 as int, t))) == ascale(*p, q) && -DBOUND <= bv@[q * BW + t] <= DBOUND,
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
                    let m = match eval64(ne, ids, true, b0, len, bv, base) {
                        Some(m) => m,
                        None => { return false; },
                    };
                    if p.ops[j] >= 2 && m > DBOUND {
                        return false;
                    }
                    proof {
                        assert forall|t: int| 0 <= t < len implies #[trigger] nx_spec(*ne, rt(drow(b0 as int, t)))
                            == Some(bv@[base + t] as int) by {
                            assert(srow(ids@, true, b0 as int, t) == drow(b0 as int, t));
                        }
                        assert forall|t: int, q: int| 0 <= t < len && 0 <= q < j + 1 && p.ops@[q] != 0 implies
                            #[trigger] ax_spec(p.args@[q], rt(drow(b0 as int, t))) is Some by {
                            if q == j {
                                assert(nx_spec(*ne, rt(drow(b0 as int, t))) is Some);
                            }
                        }
                        assert forall|t: int, q: int| 0 <= t < len && 0 <= q < j + 1 && p.ops@[q] >= 2 implies
                            #[trigger] bv@[q * BW + t] as int == al(*p, q, rt(drow(b0 as int, t)))
                            && asc(*p, q, rt(drow(b0 as int, t))) == ascale(*p, q) && -DBOUND <= bv@[q * BW + t] <= DBOUND by {
                            if q < j {
                                assert(q * BW + BW <= j * BW) by (nonlinear_arith) requires q < j;
                                assert(bv@[q * BW + t] == b0v[q * BW + t]);
                            } else {
                                assert(nx_spec(*ne, rt(drow(b0 as int, t))) == Some(bv@[base + t] as int));
                                assert(-m <= bv@[base + t] <= m);
                                if p.ops@[q] == 3 {
                                    assert(*ty == NTy::Num(p.sc@[q]));
                                    assert(pow10(0) == 1) by (compute);
                                } else {
                                    assert(*ty == NTy::Int);
                                }
                            }
                        }
                    }
                },
                _ => { return false; },
            }
        }
        j = j + 1;
    }
    true
}

/// The dense groups of the block's rows from the selected rows `bl = xs[0 .. c]` and their groups `gix`.
#[verifier::spinoff_prover]
fn dense_groups(p: &GPlan, xs: &Vec<u32>, c: usize, gix: &Vec<usize>, b0: usize, len: usize, gf: &mut Vec<i64>,
    Ghost(kn): Ghost<Option<Kern>>, Ghost(bl): Ghost<Seq<u32>>)
    requires
        plan_wf(*p),
        p.space <= DSPACE,
        c <= xs@.len(),
        bl == xs@.subrange(0, c as int),
        bl == fsel_rows(kn, b0 as int, (b0 + len) as int),
        b0 + len < NULL_ID,
        len <= BW,
        blk_hing(*p, bl, gix@),
        old(gf)@.len() == LBUF,
    ensures
        final(gf)@.len() == LBUF,
        dgroups_ok(*p, kn, b0 as int, len as int, final(gf)@),
    no_unwind
{
    let sp = p.space as i64;
    let gl = gf.len();
    let xl = xs.len();
    let mut t: usize = 0;
    while t < len
        invariant
            gl == LBUF, gf@.len() == LBUF, len <= BW, t <= len, sp == p.space,
            forall|u: int| 0 <= u < t ==> #[trigger] gf@[u] == sp,
        decreases len - t,
    {
        gf[t] = sp;
        t = t + 1;
    }
    proof {
        lemma_fsel_props(kn, b0 as int, (b0 + len) as int);
    }
    let mut i: usize = 0;
    while i < c
        invariant
            plan_wf(*p),
            gl == LBUF, gf@.len() == LBUF, len <= BW, sp == p.space, p.space <= DSPACE,
            xl == xs@.len(), c <= xl, i <= c,
            bl == xs@.subrange(0, c as int),
            bl == fsel_rows(kn, b0 as int, (b0 + len) as int),
            b0 + len < NULL_ID,
            blk_hing(*p, bl, gix@),
            forall|i2: int| 0 <= i2 < bl.len() ==> b0 <= (#[trigger] bl[i2] as int) < b0 + len && acc_true(kn, bl[i2]),
            forall|u: int| 0 <= u < len ==> #[trigger] gf@[u] == sp
                || (acc_true(kn, drow(b0 as int, u)) && 0 <= gf@[u] < p.space && hing(*p, gf@[u] as int, drow(b0 as int, u))),
            forall|i2: int| 0 <= i2 < i ==> gf@[#[trigger] bl[i2] - b0] == gix@[i2] as int,
        decreases c - i,
    {
        let x = xs[i];
        proof {
            assert(bl[i as int] == x);
        }
        let u = (x as usize) - b0;
        let g = gix[i];
        proof {
            assert(g < p.space && hing(*p, g as int, x));
            assert(drow(b0 as int, u as int) == x);
        }
        gf[u] = g as i64;
        proof {
            assert forall|i2: int| 0 <= i2 < i + 1 implies gf@[#[trigger] bl[i2] - b0] == gix@[i2] as int by {
                if i2 < i && bl[i2] == x {
                    // one row, one group
                    assert(hing(*p, gix@[i2] as int, x));
                }
            }
        }
        i = i + 1;
    }
    proof {
        assert forall|u: int| 0 <= u < len implies (acc_true(kn, drow(b0 as int, u)) ==> 0 <= #[trigger] gf@[u] < p.space
            && hing(*p, gf@[u] as int, drow(b0 as int, u))) && (!acc_true(kn, drow(b0 as int, u)) ==> gf@[u] == p.space) by {
            let x = drow(b0 as int, u);
            if acc_true(kn, x) {
                assert(b0 <= x < b0 + len);
                assert(fsel_rows(kn, b0 as int, (b0 + len) as int).contains(x));
                let i2 = choose|i2: int| 0 <= i2 < bl.len() && bl[i2] == x;
                assert(bl[i2] - b0 == u);
                assert(gf@[bl[i2] - b0] == gix@[i2] as int);
                assert(gix@[i2] < p.space && hing(*p, gix@[i2] as int, bl[i2]));
            }
        }
    }
}

// =========================================================================================== keys from contiguous codes

/// Slots `BW + t` of `gf` hold the dense group of every row `b0 + t` of the block (all its keys good).
pub open spec fn dkeys_ok(p: GPlan, b0: int, len: int, gf: Seq<i64>) -> bool {
    &&& gf.len() == LBUF
    &&& forall|t: int| 0 <= t < len ==> keys_good(p, rt(drow(b0, t))) && #[trigger] gf[BW + t] as int == gidx(p, rt(drow(b0, t)))
            && 0 <= gf[BW + t] < p.space
}

/// When every key is a dictionary key of the table (input 0): the dense group of every row of the block into
/// `gf[BW + t]`, from the block's contiguous codes, one branch-free pass per key (`false`: another key, or a code
/// outside its key's range).
#[verifier::spinoff_prover]
#[inline(never)]
fn dict_keys(p: &GPlan, b0: usize, len: usize, gf: &mut Vec<i64>) -> (ok: bool)
    requires
        plan_wf(*p),
        len <= BW,
        b0 + len < NULL_ID,
        old(gf)@.len() == LBUF,
    ensures
        final(gf)@.len() == LBUF,
        ok ==> dkeys_ok(*p, b0 as int, len as int, final(gf)@),
    no_unwind
{
    let mut t: usize = 0;
    while t < len
        invariant
            plan_wf(*p), len <= BW, gf@.len() == LBUF, t <= len,
            forall|u: int| 0 <= u < t ==> #[trigger] kpre(*p, rt(drow(b0 as int, u)), 0, gf@[BW + u] as int),
        decreases len - t,
    {
        proof {
            lemma_kpre0(*p, rt(drow(b0 as int, t as int)));
        }
        gf[BW + t] = 0;
        t = t + 1;
    }
    let nk = p.nk;
    let mut q: usize = 0;
    while q < nk
        invariant
            plan_wf(*p), len <= BW, b0 + len < NULL_ID, gf@.len() == LBUF, nk == p.nk, q <= nk,
            forall|u: int| 0 <= u < len ==> #[trigger] kpre(*p, rt(drow(b0 as int, u)), q as int, gf@[BW + u] as int),
        decreases nk - q,
    {
        let (codes, cl): (&'static [u8], usize) = match &p.keys[q] {
            KFn::Dict { k, codes, len: cl, .. } => {
                if *k != 0 {
                    return false;
                }
                (*codes, *cl)
            },
            _ => { return false; },
        };
        proof {
            assert(kf_wf(p.keys@[q as int]));
        }
        if b0 + len > cl {
            return false;
        }
        let lo = p.lo[q];
        let rd = p.rad[q];
        if lo < -0x1_0000_0000 || lo > 0x1_0000_0000 || rd > DSPACE {
            return false;
        }
        let lo64 = lo as i64;
        let rd64 = rd as i64;
        // the block's codes as a slice of its length (no per-row bounds test)
        let (h, _) = codes.split_at(b0 + len);
        let (_, cs) = h.split_at(b0);
        let ghost g0 = gf@;
        // the number of rows whose code is out of range (a counter, not a flag: the loop vectorizes)
        let mut bad: usize = 0;
        let mut t: usize = 0;
        while t < len
            invariant
                plan_wf(*p), len <= BW, b0 + len < NULL_ID, gf@.len() == LBUF, nk == p.nk, q < nk,
                p.keys@[q as int] matches KFn::Dict { k: k2, codes: c2, len: l2, .. } && k2 == 0 && c2 == codes && l2 == cl,
                codes@.len() == cl, b0 + len <= cl,
                cs@ == codes@.subrange(b0 as int, (b0 + len) as int),
                lo == p.lo@[q as int], lo64 as int == lo as int, -0x1_0000_0000 <= lo <= 0x1_0000_0000,
                rd == p.rad@[q as int], rd64 as int == rd as int, rd <= DSPACE,
                g0.len() == LBUF,
                t <= len,
                bad <= t,
                forall|u: int| 0 <= u < len ==> #[trigger] kpre(*p, rt(drow(b0 as int, u)), q as int, g0[BW + u] as int),
                forall|u: int| t <= u < len ==> #[trigger] gf@[BW + u] == g0[BW + u],
                bad == 0 ==> forall|u: int| 0 <= u < t ==> #[trigger] kpre(*p, rt(drow(b0 as int, u)), q + 1, gf@[BW + u] as int),
            decreases len - t,
        {
            let x = cs[t] as i64;
            let d = x - lo64;
            let okd = (0 <= d) == (d < rd64);
            let g = gf[BW + t];
            let ghost row = rt(drow(b0 as int, t as int));
            proof {
                assert(row[0] == (b0 + t) as u32);
                assert(cs@[t as int] == codes@[b0 + t]);
                assert(kf_int(p.keys@[q as int], row) == Some(codes@[b0 + t] as int));
                assert(kpre(*p, row, q as int, g as int));
                if okd {
                    lemma_kstep(*p, row, q as int, g as int, x as int);
                    assert(0 <= g);
                    assert(0 <= g * rd64) by (nonlinear_arith) requires 0 <= g, 0 <= rd64;
                }
            }
            let ng: i64 = if okd { g * rd64 + d } else { 0 };
            let ghost before = gf@;
            gf[BW + t] = ng;
            bad = bad + if okd { 0usize } else { 1usize };
            proof {
                assert forall|u: int| t + 1 <= u < len implies #[trigger] gf@[BW + u] == g0[BW + u] by {
                    assert(gf@[BW + u] == before[BW + u]);
                }
                if bad == 0 {
                    assert forall|u: int| 0 <= u < t + 1 implies #[trigger] kpre(*p, rt(drow(b0 as int, u)), q + 1, gf@[BW + u] as int) by {
                        if u < t {
                            assert(gf@[BW + u] == before[BW + u]);
                        }
                    }
                }
            }
            t = t + 1;
        }
        if bad != 0 {
            return false;
        }
        q = q + 1;
    }
    proof {
        lemma_prodr_take(rads(*p), p.nk as int);
        assert(rads(*p).take(p.nk as int) =~= rads(*p));
        assert forall|t: int| 0 <= t < len implies keys_good(*p, rt(drow(b0 as int, t)))
            && #[trigger] gf@[BW + t] as int == gidx(*p, rt(drow(b0 as int, t))) && 0 <= gf@[BW + t] < p.space by {
            assert(kpre(*p, rt(drow(b0 as int, t)), p.nk as int, gf@[BW + t] as int));
            lemma_kfin(*p, rt(drow(b0 as int, t)), gf@[BW + t] as int);
        }
    }
    true
}

/// The dense groups of the block's rows from the groups of all its rows (`gf[BW + t]`, `dict_keys`) and its
/// selected rows `bl = xs[0 .. c]`.
#[verifier::spinoff_prover]
#[inline(never)]
fn dense_groups_k(p: &GPlan, xs: &Vec<u32>, c: usize, b0: usize, len: usize, gf: &mut Vec<i64>,
    Ghost(kn): Ghost<Option<Kern>>, Ghost(bl): Ghost<Seq<u32>>)
    requires
        plan_wf(*p),
        p.space <= DSPACE,
        c <= xs@.len(),
        bl == xs@.subrange(0, c as int),
        bl == fsel_rows(kn, b0 as int, (b0 + len) as int),
        b0 + len < NULL_ID,
        len <= BW,
        dkeys_ok(*p, b0 as int, len as int, old(gf)@),
        forall|t: int| 0 <= t < len ==> #[trigger] good(*p, rt(drow(b0 as int, t))),
    ensures
        final(gf)@.len() == LBUF,
        dgroups_ok(*p, kn, b0 as int, len as int, final(gf)@),
    no_unwind
{
    let sp = p.space as i64;
    let ghost g0 = gf@;
    let mut t: usize = 0;
    while t < len
        invariant
            gf@.len() == LBUF, g0.len() == LBUF, len <= BW, t <= len, sp == p.space,
            forall|u: int| 0 <= u < t ==> #[trigger] gf@[u] == sp,
            forall|u: int| BW <= u < LBUF ==> #[trigger] gf@[u] == g0[u],
        decreases len - t,
    {
        gf[t] = sp;
        t = t + 1;
    }
    proof {
        lemma_fsel_props(kn, b0 as int, (b0 + len) as int);
    }
    let mut i: usize = 0;
    while i < c
        invariant
            plan_wf(*p),
            gf@.len() == LBUF, g0.len() == LBUF, len <= BW, sp == p.space, p.space <= DSPACE,
            c <= xs@.len(), i <= c,
            bl == xs@.subrange(0, c as int),
            b0 + len < NULL_ID,
            forall|i2: int| 0 <= i2 < bl.len() ==> b0 <= (#[trigger] bl[i2] as int) < b0 + len && acc_true(kn, bl[i2]),
            forall|u: int| BW <= u < LBUF ==> #[trigger] gf@[u] == g0[u],
            forall|u: int| 0 <= u < len ==> #[trigger] gf@[u] == sp || (gf@[u] == g0[BW + u] && acc_true(kn, drow(b0 as int, u))),
            forall|i2: int| 0 <= i2 < i ==> gf@[#[trigger] bl[i2] - b0] == g0[BW + bl[i2] - b0],
        decreases c - i,
    {
        let x = xs[i];
        proof {
            assert(bl[i as int] == x);
        }
        let u = (x as usize) - b0;
        let g = gf[BW + u];
        let ghost before = gf@;
        gf[u] = g;
        proof {
            assert(drow(b0 as int, u as int) == x);
            assert forall|u2: int| BW <= u2 < LBUF implies #[trigger] gf@[u2] == g0[u2] by {
                assert(gf@[u2] == before[u2]);
            }
            assert forall|u2: int| 0 <= u2 < len implies #[trigger] gf@[u2] == sp
                || (gf@[u2] == g0[BW + u2] && acc_true(kn, drow(b0 as int, u2))) by {
                if u2 != u {
                    assert(gf@[u2] == before[u2]);
                }
            }
            assert forall|i2: int| 0 <= i2 < i + 1 implies gf@[#[trigger] bl[i2] - b0] == g0[BW + bl[i2] - b0] by {
                if i2 < i && bl[i2] != x {
                    assert(gf@[bl[i2] - b0] == before[bl[i2] - b0]);
                }
            }
        }
        i = i + 1;
    }
    proof {
        assert forall|u: int| 0 <= u < len implies (acc_true(kn, drow(b0 as int, u)) ==> 0 <= #[trigger] gf@[u] < p.space
            && hing(*p, gf@[u] as int, drow(b0 as int, u))) && (!acc_true(kn, drow(b0 as int, u)) ==> gf@[u] == p.space) by {
            let x = drow(b0 as int, u);
            assert(g0[BW + u] as int == gidx(*p, rt(x)) && 0 <= g0[BW + u] < p.space);
            assert(good(*p, rt(x)));
            if acc_true(kn, x) {
                assert(b0 <= x < b0 + len);
                assert(fsel_rows(kn, b0 as int, (b0 + len) as int).contains(x));
                let i2 = choose|i2: int| 0 <= i2 < bl.len() && bl[i2] == x;
                assert(bl[i2] - b0 == u);
                assert(gf@[bl[i2] - b0] == g0[BW + bl[i2] - b0]);
            }
        }
    }
}

// =========================================================================================== one pass per aggregate

proof fn lemma_mstep(p: GPlan, kn: Option<Kern>, b0: int, len: int, t: int, j: int, gf: Seq<i64>, bv: Seq<i64>, g: int)
    requires
        plan_wf(p),
        0 <= b0,
        0 <= t < len,
        len <= BW,
        b0 + len < NULL_ID,
        0 <= g < p.space,
        dgroups_ok(p, kn, b0, len, gf),
    ensures
        hcnt(p, fsel_rows(kn, b0, b0 + t + 1), g) == hcnt(p, fsel_rows(kn, b0, b0 + t), g) + if gf[t] == g { 1int } else { 0int },
        (0 <= j < p.na && p.ops@[j] >= 2 && dvals_ok(p, b0, len, bv)) ==>
            hsum(p, fsel_rows(kn, b0, b0 + t + 1), g, j) == hsum(p, fsel_rows(kn, b0, b0 + t), g, j)
                + if gf[t] == g { bv[j * BW + t] as int } else { 0int },
{
    let row = drow(b0, t);
    let s = fsel_rows(kn, b0, b0 + t);
    lemma_rng_push(b0, b0 + t);
    lemma_filter_push(rng(b0, b0 + t), (b0 + t) as u32, fpass(kn));
    assert((b0 + t) as u32 == row);
    lemma_hpush(p, s, row, g, j);
    if acc_true(kn, row) {
        assert(fsel_rows(kn, b0, b0 + t + 1) == s.push(row));
        assert(hing(p, gf[t] as int, row));
        if 0 <= j < p.na && p.ops@[j] >= 2 && dvals_ok(p, b0, len, bv) {
            assert(bv[j * BW + t] as int == al(p, j, rt(row)));
        }
    } else {
        assert(fsel_rows(kn, b0, b0 + t + 1) == s);
        assert(gf[t] == p.space);
    }
}

/// Accumulator `a` of group `g` after `t` rows of the block: aggregate `j`'s sum (for a group of the space), and
/// its magnitude bound.
pub open spec fn mpart(p: GPlan, kn: Option<Kern>, b0: int, t: int, j: int, g: int, a: i64) -> bool {
    &&& g < p.space ==> a as int == hsum(p, fsel_rows(kn, b0, b0 + t), g, j)
    &&& -(t * DBOUND) <= a <= t * DBOUND
}

proof fn lemma_mpart_step(p: GPlan, kn: Option<Kern>, b0: int, len: int, t: int, j: int, gf: Seq<i64>, bv: Seq<i64>,
    g: int, a: i64)
    requires
        plan_wf(p),
        0 <= b0,
        0 <= t < len,
        len <= BW,
        b0 + len < NULL_ID,
        0 <= g,
        0 <= j < p.na,
        p.ops@[j] >= 2,
        dgroups_ok(p, kn, b0, len, gf),
        dvals_ok(p, b0, len, bv),
        mpart(p, kn, b0, t, j, g, a),
    ensures
        ({
            let a2 = a as int + if gf[t] as int == g { bv[j * BW + t] as int } else { 0int };
            &&& -((t + 1) * DBOUND) <= a2 <= (t + 1) * DBOUND
            &&& (t + 1) * DBOUND <= 0x7fff_ffff_ffff_ffff
            &&& g < p.space ==> a2 == hsum(p, fsel_rows(kn, b0, b0 + t + 1), g, j)
        }),
{
    if g < p.space {
        lemma_mstep(p, kn, b0, len, t, j, gf, bv, g);
    }
    assert(-DBOUND <= bv[j * BW + t] <= DBOUND);
    assert(t * DBOUND + DBOUND == (t + 1) * DBOUND) by (nonlinear_arith);
    assert((t + 1) * DBOUND <= 1024 * DBOUND) by (nonlinear_arith) requires t < 1024;
}

/// Count `a` of group `g` after `t` rows of the block.
pub open spec fn cpart(p: GPlan, kn: Option<Kern>, b0: int, t: int, g: int, a: i64) -> bool {
    &&& g < p.space ==> a as int == hcnt(p, fsel_rows(kn, b0, b0 + t), g)
    &&& 0 <= a <= t
}

proof fn lemma_cpart_step(p: GPlan, kn: Option<Kern>, b0: int, len: int, t: int, gf: Seq<i64>, g: int, a: i64)
    requires
        plan_wf(p),
        0 <= b0,
        0 <= t < len,
        len <= BW,
        b0 + len < NULL_ID,
        0 <= g,
        dgroups_ok(p, kn, b0, len, gf),
        cpart(p, kn, b0, t, g, a),
    ensures
        ({
            let a2 = a as int + if gf[t] as int == g { 1int } else { 0int };
            &&& 0 <= a2 <= t + 1
            &&& g < p.space ==> a2 == hcnt(p, fsel_rows(kn, b0, b0 + t + 1), g)
        }),
{
    if g < p.space {
        lemma_mstep(p, kn, b0, len, t, 0, gf, Seq::<i64>::empty(), g);
    }
}

/// The counts of the block's selected rows per group (`out[g]`), in one branch-free pass with one counter per
/// group of the space (at most `DSPACE`).
#[verifier::spinoff_prover]
#[inline(never)]
fn mcnt8(p: &GPlan, gf: &Vec<i64>, b0: usize, len: usize, out: &mut Vec<i128>, Ghost(kn): Ghost<Option<Kern>>)
    requires
        plan_wf(*p),
        p.space <= DSPACE,
        len <= BW,
        b0 + len < NULL_ID,
        dgroups_ok(*p, kn, b0 as int, len as int, gf@),
        old(out)@.len() >= 16,
    ensures
        final(out)@.len() == old(out)@.len(),
        forall|g: int| 0 <= g < p.space ==> #[trigger] final(out)@[g] as int == hcnt(*p, fsel_rows(kn, b0 as int, (b0 + len) as int), g),
    no_unwind
{
    proof {
        lemma_fsel_empty(kn, b0 as int);
    }
    let mut a0: i64 = 0;
    let mut a1: i64 = 0;
    let mut a2: i64 = 0;
    let mut a3: i64 = 0;
    let mut a4: i64 = 0;
    let mut a5: i64 = 0;
    let mut a6: i64 = 0;
    let mut a7: i64 = 0;
    let gl = gf.len();
    let mut t: usize = 0;
    while t < len
        invariant
            plan_wf(*p), len <= BW, b0 + len < NULL_ID, gl == gf@.len(),
            dgroups_ok(*p, kn, b0 as int, len as int, gf@),
            t <= len,
            cpart(*p, kn, b0 as int, t as int, 0, a0), cpart(*p, kn, b0 as int, t as int, 1, a1),
            cpart(*p, kn, b0 as int, t as int, 2, a2), cpart(*p, kn, b0 as int, t as int, 3, a3),
            cpart(*p, kn, b0 as int, t as int, 4, a4), cpart(*p, kn, b0 as int, t as int, 5, a5),
            cpart(*p, kn, b0 as int, t as int, 6, a6), cpart(*p, kn, b0 as int, t as int, 7, a7),
        decreases len - t,
    {
        let x = gf[t];
        proof {
            lemma_cpart_step(*p, kn, b0 as int, len as int, t as int, gf@, 0, a0);
            lemma_cpart_step(*p, kn, b0 as int, len as int, t as int, gf@, 1, a1);
            lemma_cpart_step(*p, kn, b0 as int, len as int, t as int, gf@, 2, a2);
            lemma_cpart_step(*p, kn, b0 as int, len as int, t as int, gf@, 3, a3);
            lemma_cpart_step(*p, kn, b0 as int, len as int, t as int, gf@, 4, a4);
            lemma_cpart_step(*p, kn, b0 as int, len as int, t as int, gf@, 5, a5);
            lemma_cpart_step(*p, kn, b0 as int, len as int, t as int, gf@, 6, a6);
            lemma_cpart_step(*p, kn, b0 as int, len as int, t as int, gf@, 7, a7);
        }
        a0 = a0 + if x == 0 { 1i64 } else { 0i64 };
        a1 = a1 + if x == 1 { 1i64 } else { 0i64 };
        a2 = a2 + if x == 2 { 1i64 } else { 0i64 };
        a3 = a3 + if x == 3 { 1i64 } else { 0i64 };
        a4 = a4 + if x == 4 { 1i64 } else { 0i64 };
        a5 = a5 + if x == 5 { 1i64 } else { 0i64 };
        a6 = a6 + if x == 6 { 1i64 } else { 0i64 };
        a7 = a7 + if x == 7 { 1i64 } else { 0i64 };
        t = t + 1;
    }
    out[0] = a0 as i128;
    out[1] = a1 as i128;
    out[2] = a2 as i128;
    out[3] = a3 as i128;
    out[4] = a4 as i128;
    out[5] = a5 as i128;
    out[6] = a6 as i128;
    out[7] = a7 as i128;
    proof {
        assert forall|g: int| 0 <= g < p.space implies #[trigger] out@[g] as int == hcnt(*p, fsel_rows(kn, b0 as int, (b0 + len) as int), g) by {
            if g == 0 {} else if g == 1 {} else if g == 2 {} else if g == 3 {} else if g == 4 {} else if g == 5 {} else if g == 6 {} else {}
        }
    }
}

/// The sums of aggregate `j`'s values over the block's selected rows per group (`out[8 + g]`), in one branch-free
/// pass with one accumulator per group of the space (at most `DSPACE`; the arguments' block bound keeps them
/// exact in `i64`).
#[verifier::spinoff_prover]
#[inline(never)]
fn msum8(p: &GPlan, j: usize, gf: &Vec<i64>, bv: &Vec<i64>, b0: usize, len: usize, out: &mut Vec<i128>,
    Ghost(kn): Ghost<Option<Kern>>)
    requires
        plan_wf(*p),
        p.space <= DSPACE,
        j < p.na,
        p.ops@[j as int] >= 2,
        len <= BW,
        b0 + len < NULL_ID,
        dgroups_ok(*p, kn, b0 as int, len as int, gf@),
        dvals_ok(*p, b0 as int, len as int, bv@),
        old(out)@.len() >= 16,
    ensures
        final(out)@.len() == old(out)@.len(),
        forall|g: int| 0 <= g < p.space ==> #[trigger] final(out)@[8 + g] as int
            == hsum(*p, fsel_rows(kn, b0 as int, (b0 + len) as int), g, j as int),
    no_unwind
{
    let na = p.na;
    proof {
        assert(na * BW < 0x1000_0000) by (nonlinear_arith) requires na < 0x1000;
        assert(j * BW + BW <= na * BW) by (nonlinear_arith) requires j < na;
        lemma_fsel_empty(kn, b0 as int);
    }
    let base = j * BW;
    let mut a0: i64 = 0;
    let mut a1: i64 = 0;
    let mut a2: i64 = 0;
    let mut a3: i64 = 0;
    let mut a4: i64 = 0;
    let mut a5: i64 = 0;
    let mut a6: i64 = 0;
    let mut a7: i64 = 0;
    let gl = gf.len();
    let vl = bv.len();
    let mut t: usize = 0;
    while t < len
        invariant
            plan_wf(*p), j < p.na, p.ops@[j as int] >= 2, base == j * BW, base + BW <= p.na * BW,
            len <= BW, b0 + len < NULL_ID, gl == gf@.len(), vl == bv@.len(),
            dgroups_ok(*p, kn, b0 as int, len as int, gf@),
            dvals_ok(*p, b0 as int, len as int, bv@),
            t <= len,
            mpart(*p, kn, b0 as int, t as int, j as int, 0, a0), mpart(*p, kn, b0 as int, t as int, j as int, 1, a1),
            mpart(*p, kn, b0 as int, t as int, j as int, 2, a2), mpart(*p, kn, b0 as int, t as int, j as int, 3, a3),
            mpart(*p, kn, b0 as int, t as int, j as int, 4, a4), mpart(*p, kn, b0 as int, t as int, j as int, 5, a5),
            mpart(*p, kn, b0 as int, t as int, j as int, 6, a6), mpart(*p, kn, b0 as int, t as int, j as int, 7, a7),
        decreases len - t,
    {
        let x = gf[t];
        let v = bv[base + t];
        proof {
            lemma_mpart_step(*p, kn, b0 as int, len as int, t as int, j as int, gf@, bv@, 0, a0);
            lemma_mpart_step(*p, kn, b0 as int, len as int, t as int, j as int, gf@, bv@, 1, a1);
            lemma_mpart_step(*p, kn, b0 as int, len as int, t as int, j as int, gf@, bv@, 2, a2);
            lemma_mpart_step(*p, kn, b0 as int, len as int, t as int, j as int, gf@, bv@, 3, a3);
            lemma_mpart_step(*p, kn, b0 as int, len as int, t as int, j as int, gf@, bv@, 4, a4);
            lemma_mpart_step(*p, kn, b0 as int, len as int, t as int, j as int, gf@, bv@, 5, a5);
            lemma_mpart_step(*p, kn, b0 as int, len as int, t as int, j as int, gf@, bv@, 6, a6);
            lemma_mpart_step(*p, kn, b0 as int, len as int, t as int, j as int, gf@, bv@, 7, a7);
        }
        a0 = a0 + if x == 0 { v } else { 0i64 };
        a1 = a1 + if x == 1 { v } else { 0i64 };
        a2 = a2 + if x == 2 { v } else { 0i64 };
        a3 = a3 + if x == 3 { v } else { 0i64 };
        a4 = a4 + if x == 4 { v } else { 0i64 };
        a5 = a5 + if x == 5 { v } else { 0i64 };
        a6 = a6 + if x == 6 { v } else { 0i64 };
        a7 = a7 + if x == 7 { v } else { 0i64 };
        t = t + 1;
    }
    out[8] = a0 as i128;
    out[9] = a1 as i128;
    out[10] = a2 as i128;
    out[11] = a3 as i128;
    out[12] = a4 as i128;
    out[13] = a5 as i128;
    out[14] = a6 as i128;
    out[15] = a7 as i128;
    proof {
        assert forall|g: int| 0 <= g < p.space implies #[trigger] out@[8 + g] as int
            == hsum(*p, fsel_rows(kn, b0 as int, (b0 + len) as int), g, j as int) by {
            if g == 0 {} else if g == 1 {} else if g == 2 {} else if g == 3 {} else if g == 4 {} else if g == 5 {} else if g == 6 {} else {}
        }
    }
}

/// The entry of a group selection that names no group (above every group and `space`).
pub const PADG: i64 = 9;

/// Four entries `gs`, each a group of the space or `PADG`, naming every group with a row of `bl`.
pub open spec fn gsel_ok(p: GPlan, bl: Seq<u32>, gs: (i64, i64, i64, i64)) -> bool {
    &&& 0 <= gs.0 < p.space || gs.0 == PADG
    &&& 0 <= gs.1 < p.space || gs.1 == PADG
    &&& 0 <= gs.2 < p.space || gs.2 == PADG
    &&& 0 <= gs.3 < p.space || gs.3 == PADG
    &&& forall|g: int| 0 <= g < p.space && #[trigger] hcnt(p, bl, g) > 0 ==>
            g == gs.0 as int || g == gs.1 as int || g == gs.2 as int || g == gs.3 as int
}

proof fn lemma_hsum_zero(p: GPlan, s: Seq<u32>, g: int, j: int)
    requires hcnt(p, s, g) == 0,
    ensures hsum(p, s, g, j) == 0,
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_hcnt_bound(p, s.drop_last(), g);
        lemma_hsum_zero(p, s.drop_last(), g, j);
    }
}

/// The groups with a row in the block (their counts `out[g]`), when there are at most four (`None`: more).
fn pick4(p: &GPlan, out: &Vec<i128>, Ghost(bl): Ghost<Seq<u32>>) -> (r: Option<(i64, i64, i64, i64)>)
    requires
        plan_wf(*p),
        p.space <= DSPACE,
        out@.len() >= 16,
        forall|g: int| 0 <= g < p.space ==> #[trigger] out@[g] as int == hcnt(*p, bl, g),
    ensures
        r matches Some(gs) ==> gsel_ok(*p, bl, gs),
    no_unwind
{
    let space = p.space;
    let mut g0: i64 = PADG;
    let mut g1: i64 = PADG;
    let mut g2: i64 = PADG;
    let mut g3: i64 = PADG;
    let mut np: usize = 0;
    let mut g: usize = 0;
    while g < space
        invariant
            space == p.space, space <= DSPACE, out@.len() >= 16, g <= space, np <= g,
            forall|g4: int| 0 <= g4 < p.space ==> #[trigger] out@[g4] as int == hcnt(*p, bl, g4),
            0 <= g0 < p.space || g0 == PADG,
            0 <= g1 < p.space || g1 == PADG,
            0 <= g2 < p.space || g2 == PADG,
            0 <= g3 < p.space || g3 == PADG,
            np <= 4 ==> forall|g4: int| 0 <= g4 < g && #[trigger] hcnt(*p, bl, g4) > 0 ==>
                g4 == g0 as int || g4 == g1 as int || g4 == g2 as int || g4 == g3 as int,
            np < 1 ==> g0 == PADG,
            np < 2 ==> g1 == PADG,
            np < 3 ==> g2 == PADG,
            np < 4 ==> g3 == PADG,
        decreases space - g,
    {
        if out[g] > 0 {
            if np == 0 {
                g0 = g as i64;
            } else if np == 1 {
                g1 = g as i64;
            } else if np == 2 {
                g2 = g as i64;
            } else if np == 3 {
                g3 = g as i64;
            }
            np = np + 1;
        }
        g = g + 1;
    }
    if np > 4 {
        return None;
    }
    Some((g0, g1, g2, g3))
}

/// `msum8` for at most four groups `gs` naming every group with a row in the block (one compare per group and
/// row, a quarter of `msum8`'s for a space of eight); the other groups sum nothing.
#[verifier::spinoff_prover]
#[inline(never)]
fn msum4(p: &GPlan, j: usize, gs: (i64, i64, i64, i64), gf: &Vec<i64>, bv: &Vec<i64>, b0: usize, len: usize,
    out: &mut Vec<i128>, Ghost(kn): Ghost<Option<Kern>>)
    requires
        plan_wf(*p),
        p.space <= DSPACE,
        j < p.na,
        p.ops@[j as int] >= 2,
        len <= BW,
        b0 + len < NULL_ID,
        dgroups_ok(*p, kn, b0 as int, len as int, gf@),
        dvals_ok(*p, b0 as int, len as int, bv@),
        gsel_ok(*p, fsel_rows(kn, b0 as int, (b0 + len) as int), gs),
        old(out)@.len() >= 16,
    ensures
        final(out)@.len() == old(out)@.len(),
        forall|g: int| 0 <= g < p.space ==> #[trigger] final(out)@[8 + g] as int
            == hsum(*p, fsel_rows(kn, b0 as int, (b0 + len) as int), g, j as int),
    no_unwind
{
    let na = p.na;
    proof {
        assert(na * BW < 0x1000_0000) by (nonlinear_arith) requires na < 0x1000;
        assert(j * BW + BW <= na * BW) by (nonlinear_arith) requires j < na;
        lemma_fsel_empty(kn, b0 as int);
    }
    let base = j * BW;
    let (g0, g1, g2, g3) = gs;
    let mut a0: i64 = 0;
    let mut a1: i64 = 0;
    let mut a2: i64 = 0;
    let mut a3: i64 = 0;
    let gl = gf.len();
    let vl = bv.len();
    let mut t: usize = 0;
    while t < len
        invariant
            plan_wf(*p), j < p.na, p.ops@[j as int] >= 2, base == j * BW, base + BW <= p.na * BW,
            len <= BW, b0 + len < NULL_ID, gl == gf@.len(), vl == bv@.len(),
            dgroups_ok(*p, kn, b0 as int, len as int, gf@),
            dvals_ok(*p, b0 as int, len as int, bv@),
            0 <= g0, 0 <= g1, 0 <= g2, 0 <= g3,
            t <= len,
            mpart(*p, kn, b0 as int, t as int, j as int, g0 as int, a0),
            mpart(*p, kn, b0 as int, t as int, j as int, g1 as int, a1),
            mpart(*p, kn, b0 as int, t as int, j as int, g2 as int, a2),
            mpart(*p, kn, b0 as int, t as int, j as int, g3 as int, a3),
        decreases len - t,
    {
        let x = gf[t];
        let v = bv[base + t];
        proof {
            lemma_mpart_step(*p, kn, b0 as int, len as int, t as int, j as int, gf@, bv@, g0 as int, a0);
            lemma_mpart_step(*p, kn, b0 as int, len as int, t as int, j as int, gf@, bv@, g1 as int, a1);
            lemma_mpart_step(*p, kn, b0 as int, len as int, t as int, j as int, gf@, bv@, g2 as int, a2);
            lemma_mpart_step(*p, kn, b0 as int, len as int, t as int, j as int, gf@, bv@, g3 as int, a3);
        }
        a0 = a0 + if x == g0 { v } else { 0i64 };
        a1 = a1 + if x == g1 { v } else { 0i64 };
        a2 = a2 + if x == g2 { v } else { 0i64 };
        a3 = a3 + if x == g3 { v } else { 0i64 };
        t = t + 1;
    }
    let ghost bl = fsel_rows(kn, b0 as int, (b0 + len) as int);
    let space = p.space;
    let mut g: usize = 0;
    while g < space
        invariant
            space == p.space, space <= DSPACE, g <= space, out@.len() == old(out)@.len(), old(out)@.len() >= 16,
            len <= BW, b0 + len < NULL_ID, bl == fsel_rows(kn, b0 as int, (b0 + len) as int),
            gsel_ok(*p, bl, (g0, g1, g2, g3)),
            mpart(*p, kn, b0 as int, len as int, j as int, g0 as int, a0),
            mpart(*p, kn, b0 as int, len as int, j as int, g1 as int, a1),
            mpart(*p, kn, b0 as int, len as int, j as int, g2 as int, a2),
            mpart(*p, kn, b0 as int, len as int, j as int, g3 as int, a3),
            forall|g4: int| 0 <= g4 < g ==> #[trigger] out@[8 + g4] as int == hsum(*p, bl, g4, j as int),
        decreases space - g,
    {
        let gg = g as i64;
        let y: i64 = if gg == g0 { a0 } else if gg == g1 { a1 } else if gg == g2 { a2 } else if gg == g3 { a3 } else { 0 };
        proof {
            assert(fsel_rows(kn, b0 as int, b0 as int + len as int) == bl);
            if gg == g0 {
                assert(y == a0);
                assert(g0 as int == g as int);
                assert(a0 as int == hsum(*p, bl, g0 as int, j as int));
            } else if gg == g1 {
                assert(y == a1);
                assert(g1 as int == g as int);
                assert(a1 as int == hsum(*p, bl, g1 as int, j as int));
            } else if gg == g2 {
                assert(y == a2);
                assert(g2 as int == g as int);
                assert(a2 as int == hsum(*p, bl, g2 as int, j as int));
            } else if gg == g3 {
                assert(y == a3);
                assert(g3 as int == g as int);
                assert(a3 as int == hsum(*p, bl, g3 as int, j as int));
            } else {
                lemma_hcnt_bound(*p, bl, g as int);
                if hcnt(*p, bl, g as int) > 0 {
                    assert(false);
                }
                lemma_hsum_zero(*p, bl, g as int, j as int);
                assert(y == 0);
            }
            assert(y as int == hsum(*p, bl, g as int, j as int));
        }
        let ghost before = out@;
        out[8 + g] = y as i128;
        proof {
            assert forall|g4: int| 0 <= g4 < g + 1 implies #[trigger] out@[8 + g4] as int == hsum(*p, bl, g4, j as int) by {
                if g4 < g {
                    assert(out@[8 + g4] == before[8 + g4]);
                }
            }
        }
        g = g + 1;
    }
}

fn find_group(gf: &Vec<i64>, len: usize, g: i64) -> (r: Option<usize>)
    requires len <= gf@.len(),
    ensures r matches Some(t) ==> t < len && gf@[t as int] == g,
    no_unwind
{
    let mut t: usize = 0;
    while t < len
        invariant len <= gf@.len(), t <= len,
        decreases len - t,
    {
        if gf[t] == g {
            return Some(t);
        }
        t = t + 1;
    }
    None
}

/// Counts and representatives of the block's selected rows `bl` added to those of `cur` (`false`: nothing
/// changed, a group's first row was not found).
#[verifier::spinoff_prover]
fn dense_counts(p: &GPlan, gf: &Vec<i64>, b0: usize, len: usize, out: &mut Vec<i128>, gix: &mut Vec<usize>,
    cnt: &mut Vec<i64>, rep: &mut Vec<u32>, Ghost(kn): Ghost<Option<Kern>>, Ghost(cur): Ghost<Seq<u32>>,
    Ghost(bl): Ghost<Seq<u32>>) -> (ok: bool)
    requires
        plan_wf(*p),
        p.space <= DSPACE,
        len <= BW,
        b0 + len < NULL_ID,
        bl == fsel_rows(kn, b0 as int, (b0 + len) as int),
        dgroups_ok(*p, kn, b0 as int, len as int, gf@),
        old(out)@.len() >= 16,
        old(gix)@.len() == BW,
        cur.len() + bl.len() < 0x1_0000_0000,
        old(cnt)@.len() == p.space,
        old(rep)@.len() == p.space,
        forall|g: int| 0 <= g < p.space ==> #[trigger] old(cnt)@[g] as int == hcnt(*p, cur, g),
        forall|g: int| 0 <= g < p.space && old(cnt)@[g] > 0 ==> cur.contains(#[trigger] old(rep)@[g]) && hing(*p, g, old(rep)@[g]),
    ensures
        final(out)@.len() == old(out)@.len(),
        final(gix)@.len() == BW,
        final(cnt)@.len() == p.space,
        final(rep)@.len() == p.space,
        !ok ==> final(cnt)@ == old(cnt)@ && final(rep)@ == old(rep)@,
        ok ==> forall|g: int| 0 <= g < p.space ==> #[trigger] final(out)@[g] as int == hcnt(*p, bl, g),
        ok ==> forall|g: int| 0 <= g < p.space ==> #[trigger] final(cnt)@[g] as int == hcnt(*p, cur + bl, g),
        ok ==> forall|g: int| 0 <= g < p.space && final(cnt)@[g] > 0 ==> (cur + bl).contains(#[trigger] final(rep)@[g])
            && hing(*p, g, final(rep)@[g]),
    no_unwind
{
    mcnt8(p, gf, b0, len, out, Ghost(kn));
    let space = p.space;
    let mut g: usize = 0;
    while g < space
        invariant
            plan_wf(*p), space == p.space, space <= DSPACE, gix@.len() == BW, cnt@.len() == space, len <= BW,
            rep@.len() == space, cnt@ == old(cnt)@, rep@ == old(rep)@,
            bl == fsel_rows(kn, b0 as int, (b0 + len) as int),
            forall|g2: int| 0 <= g2 < space ==> #[trigger] out@[g2] as int == hcnt(*p, bl, g2),
            gf@.len() >= len, out@.len() == old(out)@.len(), out@.len() >= 16, g <= space,
            forall|g2: int| 0 <= g2 < g && cnt@[g2] == 0 && out@[g2] > 0 ==> (#[trigger] gix@[g2] as int) < len
                && gf@[gix@[g2] as int] == g2,
        decreases space - g,
    {
        if cnt[g] == 0 && out[g] > 0 {
            match find_group(gf, len, g as i64) {
                Some(t) => {
                    gix[g] = t;
                },
                None => {
                    return false;
                },
            }
        }
        g = g + 1;
    }
    proof {
        lemma_fsel_props(kn, b0 as int, (b0 + len) as int);
    }
    let ghost c0 = cnt@;
    let ghost r0 = rep@;
    let mut g: usize = 0;
    while g < space
        invariant
            plan_wf(*p), space == p.space, space <= DSPACE, len <= BW, b0 + len < NULL_ID,
            bl == fsel_rows(kn, b0 as int, (b0 + len) as int),
            forall|x: u32| b0 <= x < b0 + len && acc_true(kn, x) ==> #[trigger] bl.contains(x),
            dgroups_ok(*p, kn, b0 as int, len as int, gf@),
            cur.len() + bl.len() < 0x1_0000_0000,
            gix@.len() == BW, c0.len() == space, r0.len() == space, cnt@.len() == space, rep@.len() == space,
            out@.len() >= 16,
            forall|g2: int| 0 <= g2 < space ==> #[trigger] out@[g2] as int == hcnt(*p, bl, g2),
            forall|g2: int| 0 <= g2 < space && c0[g2] == 0 && out@[g2] > 0 ==> (#[trigger] gix@[g2] as int) < len
                && gf@[gix@[g2] as int] == g2,
            forall|g2: int| 0 <= g2 < space ==> #[trigger] c0[g2] as int == hcnt(*p, cur, g2),
            forall|g2: int| 0 <= g2 < space && c0[g2] > 0 ==> cur.contains(#[trigger] r0[g2]) && hing(*p, g2, r0[g2]),
            g <= space,
            forall|g2: int| g <= g2 < space ==> #[trigger] cnt@[g2] == c0[g2] && rep@[g2] == r0[g2],
            forall|g2: int| 0 <= g2 < g ==> #[trigger] cnt@[g2] as int == hcnt(*p, cur + bl, g2),
            forall|g2: int| 0 <= g2 < g && cnt@[g2] > 0 ==> (cur + bl).contains(#[trigger] rep@[g2]) && hing(*p, g2, rep@[g2]),
        decreases space - g,
    {
        let cg = cnt[g];
        let bg = out[g];
        proof {
            lemma_hmerge(*p, cur, bl, g as int, 0);
            lemma_hcnt_bound(*p, cur, g as int);
            lemma_hcnt_bound(*p, bl, g as int);
            assert(cg == c0[g as int]);
        }
        let ghost cb = cnt@;
        let ghost rb = rep@;
        if cg == 0 && bg > 0 {
            let u = gix[g];
            let x = (b0 + u) as u32;
            proof {
                assert(gf@[u as int] == g);
                assert(drow(b0 as int, u as int) == x);
                assert(acc_true(kn, x));
                assert(bl.contains(x));
                let q = choose|q: int| 0 <= q < bl.len() && bl[q] == x;
                assert((cur + bl)[cur.len() + q] == x);
                assert(hing(*p, g as int, x));
            }
            rep[g] = x;
        } else if cg > 0 {
            proof {
                let q = choose|q: int| 0 <= q < cur.len() && cur[q] == r0[g as int];
                assert((cur + bl)[q] == r0[g as int]);
            }
        }
        cnt[g] = cg + bg as i64;
        proof {
            assert forall|g2: int| g + 1 <= g2 < space implies #[trigger] cnt@[g2] == c0[g2] && rep@[g2] == r0[g2] by {
                assert(cnt@[g2] == cb[g2]);
                assert(rep@[g2] == rb[g2]);
            }
            assert forall|g2: int| 0 <= g2 < g + 1 implies #[trigger] cnt@[g2] as int == hcnt(*p, cur + bl, g2) by {
                if g2 < g {
                    assert(cnt@[g2] == cb[g2]);
                }
            }
            assert forall|g2: int| 0 <= g2 < g + 1 && cnt@[g2] > 0 implies (cur + bl).contains(#[trigger] rep@[g2])
                && hing(*p, g2, rep@[g2]) by {
                if g2 < g {
                    assert(cnt@[g2] == cb[g2]);
                    assert(rep@[g2] == rb[g2]);
                }
            }
        }
        g = g + 1;
    }
    true
}

/// Aggregate `j`'s cells over the block's selected rows `bl` (their sums per group in `out[8 + g]`) added to those
/// of `cur` (`false`: a sum outside `i128`); its largest scales from the counts of `cur + bl`.
#[verifier::spinoff_prover]
#[inline(never)]
fn acc_col_dense(p: &GPlan, j: usize, out: &Vec<i128>, cnt: &Vec<i64>, sum: &mut Vec<i128>, msc: &mut Vec<u32>,
    Ghost(cur): Ghost<Seq<u32>>, Ghost(bl): Ghost<Seq<u32>>) -> (ok: bool)
    requires
        plan_wf(*p),
        p.space <= DSPACE,
        j < p.na,
        p.ops@[j as int] >= 2,
        out@.len() >= 16,
        forall|g: int| 0 <= g < p.space ==> #[trigger] out@[8 + g] as int == hsum(*p, bl, g, j as int),
        const_scale(*p, j as int, cur + bl),
        cnt@.len() == p.space,
        forall|g: int| 0 <= g < p.space ==> #[trigger] cnt@[g] as int == hcnt(*p, cur + bl, g),
        old(sum)@.len() == p.space * p.na,
        old(msc)@.len() == p.space * p.na,
        col_ok(*p, j as int, cur, old(sum)@, old(msc)@),
    ensures
        final(sum)@.len() == p.space * p.na,
        final(msc)@.len() == p.space * p.na,
        ok ==> col_ok(*p, j as int, cur + bl, final(sum)@, final(msc)@)
            && col_frame(*p, j as int, old(sum)@, final(sum)@, old(msc)@, final(msc)@),
    no_unwind
{
    let space = p.space;
    let na = p.na;
    proof {
        assert(space * na <= 0x1000_0000) by (nonlinear_arith) requires space * (na + 1) <= 0x1000_0000, space >= 1, na >= 0;
    }
    let sc: u32 = if p.ops[j] == 3 { p.sc[j] } else { 0 };
    let ghost s0 = sum@;
    let ghost m0 = msc@;
    let mut g: usize = 0;
    while g < space
        invariant
            plan_wf(*p),
            space == p.space,
            space <= DSPACE,
            na == p.na,
            j < na,
            p.ops@[j as int] >= 2,
            space * na <= 0x1000_0000,
            sc as int == ascale(*p, j as int),
            out@.len() >= 16,
            forall|g2: int| 0 <= g2 < space ==> #[trigger] out@[8 + g2] as int == hsum(*p, bl, g2, j as int),
            const_scale(*p, j as int, cur + bl),
            cnt@.len() == space,
            forall|g2: int| 0 <= g2 < space ==> #[trigger] cnt@[g2] as int == hcnt(*p, cur + bl, g2),
            g <= space,
            sum@.len() == space * na,
            msc@.len() == space * na,
            s0.len() == space * na,
            m0.len() == space * na,
            col_ok(*p, j as int, cur, s0, m0),
            forall|g2: int| #![trigger sum@[cix(g2, j as int, na as int)]] #![trigger msc@[cix(g2, j as int, na as int)]]
                0 <= g2 < g ==> sum@[cix(g2, j as int, na as int)] as int == hsum(*p, cur + bl, g2, j as int)
                && msc@[cix(g2, j as int, na as int)] as int == hmsc(*p, cur + bl, g2, j as int),
            forall|g2: int| #![trigger sum@[cix(g2, j as int, na as int)]] #![trigger msc@[cix(g2, j as int, na as int)]]
                g <= g2 < space ==> sum@[cix(g2, j as int, na as int)] == s0[cix(g2, j as int, na as int)]
                && msc@[cix(g2, j as int, na as int)] == m0[cix(g2, j as int, na as int)],
            col_frame(*p, j as int, s0, sum@, m0, msc@),
        decreases space - g,
    {
        proof {
            lemma_grid(g as int, j as int, na as int, space as int);
        }
        let t = out[8 + g];
        let yy = g * na + j;
        proof {
            assert(sum@[cix(g as int, j as int, na as int)] == s0[cix(g as int, j as int, na as int)]);
            assert(s0[cix(g as int, j as int, na as int)] as int == hsum(*p, cur, g as int, j as int));
        }
        let ns = match add_ck(sum[yy], t) {
            Some(z) => z,
            None => { return false; },
        };
        let ghost sb = sum@;
        let ghost mb = msc@;
        sum[yy] = ns;
        let ms: u32 = if cnt[g] > 0 { sc } else { 0 };
        msc[yy] = ms;
        proof {
            lemma_hmerge(*p, cur, bl, g as int, j as int);
            lemma_hmsc_const(*p, j as int, cur + bl, g as int);
            assert forall|g2: int| #![trigger sum@[cix(g2, j as int, na as int)]] #![trigger msc@[cix(g2, j as int, na as int)]]
                0 <= g2 < g + 1 implies sum@[cix(g2, j as int, na as int)] as int == hsum(*p, cur + bl, g2, j as int)
                && msc@[cix(g2, j as int, na as int)] as int == hmsc(*p, cur + bl, g2, j as int) by {
                if g2 < g {
                    lemma_grid(g2, j as int, na as int, space as int);
                    if cix(g2, j as int, na as int) == yy as int {
                        lemma_grid_inj(g2, j as int, g as int, j as int, na as int);
                    }
                    assert(sum@[cix(g2, j as int, na as int)] == sb[cix(g2, j as int, na as int)]);
                    assert(msc@[cix(g2, j as int, na as int)] == mb[cix(g2, j as int, na as int)]);
                }
            }
            assert forall|g2: int| #![trigger sum@[cix(g2, j as int, na as int)]] #![trigger msc@[cix(g2, j as int, na as int)]]
                g + 1 <= g2 < space implies sum@[cix(g2, j as int, na as int)] == s0[cix(g2, j as int, na as int)]
                && msc@[cix(g2, j as int, na as int)] == m0[cix(g2, j as int, na as int)] by {
                lemma_grid(g2, j as int, na as int, space as int);
                if cix(g2, j as int, na as int) == yy as int {
                    lemma_grid_inj(g2, j as int, g as int, j as int, na as int);
                }
                assert(sum@[cix(g2, j as int, na as int)] == sb[cix(g2, j as int, na as int)]);
                assert(msc@[cix(g2, j as int, na as int)] == mb[cix(g2, j as int, na as int)]);
            }
            assert(col_frame(*p, j as int, s0, sum@, m0, msc@)) by {
                assert forall|g2: int, j2: int| #![trigger sum@[cix(g2, j2, p.na as int)]] #![trigger msc@[cix(g2, j2, p.na as int)]]
                    0 <= g2 < p.space && 0 <= j2 < p.na && j2 != j implies
                    sum@[cix(g2, j2, p.na as int)] == s0[cix(g2, j2, p.na as int)]
                    && msc@[cix(g2, j2, p.na as int)] == m0[cix(g2, j2, p.na as int)] by {
                    lemma_grid(g2, j2, na as int, space as int);
                    if cix(g2, j2, na as int) == yy as int {
                        lemma_grid_inj(g2, j2, g as int, j as int, na as int);
                    }
                    assert(sum@[cix(g2, j2, na as int)] == sb[cix(g2, j2, na as int)]);
                    assert(msc@[cix(g2, j2, na as int)] == mb[cix(g2, j2, na as int)]);
                    lemma_frame_at(*p, j as int, s0, sb, m0, mb, g2, j2);
                }
            }
        }
        g = g + 1;
    }
    proof {
        assert(col_ok(*p, j as int, cur + bl, sum@, msc@));
    }
    true
}

proof fn lemma_bl_good(p: GPlan, kn: Option<Kern>, b0: int, len: int, gf: Seq<i64>, bl: Seq<u32>, i: int)
    requires
        0 <= b0,
        0 <= len,
        b0 + len < NULL_ID,
        dgroups_ok(p, kn, b0, len, gf),
        bl == fsel_rows(kn, b0, b0 + len),
        0 <= i < bl.len(),
    ensures
        good(p, rt(bl[i])),
{
    lemma_fsel_props(kn, b0, b0 + len);
    let x = bl[i];
    let u = x - b0;
    assert(drow(b0, u) == x);
    assert(acc_true(kn, drow(b0, u)));
    assert(hing(p, gf[u] as int, drow(b0, u)));
}

/// The selected rows `bl = wrap[0][0 .. c]` of the block `[b0, e0)` accumulated densely onto those of `cur`:
/// `1` done, `0` a sum outside `i128`, `2` not applicable (a key or argument the dense path does not evaluate, or a
/// value beyond `DBOUND`) with the accumulators unchanged.
///
/// The groups of the block's rows come straight from the contiguous codes when every key is a dictionary key
/// (`dict_keys`), else from the selected rows' keys (`blk_keys`); counts and each summed aggregate then take one
/// branch-free pass over the block (`mcnt8`, `msum8`).
#[verifier::spinoff_prover]
pub fn acc_dense(p: &GPlan, wrap: &Vec<Vec<u32>>, sl: usize, c: usize, b0: usize, e0: usize, stk: &mut Vec<i128>,
    gix: &mut Vec<usize>, sw: usize, bv: &mut Vec<i64>, cnt: &mut Vec<i64>, rep: &mut Vec<u32>, sum: &mut Vec<i128>,
    msc: &mut Vec<u32>, gf: &mut Vec<i64>, Ghost(kn): Ghost<Option<Kern>>, Ghost(cur): Ghost<Seq<u32>>,
    Ghost(bl): Ghost<Seq<u32>>) -> (r: u8)
    requires
        plan_wf(*p),
        plan_fast(*p, sw as int),
        p.space <= DSPACE,
        wrap@.len() == 1,
        wrap@[0]@.len() == sl,
        c <= BW,
        c <= sl,
        bl == wrap@[0]@.subrange(0, c as int),
        bl == fsel_rows(kn, b0 as int, e0 as int),
        b0 <= e0,
        e0 - b0 <= BW,
        e0 < NULL_ID,
        cur.len() + c < 0x1_0000_0000,
        old(stk)@.len() == p.span * BW,
        old(gix)@.len() == BW,
        old(bv)@.len() == p.na * BW + sw,
        old(gf)@.len() == LBUF,
        hacc_ok(*p, cur, old(cnt)@, old(rep)@, old(sum)@, old(msc)@),
        hgood(*p, cur),
    ensures
        final(stk)@.len() == old(stk)@.len(),
        final(gix)@.len() == BW,
        final(bv)@.len() == old(bv)@.len(),
        final(gf)@.len() == LBUF,
        final(cnt)@.len() == p.space,
        final(rep)@.len() == p.space,
        final(sum)@.len() == p.space * p.na,
        final(msc)@.len() == p.space * p.na,
        r <= 2,
        r == 2 ==> final(cnt)@ == old(cnt)@ && final(rep)@ == old(rep)@ && final(sum)@ == old(sum)@
            && final(msc)@ == old(msc)@,
        r == 1 ==> hacc_ok(*p, cur + bl, final(cnt)@, final(rep)@, final(sum)@, final(msc)@) && hgood(*p, cur + bl),
    no_unwind
{
    let ghost iv = wrap@;
    let len = e0 - b0;
    proof {
        assert(ids_len_ok(iv, sl as int));
        assert forall|i: int| 0 <= i < c implies ids_tuple(iv, 0 + i) == rt(#[trigger] bl[i]) by {
            assert(ids_tuple(iv, 0 + i) =~= rt(bl[i]));
        }
        assert(p.span * BW >= 16) by (nonlinear_arith) requires p.span >= 1;
    }
    let kd = dict_keys(p, b0, len, gf);
    if !kd {
        if !blk_keys(p, wrap, sl, 0, c, stk, gix) {
            return 2;
        }
    }
    if !dense_args(p, &wrap[0], b0, len, sw, bv) {
        return 2;
    }
    proof {
        lemma_fsel_props(kn, b0 as int, e0 as int);
    }
    if kd {
        // every row of the block is good
        proof {
            assert forall|t: int| 0 <= t < len implies #[trigger] good(*p, rt(drow(b0 as int, t))) by {
                let tup = rt(drow(b0 as int, t));
                assert(gf@[BW + t] as int == gidx(*p, tup));
                assert(nonull(tup)) by {
                    assert forall|k: int| 0 <= k < tup.len() implies #[trigger] tup[k] != NULL_ID by {
                        assert(k == 0);
                    }
                }
                assert(checks_good(*p, tup));
                assert(args_good(*p, tup)) by {
                    assert forall|q: int| 0 <= q < p.na && p.ops@[q] != 0 implies #[trigger] ax_spec(p.args@[q], tup) is Some by {
                        assert(ax_spec(p.args@[q], rt(drow(b0 as int, t))) is Some);
                    }
                }
            }
        }
        dense_groups_k(p, &wrap[0], c, b0, len, gf, Ghost(kn), Ghost(bl));
    } else {
        // the selected rows: good, in their groups
        proof {
            assert forall|i: int| 0 <= i < bl.len() implies (#[trigger] gix@[i]) < p.space && hing(*p, gix@[i] as int, bl[i]) by {
                let x = bl[i];
                let t = rt(x);
                assert(ids_tuple(iv, 0 + i) == t);
                assert(keys_good(*p, t) && gix@[i] as int == gidx(*p, t));
                assert(nonull(t)) by {
                    assert forall|k: int| 0 <= k < t.len() implies #[trigger] t[k] != NULL_ID by {
                        assert(k == 0);
                    }
                }
                assert(checks_good(*p, t));
                let u = x - b0;
                assert(drow(b0 as int, u) == x);
                assert(args_good(*p, t)) by {
                    assert forall|q: int| 0 <= q < p.na && p.ops@[q] != 0 implies #[trigger] ax_spec(p.args@[q], t) is Some by {
                        assert(ax_spec(p.args@[q], rt(drow(b0 as int, u))) is Some);
                    }
                }
            }
            assert(blk_hing(*p, bl, gix@));
        }
        dense_groups(p, &wrap[0], c, gix, b0, len, gf, Ghost(kn), Ghost(bl));
    }
    if !dense_counts(p, gf, b0, len, stk, gix, cnt, rep, Ghost(kn), Ghost(cur), Ghost(bl)) {
        return 2;
    }
    // at most four groups with a row: the sums take one compare per row and group present
    let gsel = pick4(p, stk, Ghost(bl));
    let na = p.na;
    let ghost stl = stk@.len();
    let mut j: usize = 0;
    while j < na
        invariant
            plan_wf(*p),
            na == p.na,
            p.space <= DSPACE,
            stl == old(stk)@.len(),
            stk@.len() == stl,
            stl >= 16,
            gix@.len() == BW,
            bv@.len() == old(bv)@.len(),
            gf@.len() == LBUF,
            plan_fast(*p, sw as int),
            len == e0 - b0,
            len <= BW,
            b0 + len < NULL_ID,
            bl == fsel_rows(kn, b0 as int, (b0 + len) as int),
            dgroups_ok(*p, kn, b0 as int, len as int, gf@),
            dvals_ok(*p, b0 as int, len as int, bv@),
            gsel matches Some(gs) ==> gsel_ok(*p, bl, gs),
            j <= na,
            hgood(*p, cur),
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
                assert(afast(*p, j as int));
                assert(col_ok(*p, j as int, cur, sum@, msc@)) by {
                    assert forall|g: int| 0 <= g < p.space implies #[trigger] sum@[cix(g, j as int, p.na as int)] as int == hsum(*p, cur, g, j as int)
                        && msc@[cix(g, j as int, p.na as int)] as int == hmsc(*p, cur, g, j as int) by {
                    }
                }
                assert(const_scale(*p, j as int, cur + bl)) by {
                    assert forall|i: int| 0 <= i < (cur + bl).len() implies
                        asc(*p, j as int, rt(#[trigger] (cur + bl)[i])) == ascale(*p, j as int) by {
                        if i < cur.len() {
                            assert((cur + bl)[i] == cur[i]);
                            assert(good(*p, rt(cur[i])));
                            lemma_fast_scale(*p, j as int, cur[i]);
                        } else {
                            assert((cur + bl)[i] == bl[i - cur.len()]);
                            lemma_bl_good(*p, kn, b0 as int, len as int, gf@, bl, i - cur.len());
                            lemma_fast_scale(*p, j as int, bl[i - cur.len()]);
                        }
                    }
                }
            }
            match gsel {
                Some(gs) => msum4(p, j, gs, gf, bv, b0, len, stk, Ghost(kn)),
                None => msum8(p, j, gf, bv, b0, len, stk, Ghost(kn)),
            }
            if !acc_col_dense(p, j, stk, cnt, sum, msc, Ghost(cur), Ghost(bl)) {
                return 0;
            }
            proof {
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
                    }
                }
            }
        }
        j = j + 1;
    }
    proof {
        let s2 = cur + bl;
        assert forall|q: int| 0 <= q < s2.len() implies #[trigger] good(*p, rt(s2[q])) by {
            if q < cur.len() {
                assert(s2[q] == cur[q]);
            } else {
                assert(s2[q] == bl[q - cur.len()]);
                lemma_bl_good(*p, kn, b0 as int, len as int, gf@, bl, q - cur.len());
            }
        }
    }
    1
}

} // verus!
