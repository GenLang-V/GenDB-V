//! `COUNT(DISTINCT e)` per dense group with one bitmap per task, for `count_distinct_by_sorting` plans whose groups times distinct
//! integers are few (`BMAX_BITS`): the same result as `count_distinct_by_sorting::run_cd` (`bok` for every group) in one parallel pass
//! without moving pairs between workers, so a skewed group does not serialize the count.
//!
//! Each task walks its contiguous chunk of the tuple list block by block (`computed_key_group_by::blk_plan` for the dense group,
//! `block_evaluation::bk_eval` for the distinct argument's integer) and sets bit `g * xr + x` of its own bitmap (group `g`,
//! offset `x`), remembering a member per group. Meaning: bit `y` of a chunk's bitmap is set exactly when some tuple
//! of the chunk has bit `y` (`hit`, `bout_ok`). The calling thread ORs the bitmaps (adjacent chunks: `lemma_hit_split`)
//! and counts each group's set bits: their values (`bset`) are the group's `vset`, one value per offset
//! (`count_distinct_by_sorting::lemma_xdec_inj`), so the count is `vset`'s size (`lemma_bset_vset`).
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::agent::expressions::block_evaluation::{BW, kspan, bk_eval, kslots, bt, padded};
use crate::agent::aggregation::dense::computed_key_group_by::{
    gidx, lemma_digs_ok, lemma_enc_bound, digs, rads, blk_plan, blk_good, good, lemma_kf_rng, task_count
};
use crate::agent::aggregation::count_distinct::count_distinct_by_sorting::{
    CPlan, xof, cgood, cplan_wf, xdec, vset, dval, lemma_vset_has, xrng, lemma_xdec_inj, bok, lemma_vset_finite
};
use crate::agent::support::chunk_bounds::{chunk_lo, lemma_chunk};
use crate::agent::support::bit_words::{bit, lemma_bit_set, lemma_bit_zero, lemma_word_bit};
use crate::agent::support::checked_arithmetic::sub_ck;
use crate::agent::relations::tuple_lists::{ids_tuple, ids_len_ok};
use crate::agent::expressions::key_expressions::kf_int;
use crate::agent::expressions::bounded_block_evaluation::MAX_SPAN;

verus! {

/// Largest number of bits of one task's bitmap (groups times distinct integers).
pub const BMAX_BITS: usize = 0x100_0000;

/// No member yet.
pub const NO_REP: u32 = u32::MAX;

// =========================================================================================== meaning

/// The bit of a tuple: its group's segment, at its distinct offset.
pub open spec fn tbit(c: CPlan, t: Seq<u32>) -> int {
    gidx(c.p, t) * (c.xr as int) + xof(c, t)
}

pub open spec fn hit(c: CPlan, iv: Seq<Vec<u32>>, lo: int, hi: int, y: int) -> bool
    decreases hi - lo,
{
    if hi <= lo { false } else { hit(c, iv, lo, hi - 1, y) || tbit(c, ids_tuple(iv, hi - 1)) == y }
}

pub open spec fn nbits(c: CPlan) -> int {
    c.p.space * c.xr
}

pub open spec fn bout_ok(c: CPlan, iv: Seq<Vec<u32>>, lo: int, hi: int, bm: Seq<u64>, rep: Seq<u32>) -> bool {
    &&& bm.len() == nbits(c) / 64 + 1
    &&& rep.len() == c.p.space
    &&& forall|y: int| 0 <= y < nbits(c) ==> #[trigger] bit(bm, y) == hit(c, iv, lo, hi, y)
    &&& forall|q: int| lo <= q < hi ==> #[trigger] cgood(c, ids_tuple(iv, q))
    &&& forall|g: int| 0 <= g < c.p.space && #[trigger] rep[g] != NO_REP ==> lo <= rep[g] < hi
            && gidx(c.p, ids_tuple(iv, rep[g] as int)) == g
    &&& forall|q: int| lo <= q < hi ==> rep[gidx(c.p, #[trigger] ids_tuple(iv, q))] != NO_REP
}

pub proof fn lemma_hit_has(c: CPlan, iv: Seq<Vec<u32>>, lo: int, hi: int, q: int)
    requires lo <= q < hi,
    ensures hit(c, iv, lo, hi, tbit(c, ids_tuple(iv, q))),
    decreases hi - lo,
{
    if q < hi - 1 {
        lemma_hit_has(c, iv, lo, hi - 1, q);
    }
}

pub proof fn lemma_hit_wit(c: CPlan, iv: Seq<Vec<u32>>, lo: int, hi: int, y: int)
    requires hit(c, iv, lo, hi, y),
    ensures exists|q: int| lo <= q < hi && tbit(c, #[trigger] ids_tuple(iv, q)) == y,
    decreases hi - lo,
{
    if hi > lo {
        if hit(c, iv, lo, hi - 1, y) {
            lemma_hit_wit(c, iv, lo, hi - 1, y);
            let q = choose|q: int| lo <= q < hi - 1 && tbit(c, #[trigger] ids_tuple(iv, q)) == y;
            assert(lo <= q < hi && tbit(c, ids_tuple(iv, q)) == y);
        } else {
            assert(tbit(c, ids_tuple(iv, hi - 1)) == y);
        }
    }
}

pub proof fn lemma_hit_split(c: CPlan, iv: Seq<Vec<u32>>, lo: int, mid: int, hi: int, y: int)
    requires lo <= mid <= hi,
    ensures hit(c, iv, lo, hi, y) == (hit(c, iv, lo, mid, y) || hit(c, iv, mid, hi, y)),
    decreases hi - mid,
{
    if hi > mid {
        lemma_hit_split(c, iv, lo, mid, hi - 1, y);
    }
}

pub proof fn lemma_tbit_dec(c: CPlan, t: Seq<u32>, g: int, x: int)
    requires cplan_wf(c), cgood(c, t), 0 <= g, 0 <= x < c.xr, tbit(c, t) == g * (c.xr as int) + x,
    ensures gidx(c.p, t) == g, xof(c, t) == x,
{
    lemma_digs_ok(c.p, t);
    lemma_enc_bound(digs(c.p, t), rads(c.p));
    let a = gidx(c.p, t);
    let b = xof(c, t);
    let r = c.xr as int;
    assert(0 <= a);
    assert(0 <= b < r);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(a * r + b, r, a, b);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(g * r + x, r, g, x);
}

pub proof fn lemma_tbit_range(c: CPlan, t: Seq<u32>)
    requires cplan_wf(c), cgood(c, t),
    ensures 0 <= tbit(c, t) < nbits(c), 0 <= gidx(c.p, t) < c.p.space,
{
    lemma_digs_ok(c.p, t);
    lemma_enc_bound(digs(c.p, t), rads(c.p));
    let a = gidx(c.p, t);
    let b = xof(c, t);
    let r = c.xr as int;
    let s = c.p.space as int;
    assert(0 <= a * r + b < s * r) by (nonlinear_arith) requires 0 <= a < s, 0 <= b < r;
}

/// The values of the set bits of group `g`'s first `m` offsets.
pub open spec fn bset(c: CPlan, bm: Seq<u64>, g: int, m: int) -> Set<Val>
    decreases m,
{
    if m <= 0 {
        Set::empty()
    } else if bit(bm, g * (c.xr as int) + (m - 1)) {
        bset(c, bm, g, m - 1).insert(xdec(c, m - 1))
    } else {
        bset(c, bm, g, m - 1)
    }
}

pub proof fn lemma_bset_finite(c: CPlan, bm: Seq<u64>, g: int, m: int)
    ensures bset(c, bm, g, m).finite(),
    decreases m,
{
    if m > 0 {
        lemma_bset_finite(c, bm, g, m - 1);
    }
}

pub proof fn lemma_bset_wit(c: CPlan, bm: Seq<u64>, g: int, m: int, v: Val)
    requires bset(c, bm, g, m).contains(v),
    ensures exists|x: int| 0 <= x < m && bit(bm, g * (c.xr as int) + x) && #[trigger] xdec(c, x) == v,
    decreases m,
{
    if m > 0 {
        if bit(bm, g * (c.xr as int) + (m - 1)) && xdec(c, m - 1) == v {
        } else {
            lemma_bset_wit(c, bm, g, m - 1, v);
            let x = choose|x: int| 0 <= x < m - 1 && bit(bm, g * (c.xr as int) + x) && #[trigger] xdec(c, x) == v;
            assert(0 <= x < m && bit(bm, g * (c.xr as int) + x) && xdec(c, x) == v);
        }
    }
}

pub proof fn lemma_bset_has(c: CPlan, bm: Seq<u64>, g: int, m: int, x: int)
    requires 0 <= x < m, bit(bm, g * (c.xr as int) + x),
    ensures bset(c, bm, g, m).contains(xdec(c, x)),
    decreases m,
{
    if x < m - 1 {
        lemma_bset_has(c, bm, g, m - 1, x);
    }
}

pub proof fn lemma_vset_wit(c: CPlan, iv: Seq<Vec<u32>>, g: int, r: int, v: Val)
    requires vset(c, iv, g, r).contains(v),
    ensures exists|q: int| 0 <= q < r && gidx(c.p, #[trigger] ids_tuple(iv, q)) == g && dval(c, ids_tuple(iv, q)) == v,
    decreases r,
{
    if r > 0 {
        let t = ids_tuple(iv, r - 1);
        if gidx(c.p, t) == g && dval(c, t) == v {
        } else {
            lemma_vset_wit(c, iv, g, r - 1, v);
            let q = choose|q: int| 0 <= q < r - 1 && gidx(c.p, #[trigger] ids_tuple(iv, q)) == g && dval(c, ids_tuple(iv, q)) == v;
            assert(0 <= q < r && gidx(c.p, ids_tuple(iv, q)) == g && dval(c, ids_tuple(iv, q)) == v);
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_bset_vset(c: CPlan, iv: Seq<Vec<u32>>, n: int, bm: Seq<u64>, g: int)
    requires
        cplan_wf(c),
        0 <= g < c.p.space,
        forall|y: int| 0 <= y < nbits(c) ==> #[trigger] bit(bm, y) == hit(c, iv, 0, n, y),
        forall|q: int| 0 <= q < n ==> #[trigger] cgood(c, ids_tuple(iv, q)),
    ensures
        bset(c, bm, g, c.xr as int) == vset(c, iv, g, n),
{
    let xr = c.xr as int;
    assert forall|v: Val| #[trigger] bset(c, bm, g, xr).contains(v) implies vset(c, iv, g, n).contains(v) by {
        lemma_bset_wit(c, bm, g, xr, v);
        let x = choose|x: int| 0 <= x < xr && bit(bm, g * (c.xr as int) + x) && #[trigger] xdec(c, x) == v;
        let y = g * xr + x;
        assert(0 <= y < (c.p.space as int) * xr) by (nonlinear_arith) requires 0 <= g < c.p.space, 0 <= x < xr, y == g * xr + x;
        assert(nbits(c) == (c.p.space as int) * xr);
        assert(hit(c, iv, 0, n, y));
        lemma_hit_wit(c, iv, 0, n, y);
        let q = choose|q: int| 0 <= q < n && tbit(c, #[trigger] ids_tuple(iv, q)) == y;
        let t = ids_tuple(iv, q);
        assert(cgood(c, t));
        lemma_tbit_dec(c, t, g, x);
        assert(dval(c, t) == xdec(c, x));
        lemma_vset_has(c, iv, g, n, q);
    }
    assert forall|v: Val| #[trigger] vset(c, iv, g, n).contains(v) implies bset(c, bm, g, xr).contains(v) by {
        lemma_vset_wit(c, iv, g, n, v);
        let q = choose|q: int| 0 <= q < n && gidx(c.p, #[trigger] ids_tuple(iv, q)) == g && dval(c, ids_tuple(iv, q)) == v;
        let t = ids_tuple(iv, q);
        assert(cgood(c, t));
        lemma_tbit_range(c, t);
        lemma_hit_has(c, iv, 0, n, q);
        let x = xof(c, t);
        assert(dval(c, t) == xdec(c, x));
        assert(bit(bm, g * (c.xr as int) + x));
        lemma_bset_has(c, bm, g, xr, x);
    }
    assert(bset(c, bm, g, xr) =~= vset(c, iv, g, n));
}

// =========================================================================================== one chunk

pub fn set_bit(bm: &mut Vec<u64>, y: usize)
    requires y / 64 < old(bm)@.len(),
    ensures
        final(bm)@.len() == old(bm)@.len(),
        forall|z: int| 0 <= z && z / 64 < old(bm)@.len() ==> #[trigger] bit(final(bm)@, z) == (bit(old(bm)@, z) || z == y),
    no_unwind
{
    let wi = y / 64;
    let bi = (y % 64) as u64;
    let wd = bm[wi];
    let ghost before = bm@;
    bm[wi] = wd | (1u64 << bi);
    proof {
        assert forall|z: int| 0 <= z && z / 64 < before.len() implies #[trigger] bit(bm@, z) == (bit(before, z) || z == y) by {
            vstd::arithmetic::div_mod::lemma_mod_pos_bound(z, 64);
            if z / 64 == wi as int {
                lemma_bit_set(wd, bi, (z % 64) as u64);
                if z % 64 == bi as int {
                    lemma_word_bit(z, y as int);
                } else {
                    assert(z != y as int);
                }
            } else {
                assert(bm@[z / 64] == before[z / 64]);
                assert(z != y as int);
            }
        }
    }
}

#[verifier::spinoff_prover]
pub fn bits_chunk(c: &CPlan, ids: &Vec<Vec<u32>>, n: usize, lo: usize, hi: usize, stk: &mut Vec<i128>, sst: &mut Vec<u32>,
    gix: &mut Vec<usize>, bv: &mut Vec<i128>, bs: &mut Vec<u32>, bm: &mut Vec<u64>, rep: &mut Vec<u32>) -> (ok: bool)
    requires
        cplan_wf(*c),
        nbits(*c) <= BMAX_BITS,
        ids_len_ok(ids@, n as int),
        lo <= hi <= n,
        n < 0x1_0000_0000,
        old(stk)@.len() == c.p.span * BW,
        old(sst)@.len() == c.p.span * BW,
        old(gix)@.len() == BW,
        old(bv)@.len() == 0,
        old(bs)@.len() == 0,
        old(bm)@.len() == nbits(*c) / 64 + 1,
        forall|w: int| 0 <= w < old(bm)@.len() ==> #[trigger] old(bm)@[w] == 0,
        old(rep)@.len() == c.p.space,
        forall|g: int| 0 <= g < old(rep)@.len() ==> #[trigger] old(rep)@[g] == NO_REP,
    ensures
        ok ==> bout_ok(*c, ids@, lo as int, hi as int, final(bm)@, final(rep)@),
    no_unwind
{
    let ghost iv = ids@;
    let xr = c.xr;
    proof {
        assert forall|y: int| 0 <= y < nbits(*c) implies #[trigger] bit(bm@, y) == hit(*c, iv, lo as int, lo as int, y) by {
            vstd::arithmetic::div_mod::lemma_div_is_ordered(y, nbits(*c), 64);
            vstd::arithmetic::div_mod::lemma_mod_pos_bound(y, 64);
            lemma_bit_zero((y % 64) as u64);
        }
    }
    let mut r = lo;
    while r < hi
        invariant
            cplan_wf(*c),
            nbits(*c) <= BMAX_BITS,
            xr == c.xr,
            iv == ids@,
            ids_len_ok(ids@, n as int),
            lo <= r <= hi,
            hi <= n,
            n < 0x1_0000_0000,
            stk@.len() == c.p.span * BW,
            sst@.len() == c.p.span * BW,
            gix@.len() == BW,
            bv@.len() == 0,
            bs@.len() == 0,
            bm@.len() == nbits(*c) / 64 + 1,
            rep@.len() == c.p.space,
            forall|y: int| 0 <= y < nbits(*c) ==> #[trigger] bit(bm@, y) == hit(*c, iv, lo as int, r as int, y),
            forall|q: int| lo <= q < r ==> #[trigger] cgood(*c, ids_tuple(iv, q)),
            forall|g: int| 0 <= g < c.p.space && #[trigger] rep@[g] != NO_REP ==> lo <= rep@[g] < r
                && gidx(c.p, ids_tuple(iv, rep@[g] as int)) == g,
            forall|q: int| lo <= q < r ==> rep@[gidx(c.p, #[trigger] ids_tuple(iv, q))] != NO_REP,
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
                nbits(*c) <= BMAX_BITS,
                xr == c.xr,
                iv == ids@,
                lo <= r,
                r + len <= hi,
                hi <= n,
                n < 0x1_0000_0000,
                len <= BW,
                len <= c.p.span * BW,
                stk@.len() == c.p.span * BW,
                gix@.len() == BW,
                blk_good(c.p, iv, r as int, len as int, gix@),
                kslots(c.kx, iv, r as int, len as int, stk@, 0),
                i <= len,
                bm@.len() == nbits(*c) / 64 + 1,
                rep@.len() == c.p.space,
                forall|y: int| 0 <= y < nbits(*c) ==> #[trigger] bit(bm@, y) == hit(*c, iv, lo as int, r + i, y),
                forall|q: int| lo <= q < r + i ==> #[trigger] cgood(*c, ids_tuple(iv, q)),
                forall|g: int| 0 <= g < c.p.space && #[trigger] rep@[g] != NO_REP ==> lo <= rep@[g] < r + i
                    && gidx(c.p, ids_tuple(iv, rep@[g] as int)) == g,
                forall|q: int| lo <= q < r + i ==> rep@[gidx(c.p, #[trigger] ids_tuple(iv, q))] != NO_REP,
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
                assert(nbits(*c) <= BMAX_BITS);
            }
            let y = g * xr + xd;
            proof {
                assert(y as int == tbit(*c, t));
                vstd::arithmetic::div_mod::lemma_div_is_ordered(y as int, nbits(*c), 64);
            }
            let ghost b0 = bm@;
            set_bit(bm, y);
            let ghost r0 = rep@;
            rep[g] = (r + i) as u32;
            proof {
                assert forall|z: int| 0 <= z < nbits(*c) implies #[trigger] bit(bm@, z) == hit(*c, iv, lo as int, r + i + 1, z) by {
                    vstd::arithmetic::div_mod::lemma_div_is_ordered(z, nbits(*c), 64);
                    assert(bit(bm@, z) == (bit(b0, z) || z == y as int));
                    assert(hit(*c, iv, lo as int, r + i + 1, z) == (hit(*c, iv, lo as int, r + i, z) || tbit(*c, ids_tuple(iv, r + i)) == z));
                }
                assert forall|q: int| lo <= q < r + i + 1 implies #[trigger] cgood(*c, ids_tuple(iv, q)) by {
                    if q == r + i { assert(ids_tuple(iv, q) == t); }
                }
                assert forall|g2: int| 0 <= g2 < c.p.space && #[trigger] rep@[g2] != NO_REP implies lo <= rep@[g2] < r + i + 1
                    && gidx(c.p, ids_tuple(iv, rep@[g2] as int)) == g2 by {
                    if g2 != g as int {
                        assert(rep@[g2] == r0[g2]);
                    } else {
                        assert(rep@[g2] as int == r + i);
                    }
                }
                assert forall|q: int| lo <= q < r + i + 1 implies rep@[gidx(c.p, #[trigger] ids_tuple(iv, q))] != NO_REP by {
                    if q == r + i {
                        assert(ids_tuple(iv, q) == t);
                    } else {
                        let gq = gidx(c.p, ids_tuple(iv, q));
                        assert(cgood(*c, ids_tuple(iv, q)));
                        lemma_tbit_range(*c, ids_tuple(iv, q));
                        if gq != g as int {
                            assert(rep@[gq] == r0[gq]);
                        }
                    }
                }
            }
            i = i + 1;
        }
        r = r + len;
    }
    true
}

/// One chunk's bitmap and members.
pub struct BOut {
    pub bm: Vec<u64>,
    pub rep: Vec<u32>,
    pub ok: bool,
}

/// One task: the bitmap of tuples `lo .. hi`.
pub struct BTask {
    pub plan: Arc<CPlan>,
    pub ids: Arc<Vec<Vec<u32>>>,
    pub n: usize,
    pub lo: usize,
    pub hi: usize,
    pub stk: Vec<i128>,
    pub sst: Vec<u32>,
    pub gix: Vec<usize>,
    pub bv: Vec<i128>,
    pub bs: Vec<u32>,
    pub bm: Vec<u64>,
    pub rep: Vec<u32>,
}

impl WorkerTask for BTask {
    type Output = BOut;

    open spec fn pre(&self) -> bool {
        &&& cplan_wf(*self.plan)
        &&& nbits(*self.plan) <= BMAX_BITS
        &&& ids_len_ok((*self.ids)@, self.n as int)
        &&& self.lo <= self.hi <= self.n
        &&& self.n < 0x1_0000_0000
        &&& self.stk@.len() == self.plan.p.span * BW
        &&& self.sst@.len() == self.plan.p.span * BW
        &&& self.gix@.len() == BW
        &&& self.bv@.len() == 0
        &&& self.bs@.len() == 0
        &&& self.bm@.len() == nbits(*self.plan) / 64 + 1
        &&& forall|w: int| 0 <= w < self.bm@.len() ==> #[trigger] self.bm@[w] == 0
        &&& self.rep@.len() == self.plan.p.space
        &&& forall|g: int| 0 <= g < self.rep@.len() ==> #[trigger] self.rep@[g] == NO_REP
    }

    open spec fn post(&self, out: BOut) -> bool {
        out.ok ==> bout_ok(*self.plan, (*self.ids)@, self.lo as int, self.hi as int, out.bm@, out.rep@)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: BOut) {
        let BTask { plan, ids, n, lo, hi, stk, sst, gix, bv, bs, bm, rep } = self;
        let mut stk = stk;
        let mut sst = sst;
        let mut gix = gix;
        let mut bv = bv;
        let mut bs = bs;
        let mut bm = bm;
        let mut rep = rep;
        let pr: &CPlan = &*plan;
        let ir: &Vec<Vec<u32>> = &*ids;
        let ok = bits_chunk(pr, ir, n, lo, hi, &mut stk, &mut sst, &mut gix, &mut bv, &mut bs, &mut bm, &mut rep);
        BOut { bm, rep, ok }
    }
}

// =========================================================================================== the pass

fn no_reps(m: usize) -> (r: Vec<u32>)
    ensures r@.len() == m, forall|g: int| 0 <= g < m ==> #[trigger] r@[g] == NO_REP,
{
    let r = padded(m, NO_REP);
    proof {
        assert forall|g: int| 0 <= g < m implies #[trigger] r@[g] == NO_REP by {}
    }
    r
}

/// OR chunk `o`'s bitmap and members (tuples `a .. b`) into the merged ones of tuples `0 .. a`.
#[verifier::spinoff_prover]
fn merge_bits(c: &CPlan, acc: &mut Vec<u64>, rep: &mut Vec<u32>, o: &BOut, Ghost(iv): Ghost<Seq<Vec<u32>>>, Ghost(a): Ghost<int>,
    Ghost(b): Ghost<int>)
    requires
        cplan_wf(*c),
        0 <= a <= b,
        bout_ok(*c, iv, 0, a, old(acc)@, old(rep)@),
        bout_ok(*c, iv, a, b, o.bm@, o.rep@),
    ensures
        bout_ok(*c, iv, 0, b, final(acc)@, final(rep)@),
{
    let nw = acc.len();
    let ghost a0 = acc@;
    let mut w: usize = 0;
    while w < nw
        invariant
            nw == a0.len(),
            acc@.len() == nw,
            o.bm@.len() == nw,
            w <= nw,
            forall|w2: int| 0 <= w2 < w ==> #[trigger] acc@[w2] == a0[w2] | o.bm@[w2],
            forall|w2: int| w <= w2 < nw ==> #[trigger] acc@[w2] == a0[w2],
        decreases nw - w,
    {
        let x = acc[w] | o.bm[w];
        acc[w] = x;
        w = w + 1;
    }
    proof {
        assert forall|y: int| 0 <= y < nbits(*c) implies #[trigger] bit(acc@, y) == hit(*c, iv, 0, b, y) by {
            vstd::arithmetic::div_mod::lemma_div_is_ordered(y, nbits(*c), 64);
            vstd::arithmetic::div_mod::lemma_mod_pos_bound(y, 64);
            let wy = y / 64;
            let j = (y % 64) as u64;
            let (p, q) = (a0[wy], o.bm@[wy]);
            assert(acc@[wy] == p | q);
            assert((((p | q) >> j) & 1u64 == 1u64) == (((p >> j) & 1u64 == 1u64) || ((q >> j) & 1u64 == 1u64))) by (bit_vector)
                requires j < 64;
            assert(bit(a0, y) == hit(*c, iv, 0, a, y));
            assert(bit(o.bm@, y) == hit(*c, iv, a, b, y));
            lemma_hit_split(*c, iv, 0, a, b, y);
        }
    }
    let ns = rep.len();
    let ghost r0 = rep@;
    let mut g: usize = 0;
    while g < ns
        invariant
            cplan_wf(*c),
            ns == r0.len(),
            ns == c.p.space,
            rep@.len() == ns,
            o.rep@.len() == ns,
            g <= ns,
            forall|g2: int| 0 <= g2 < g ==> #[trigger] rep@[g2] == (if r0[g2] != NO_REP { r0[g2] } else { o.rep@[g2] }),
            forall|g2: int| g <= g2 < ns ==> #[trigger] rep@[g2] == r0[g2],
        decreases ns - g,
    {
        if rep[g] == NO_REP {
            let x = o.rep[g];
            rep[g] = x;
        }
        g = g + 1;
    }
    proof {
        assert forall|g2: int| 0 <= g2 < c.p.space && #[trigger] rep@[g2] != NO_REP implies 0 <= rep@[g2] < b
            && gidx(c.p, ids_tuple(iv, rep@[g2] as int)) == g2 by {
            if r0[g2] != NO_REP {
                assert(rep@[g2] == r0[g2]);
            } else {
                assert(rep@[g2] == o.rep@[g2]);
            }
        }
        assert forall|q: int| 0 <= q < b implies rep@[gidx(c.p, #[trigger] ids_tuple(iv, q))] != NO_REP by {
            let gq = gidx(c.p, ids_tuple(iv, q));
            if q < a {
                assert(cgood(*c, ids_tuple(iv, q)));
                lemma_tbit_range(*c, ids_tuple(iv, q));
                assert(r0[gq] != NO_REP);
            } else {
                assert(cgood(*c, ids_tuple(iv, q)));
                lemma_tbit_range(*c, ids_tuple(iv, q));
                assert(o.rep@[gq] != NO_REP);
            }
        }
    }
}

/// The value of a set offset `x` of group `g` is new among the group's set offsets below `x`: a set offset below with
/// that value would be this offset (both bits come from tuples of the group, and the values decode injectively).
proof fn lemma_bit_value_new(c: CPlan, iv: Seq<Vec<u32>>, n: int, acc: Seq<u64>, rep: Seq<u32>, g: int, x: int)
    requires
        cplan_wf(c),
        nbits(c) <= BMAX_BITS,
        n < 0x1_0000_0000,
        bout_ok(c, iv, 0, n, acc, rep),
        0 <= g < c.p.space,
        0 <= x < c.xr,
        g * (c.xr as int) + c.xr <= nbits(c),
        bit(acc, g * (c.xr as int) + x),
    ensures
        !bset(c, acc, g, x).contains(xdec(c, x)),
{
    let s0 = bset(c, acc, g, x);
    let y = g * (c.xr as int) + x;
    if s0.contains(xdec(c, x)) {
        lemma_bset_wit(c, acc, g, x, xdec(c, x));
        let x2 = choose|x2: int| 0 <= x2 < x && bit(acc, g * (c.xr as int) + x2) && #[trigger] xdec(c, x2) == xdec(c, x);
        let y2 = g * (c.xr as int) + x2;
        assert(0 <= y2 < nbits(c));
        assert(hit(c, iv, 0, n, y2));
        lemma_hit_wit(c, iv, 0, n, y2);
        let q2 = choose|q2: int| 0 <= q2 < n && tbit(c, #[trigger] ids_tuple(iv, q2)) == y2;
        assert(cgood(c, ids_tuple(iv, q2)));
        lemma_tbit_dec(c, ids_tuple(iv, q2), g, x2);
        lemma_kf_rng(c.kx, ids_tuple(iv, q2));
        assert(hit(c, iv, 0, n, y));
        lemma_hit_wit(c, iv, 0, n, y);
        let q1 = choose|q1: int| 0 <= q1 < n && tbit(c, #[trigger] ids_tuple(iv, q1)) == y;
        assert(cgood(c, ids_tuple(iv, q1)));
        lemma_tbit_dec(c, ids_tuple(iv, q1), g, x);
        lemma_kf_rng(c.kx, ids_tuple(iv, q1));
        assert(xrng(c, x2));
        assert(xrng(c, x));
        lemma_xdec_inj(c, x2, x);
    }
}

/// Count the set bits of every group (`dcs`) and the merged members as `bok` states them.
#[verifier::spinoff_prover]
fn count_bits(c: &CPlan, acc: &Vec<u64>, rep: &Vec<u32>, Ghost(iv): Ghost<Seq<Vec<u32>>>, Ghost(n): Ghost<int>)
    -> (r: Option<Vec<i64>>)
    requires
        cplan_wf(*c),
        nbits(*c) <= BMAX_BITS,
        n < 0x1_0000_0000,
        bout_ok(*c, iv, 0, n, acc@, rep@),
    ensures
        r matches Some(dcs) ==> dcs@.len() == c.p.space
            && forall|g: int| 0 <= g < c.p.space ==> #[trigger] bok(*c, iv, 0, n, dcs@, rep@, g),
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
            n < 0x1_0000_0000,
            bout_ok(*c, iv, 0, n, acc@, rep@),
            g <= space,
            dcs@.len() == g,
            forall|g2: int| 0 <= g2 < g ==> #[trigger] bok(*c, iv, 0, n, dcs@, rep@, g2),
        decreases space - g,
    {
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
                n < 0x1_0000_0000,
                bout_ok(*c, iv, 0, n, acc@, rep@),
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
                    lemma_bit_value_new(*c, iv, n, acc@, rep@, g as int, x as int);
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
            lemma_bset_vset(*c, iv, n, acc@, g as int);
            assert(rep@.len() == space);
        }
        let ghost d0 = dcs@;
        dcs.push(d);
        proof {
            assert forall|g2: int| 0 <= g2 < g + 1 implies #[trigger] bok(*c, iv, 0, n, dcs@, rep@, g2) by {
                if g2 < g {
                    assert(bok(*c, iv, 0, n, d0, rep@, g2));
                    assert(dcs@[g2] == d0[g2]);
                } else {
                    assert(dcs@[g2] == d);
                    if d > 0 {
                        // a value in the group's set: it has a member, so the group has a member
                        lemma_bset_finite(*c, acc@, g as int, xr as int);
                        assert(vset(*c, iv, g as int, n).len() > 0);
                        let v = vset(*c, iv, g as int, n).choose();
                        lemma_vset_finite(*c, iv, g as int, n);
                        vstd::set::lemma_set_choose_len(vset(*c, iv, g as int, n));
                        assert(vset(*c, iv, g as int, n).contains(v));
                        lemma_vset_wit(*c, iv, g as int, n, v);
                        let q = choose|q: int| 0 <= q < n && gidx(c.p, #[trigger] ids_tuple(iv, q)) == g && dval(*c, ids_tuple(iv, q)) == v;
                        assert(rep@[gidx(c.p, ids_tuple(iv, q))] != NO_REP);
                        assert(rep@[g2] != NO_REP);
                        assert(cgood(*c, ids_tuple(iv, rep@[g2] as int)));
                    }
                }
            }
        }
        g = g + 1;
    }
    Some(dcs)
}

/// `COUNT(DISTINCT)` per group as `count_distinct_by_sorting::run_cd` (`None`: too many bits, or a tuple without its integers in range).
#[verifier::spinoff_prover]
pub fn run_bits(cp: &Arc<CPlan>, ids: &Arc<Vec<Vec<u32>>>, n: usize, workers: usize, dispatch: &mut Dispatch)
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
    let xr = c.xr;
    if xr > BMAX_BITS || space > BMAX_BITS / xr {
        return None;
    }
    proof {
        assert(space * xr <= BMAX_BITS) by (nonlinear_arith) requires space <= BMAX_BITS as int / xr as int, xr >= 1;
    }
    let nb = space * xr;
    let nw = nb / 64 + 1;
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
    let mut tasks: Vec<BTask> = Vec::with_capacity(nt);
    let mut q: usize = 0;
    while q < nt
        invariant
            1 <= nt <= MAX_WORKERS,
            size * nt <= n,
            n < 0x1_0000_0000,
            q <= nt,
            **cp == gc,
            cplan_wf(gc),
            nb == nbits(gc),
            nb <= BMAX_BITS,
            nw == nb / 64 + 1,
            space == gc.p.space,
            (**ids)@ == iv,
            ids_len_ok(iv, n as int),
            sw == gc.p.span * BW,
            tasks@.len() == q,
            forall|t: int| 0 <= t < q ==> (#[trigger] tasks@[t]).pre() && *tasks@[t].plan == gc && (*tasks@[t].ids)@ == iv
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
        let bm: Vec<u64> = padded(nw, 0u64);
        let rep = no_reps(space);
        proof {
            assert forall|w: int| 0 <= w < bm@.len() implies #[trigger] bm@[w] == 0 by {}
            if q + 1 == nt {
                assert(chunk_lo(q + 1, size as int, nt as int, n as int) == n);
            }
        }
        let bv: Vec<i128> = Vec::new();
        let bs: Vec<u32> = Vec::new();
        tasks.push(BTask { plan: cp.clone(), ids: ids.clone(), n, lo, hi, stk, sst, gix, bv, bs, bm, rep });
        q = q + 1;
    }
    let ghost ts = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { return None; },
    };
    let mut acc: Vec<u64> = padded(nw, 0u64);
    let mut rep = no_reps(space);
    proof {
        assert forall|y: int| 0 <= y < nbits(gc) implies #[trigger] bit(acc@, y) == hit(gc, iv, 0, 0, y) by {
            vstd::arithmetic::div_mod::lemma_div_is_ordered(y, nbits(gc), 64);
            vstd::arithmetic::div_mod::lemma_mod_pos_bound(y, 64);
            lemma_bit_zero((y % 64) as u64);
        }
        assert(bout_ok(gc, iv, 0, 0, acc@, rep@));
    }
    let mut t: usize = 0;
    while t < nt
        invariant
            1 <= nt <= MAX_WORKERS,
            size * nt <= n,
            n < 0x1_0000_0000,
            outs@.len() == nt,
            ts.len() == nt,
            **cp == gc,
            *c == gc,
            cplan_wf(gc),
            forall|x: int| 0 <= x < nt ==> (#[trigger] ts[x]).post(outs@[x]) && *ts[x].plan == gc && (*ts[x].ids)@ == iv
                && ts[x].lo as int == chunk_lo(x, size as int, nt as int, n as int)
                && ts[x].hi as int == chunk_lo(x + 1, size as int, nt as int, n as int),
            t <= nt,
            bout_ok(gc, iv, 0, chunk_lo(t as int, size as int, nt as int, n as int), acc@, rep@),
        decreases nt - t,
    {
        if !outs[t].ok {
            return None;
        }
        proof {
            assert(ts[t as int].post(outs@[t as int]));
            lemma_chunk(t as int, size as int, nt as int, n as int);
        }
        merge_bits(c, &mut acc, &mut rep, &outs[t], Ghost(iv), Ghost(chunk_lo(t as int, size as int, nt as int, n as int)),
            Ghost(chunk_lo(t + 1, size as int, nt as int, n as int)));
        t = t + 1;
    }
    proof {
        assert(chunk_lo(nt as int, size as int, nt as int, n as int) == n);
    }
    let dcs = count_bits(c, &acc, &rep, Ghost(iv), Ghost(n as int))?;
    Some((dcs, rep))
}

} // verus!
