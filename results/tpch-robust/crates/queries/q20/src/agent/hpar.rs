//! A hashed key set (`KeyBits`, not dense) built by parallel tasks (`build_hashed_par`): the same structure as
//! `keys::build_hashed`, so every lookup and proof over it stays as it is.
//!
//! The groups `0..ng` and the coarse words `0..cb/64` are cut into `NSEG` equal segments. Pass 1 (`BTask`, one per
//! even split of the keys) hashes its keys and sorts their positions by group segment and by coarse segment (a
//! counting sort, `build_hidx`). Pass 2 (`STask`, one per segment) collects the keys of its group segment from every
//! split, in key order, builds the group index of its groups (again `build_hidx`), and sets the coarse bits of its
//! coarse segment. The pieces are then appended in segment order. The work is O(n + ng) in all, in parallel; the
//! calling thread only appends the pieces.
use vstd::prelude::*;
use std::sync::Arc;
use vstd::arithmetic::power2::{pow2, lemma_pow2_unfold, lemma_pow2_pos};
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse, lemma_mod_pos_bound, lemma_div_pos_is_pos};
use vstd::bits::lemma_u64_shr_is_div;
use crate::gendb_entry::parallel::{Dispatch, fork_join, WorkerTask};
use crate::agent::common::split::*;
use crate::agent::common::bitset::*;
use crate::agent::common::hidx::*;
use crate::agent::keys::*;

verus! {

/// The segments of the groups and of the coarse words (and the splits of pass 1).
pub const NSEG: usize = 64;

/// The sizes of a parallel hashed set: `ng = NSEG * gl` groups, `cb = 64 * NSEG * wpc` coarse bits.
#[derive(Clone, Copy)]
pub struct HP {
    pub gmul: u64,
    pub gmask: u64,
    pub gl: u64,
    pub sb: u64,
    pub cmul: u64,
    pub cmask: u64,
    pub wpc: u64,
    pub wsb: u64,
}

pub open spec fn hp_ok(hp: HP) -> bool {
    &&& hp.sb < 32 && hp.gl as int == pow2(hp.sb as nat) && hp.gmask as int + 1 == NSEG * hp.gl && hp.gmask < 0x8000_0000
    &&& hp.wsb < 32 && hp.wpc as int == pow2(hp.wsb as nat) && hp.cmask as int + 1 == 64 * NSEG * hp.wpc && hp.cmask < 0x1_0000_0000
}

/// The group and the coarse bit of key `i`.
pub open spec fn hgv(keys: Seq<i64>, hp: HP, i: int) -> int { hmask(keys[i], hp.gmul, hp.gmask) as int }
pub open spec fn hcv(keys: Seq<i64>, hp: HP, i: int) -> int { hmask(keys[i], hp.cmul, hp.cmask) as int }
/// The group segment and the coarse segment of key `i`.
pub open spec fn gsg(keys: Seq<i64>, hp: HP, i: int) -> int { hgv(keys, hp, i) / hp.gl as int }
pub open spec fn csg(keys: Seq<i64>, hp: HP, i: int) -> int { (hcv(keys, hp, i) / 64) / hp.wpc as int }

/// The segments of the keys `lo .. lo + m`.
pub open spec fn gsegs(keys: Seq<i64>, hp: HP, lo: int, m: int) -> Seq<u32> {
    Seq::new(m as nat, |k: int| gsg(keys, hp, lo + k) as u32)
}
pub open spec fn csegs(keys: Seq<i64>, hp: HP, lo: int, m: int) -> Seq<u32> {
    Seq::new(m as nat, |k: int| csg(keys, hp, lo + k) as u32)
}

/// `x / d` and the bounds of its range, for `x < ns * d`.
pub proof fn lemma_seg_of(x: int, d: int, ns: int)
    requires 0 <= x < ns * d, d > 0,
    ensures 0 <= x / d < ns, (x / d) * d <= x < (x / d) * d + d,
{
    lemma_fundamental_div_mod(x, d);
    lemma_mod_pos_bound(x, d);
    lemma_div_pos_is_pos(x, d);
    let q = x / d;
    assert(q * d <= x < q * d + d) by (nonlinear_arith) requires x == d * q + x % d, 0 <= x % d < d;
    assert(q < ns) by (nonlinear_arith) requires q * d <= x, x < ns * d, d > 0;
}

/// The segment of a value from its bounds.
pub proof fn lemma_seg_eq(x: int, d: int, s: int)
    requires d > 0, s * d <= x < s * d + d,
    ensures x / d == s,
{
    lemma_fundamental_div_mod_converse(x, d, s, x - s * d);
}

pub proof fn lemma_hmask_le(v: i64, m: u64, mask: u64)
    ensures hmask(v, m, mask) <= mask,
{
    let u = v as u64;
    let r = hmask(v, m, mask);
    assert(r <= mask) by (bit_vector) requires r == (u.wrapping_mul(m) >> 32u64) & mask;
}

/// The group, coarse bit and segments of key `i` lie in range.
pub proof fn lemma_key_segs(keys: Seq<i64>, hp: HP, i: int)
    requires hp_ok(hp), 0 <= i < keys.len(),
    ensures
        0 <= hgv(keys, hp, i) <= hp.gmask, 0 <= hcv(keys, hp, i) <= hp.cmask,
        0 <= gsg(keys, hp, i) < NSEG, gsg(keys, hp, i) * hp.gl <= hgv(keys, hp, i) < gsg(keys, hp, i) * hp.gl + hp.gl,
        0 <= csg(keys, hp, i) < NSEG,
        csg(keys, hp, i) * 64 * hp.wpc <= hcv(keys, hp, i) < csg(keys, hp, i) * 64 * hp.wpc + 64 * hp.wpc,
{
    lemma_pow2_pos(hp.sb as nat);
    lemma_pow2_pos(hp.wsb as nat);
    let g = hmask(keys[i], hp.gmul, hp.gmask);
    let c = hmask(keys[i], hp.cmul, hp.cmask);
    let cm = hp.cmask;
    lemma_hmask_le(keys[i], hp.gmul, hp.gmask);
    lemma_hmask_le(keys[i], hp.cmul, hp.cmask);
    lemma_seg_of(g as int, hp.gl as int, NSEG as int);
    let w = c as int / 64;
    lemma_fundamental_div_mod(c as int, 64);
    lemma_mod_pos_bound(c as int, 64);
    assert(w < NSEG * hp.wpc) by (nonlinear_arith) requires c as int == 64 * w + c as int % 64, 0 <= c as int % 64, c as int <= cm as int, cm as int + 1 == 64 * NSEG * hp.wpc;
    lemma_div_pos_is_pos(c as int, 64);
    lemma_seg_of(w, hp.wpc as int, NSEG as int);
    let q = w / hp.wpc as int;
    assert(q * 64 * hp.wpc <= c < q * 64 * hp.wpc + 64 * hp.wpc) by (nonlinear_arith)
        requires q * hp.wpc <= w < q * hp.wpc + hp.wpc, c as int == 64 * w + c as int % 64, 0 <= c as int % 64 < 64;
}

/// Pass 1 output: the groups and the coarse bits of the split's keys, and their positions by group segment and by
/// coarse segment; `.4`: built; `.5`, `.6`: the groups and the coarse bits in the order of those positions (so that
/// pass 2 reads each segment's values in one stretch).
pub type BOut = (Vec<u32>, Hidx, Vec<u32>, Hidx, bool, Vec<u32>, Vec<u32>);

pub open spec fn bout_ok(o: BOut, keys: Seq<i64>, hp: HP, lo: int, hi: int) -> bool {
    o.4 ==> {
        &&& o.0@.len() == hi - lo && o.2@.len() == hi - lo
        &&& forall|k: int| 0 <= k < hi - lo ==> #[trigger] o.0@[k] as int == hgv(keys, hp, lo + k)
        &&& forall|k: int| 0 <= k < hi - lo ==> #[trigger] o.2@[k] as int == hcv(keys, hp, lo + k)
        &&& hidx_ok(o.1, gsegs(keys, hp, lo, hi - lo), hi - lo) && o.1.ng == NSEG
        &&& hidx_ok(o.3, csegs(keys, hp, lo, hi - lo), hi - lo) && o.3.ng == NSEG
        &&& o.5@.len() == o.1.perm@.len() && o.6@.len() == o.3.perm@.len()
        &&& forall|j: int| 0 <= j < o.5@.len() && o.1.perm@[j] < hi - lo ==> #[trigger] o.5@[j] == o.0@[o.1.perm@[j] as int]
        &&& forall|j: int| 0 <= j < o.6@.len() && o.3.perm@[j] < hi - lo ==> #[trigger] o.6@[j] == o.2@[o.3.perm@[j] as int]
    }
}

fn empty_hidx() -> (h: Hidx) {
    Hidx { perm: Vec::new(), start: Vec::new(), fill: Vec::new(), ng: 0 }
}

fn b_run(keys: &Vec<i64>, lo: usize, hi: usize, hp: HP) -> (o: BOut)
    requires lo <= hi <= keys@.len(), hi < 0x8000_0000, hp_ok(hp),
    ensures bout_ok(o, keys@, hp, lo as int, hi as int),
{
    let m = hi - lo;
    let ghost kv = keys@;
    let mut hg: Vec<u32> = Vec::with_capacity(m);
    let mut cv: Vec<u32> = Vec::with_capacity(m);
    let mut gs: Vec<u32> = Vec::with_capacity(m);
    let mut cs: Vec<u32> = Vec::with_capacity(m);
    proof { lemma_pow2_pos(hp.sb as nat); lemma_pow2_pos(hp.wsb as nat); }
    let mut k: usize = 0;
    while k < m
        invariant
            lo <= hi <= kv.len(), kv == keys@, m == hi - lo, hi < 0x8000_0000, hp_ok(hp), k <= m,
            hg@.len() == k, cv@.len() == k, gs@.len() == k, cs@.len() == k,
            forall|q: int| 0 <= q < k ==> #[trigger] hg@[q] as int == hgv(kv, hp, lo + q),
            forall|q: int| 0 <= q < k ==> #[trigger] cv@[q] as int == hcv(kv, hp, lo + q),
            forall|q: int| 0 <= q < k ==> #[trigger] gs@[q] as int == gsg(kv, hp, lo + q) && gs@[q] < NSEG,
            forall|q: int| 0 <= q < k ==> #[trigger] cs@[q] as int == csg(kv, hp, lo + q) && cs@[q] < NSEG,
        decreases m - k,
    {
        let v = keys[lo + k];
        let g = hmask_exec(v, hp.gmul, hp.gmask);
        let c = hmask_exec(v, hp.cmul, hp.cmask);
        let sg = g >> hp.sb;
        let w = c >> 6u64;
        let sc = w >> hp.wsb;
        proof {
            lemma_key_segs(kv, hp, lo + k);
            lemma_u64_shr_is_div(g, hp.sb);
            lemma_u64_shr_is_div(w, hp.wsb);
            lemma_word_pos(c);
            assert(sg as int == gsg(kv, hp, lo + k));
            assert(sc as int == csg(kv, hp, lo + k));
        }
        hg.push(g as u32);
        cv.push(c as u32);
        gs.push(sg as u32);
        cs.push(sc as u32);
        k = k + 1;
    }
    let ghost gsv = gsegs(kv, hp, lo as int, m as int);
    let ghost csv = csegs(kv, hp, lo as int, m as int);
    proof {
        assert forall|q: int| 0 <= q < m implies #[trigger] gs@[q] == gsv[q] by {}
        assert forall|q: int| 0 <= q < m implies #[trigger] cs@[q] == csv[q] by {}
        assert(gs@ =~= gsv);
        assert(cs@ =~= csv);
    }
    let a = build_hidx(&gs, m, NSEG);
    let b = build_hidx(&cs, m, NSEG);
    match a {
        Some(ha) => match b {
            Some(hb) => {
                let gso = in_order(&hg, &ha.perm);
                let cso = in_order(&cv, &hb.perm);
                (hg, ha, cv, hb, true, gso, cso)
            },
            None => (hg, empty_hidx(), cv, empty_hidx(), false, Vec::new(), Vec::new()),
        },
        None => (hg, empty_hidx(), cv, empty_hidx(), false, Vec::new(), Vec::new()),
    }
}

/// `v[p[j]]` for every `j` (0 where `p[j]` is out of range).
fn in_order(v: &Vec<u32>, p: &Vec<u32>) -> (r: Vec<u32>)
    ensures r@.len() == p@.len(), forall|j: int| 0 <= j < r@.len() && p@[j] < v@.len() ==> #[trigger] r@[j] == v@[p@[j] as int],
{
    let n = p.len();
    let m = v.len();
    let mut r: Vec<u32> = Vec::with_capacity(n);
    let mut j: usize = 0;
    while j < n
        invariant n == p@.len(), m == v@.len(), j <= n, r@.len() == j,
            forall|j2: int| 0 <= j2 < j && p@[j2] < m ==> #[trigger] r@[j2] == v@[p@[j2] as int],
        decreases n - j,
    {
        let k = p[j] as usize;
        r.push(if k < m { v[k] } else { 0 });
        j = j + 1;
    }
    r
}

pub struct BTask {
    pub keys: Arc<Vec<i64>>,
    pub lo: usize,
    pub hi: usize,
    pub hp: HP,
}

impl WorkerTask for BTask {
    type Output = BOut;

    open spec fn pre(&self) -> bool {
        self.lo <= self.hi <= (*self.keys)@.len() && self.hi < 0x8000_0000 && hp_ok(self.hp)
    }

    open spec fn post(&self, o: BOut) -> bool {
        bout_ok(o, (*self.keys)@, self.hp, self.lo as int, self.hi as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (o: BOut) {
        let BTask { keys, lo, hi, hp } = self;
        b_run(&*keys, lo, hi, hp)
    }
}

/// The pass-1 outputs of the `nt` even splits of the `n` keys.
pub open spec fn bouts_ok(bo: Seq<BOut>, keys: Seq<i64>, hp: HP, nt: int) -> bool {
    &&& bo.len() == nt && nt >= 1
    &&& forall|t: int| 0 <= t < nt ==> #[trigger] (bo[t].4) && bout_ok(bo[t], keys, hp, split(keys.len() as int, nt, t), split(keys.len() as int, nt, t + 1))
}

/// The split holding position `i`.
pub proof fn lemma_split_of(n: int, k: int, i: int) -> (t: int)
    requires n >= 0, k > 0, 0 <= i < n,
    ensures 0 <= t < k, split(n, k, t) <= i < split(n, k, t + 1),
    decreases k,
{
    lemma_split(n, k, 0, k);
    lemma_split_find(n, k, i, k - 1)
}

proof fn lemma_split_find(n: int, k: int, i: int, t: int) -> (r: int)
    requires n >= 0, k > 0, 0 <= i < n, 0 <= t < k, i < split(n, k, t + 1),
    ensures 0 <= r < k, split(n, k, r) <= i < split(n, k, r + 1),
    decreases t,
{
    lemma_split(n, k, t, t + 1);
    if split(n, k, t) <= i {
        t
    } else {
        lemma_split(n, k, 0, t);
        lemma_split_find(n, k, i, t - 1)
    }
}

/// Pass 2 output of segment `s`: the group index of its groups (positions offset by `base`), its coarse words, the
/// count of its set coarse bits, whether a group holds more than `GROUP_MAX` keys; `.6`: built.
pub type SOut = (Vec<u32>, Vec<u32>, Vec<u32>, Vec<u64>, usize, bool, bool);

/// The piece's positions `[o.1[x], o.2[x])` hold, at `o.0[j - base]`, the keys of group `s * gl + x`, ascending, and
/// every key of the segment; its words hold the coarse bit of every key of the coarse segment.
pub open spec fn sout_ok(o: SOut, keys: Seq<i64>, hp: HP, s: int, base: int) -> bool {
    o.6 ==> {
        &&& o.1@.len() == hp.gl && o.2@.len() == hp.gl && o.3@.len() == hp.wpc
        &&& forall|x: int| 0 <= x < hp.gl ==> base <= #[trigger] o.1@[x] && o.1@[x] <= o.2@[x] && o.2@[x] <= base + o.0@.len()
        &&& forall|x: int, j: int| #![trigger o.1@[x], o.0@[j - base]] 0 <= x < hp.gl && o.1@[x] <= j < o.2@[x] ==>
            o.0@[j - base] < keys.len() && hgv(keys, hp, o.0@[j - base] as int) == s * hp.gl + x
        &&& forall|x: int, j: int, j2: int| #![trigger o.1@[x], o.0@[j - base], o.0@[j2 - base]] 0 <= x < hp.gl && o.1@[x] <= j < j2 < o.2@[x] ==>
            o.0@[j - base] < o.0@[j2 - base]
        &&& forall|i: int| 0 <= i < keys.len() && #[trigger] gsg(keys, hp, i) == s ==>
            exists|j: int| o.1@[hgv(keys, hp, i) - s * hp.gl] <= j < o.2@[hgv(keys, hp, i) - s * hp.gl] && #[trigger] o.0@[j - base] as int == i
        &&& forall|i: int| 0 <= i < keys.len() && #[trigger] csg(keys, hp, i) == s ==>
            wbit(o.3@, hcv(keys, hp, i) - s * 64 * hp.wpc)
    }
}

/// The keys of group segment `s`, ascending, with their groups less `s * gl`: from every split, in split order.
fn s_collect(keys: &Vec<i64>, bo: &Vec<BOut>, nt: usize, s: usize, hp: HP) -> (r: (Vec<u32>, Vec<u32>))
    requires bouts_ok(bo@, keys@, hp, nt as int), s < NSEG, hp_ok(hp), keys@.len() < 0x8000_0000,
    ensures
        r.0@.len() == r.1@.len(),
        forall|q: int| 0 <= q < r.0@.len() ==> (#[trigger] r.0@[q]) < keys@.len() && gsg(keys@, hp, r.0@[q] as int) == s
            && r.1@[q] as int == hgv(keys@, hp, r.0@[q] as int) - s * hp.gl && r.1@[q] < hp.gl,
        forall|q: int, q2: int| 0 <= q < q2 < r.0@.len() ==> #[trigger] r.0@[q] < #[trigger] r.0@[q2],
        forall|i: int| 0 <= i < keys@.len() && #[trigger] gsg(keys@, hp, i) == s ==> exists|q: int| 0 <= q < r.0@.len() && #[trigger] r.0@[q] as int == i,
{
    let ghost kv = keys@;
    let n = keys.len();
    proof {
        assert((s as int) * (hp.gl as int) < 0x8000_0000) by (nonlinear_arith) requires s < 64, 64 * hp.gl <= 0x8000_0000;
    }
    let sbase: u64 = (s as u64) * hp.gl;
    // the size of the segment, so that the lists never grow
    let mut tot: usize = 0;
    let mut t: usize = 0;
    while t < nt
        invariant t <= nt, bo@.len() == nt,
        decreases nt - t,
    {
        let h = &bo[t].1;
        if s < h.fill.len() && s < h.start.len() && h.fill[s] >= h.start[s] {
            let c = (h.fill[s] - h.start[s]) as usize;
            tot = if tot <= usize::MAX - c { tot + c } else { tot };
        }
        t = t + 1;
    }
    let mut mm: Vec<u32> = Vec::with_capacity(tot);
    let mut lg: Vec<u32> = Vec::with_capacity(tot);
    let mut t: usize = 0;
    proof { lemma_split(n as int, nt as int, 0, 0); lemma_pow2_pos(hp.sb as nat); }
    while t < nt
        invariant
            bouts_ok(bo@, kv, hp, nt as int), kv == keys@, n == kv.len(), n < 0x8000_0000, s < NSEG, hp_ok(hp), t <= nt,
            sbase as int == s * hp.gl,
            mm@.len() == lg@.len(),
            forall|q: int| 0 <= q < mm@.len() ==> (#[trigger] mm@[q]) < split(n as int, nt as int, t as int) && gsg(kv, hp, mm@[q] as int) == s
                && lg@[q] as int == hgv(kv, hp, mm@[q] as int) - s * hp.gl && lg@[q] < hp.gl,
            forall|q: int, q2: int| 0 <= q < q2 < mm@.len() ==> #[trigger] mm@[q] < #[trigger] mm@[q2],
            forall|i: int| 0 <= i < split(n as int, nt as int, t as int) && #[trigger] gsg(kv, hp, i) == s ==>
                exists|q: int| 0 <= q < mm@.len() && #[trigger] mm@[q] as int == i,
        decreases nt - t,
    {
        let ghost lo = split(n as int, nt as int, t as int);
        let ghost hi = split(n as int, nt as int, t as int + 1);
        proof {
            lemma_split(n as int, nt as int, t as int, t as int + 1);
            lemma_split(n as int, nt as int, t as int + 1, nt as int);
            assert(bo@[t as int].4 && bout_ok(bo@[t as int], kv, hp, lo, hi));
        }
        let lo_e = split_exec(n, nt, t);
        let o = &bo[t];
        let ghost gsv = gsegs(kv, hp, lo, hi - lo);
        proof {
            assert(grp_ok(o.1.perm@, o.1.start@, o.1.fill@, gsv, hi - lo, s as int));
        }
        let mut j = o.1.start[s] as usize;
        let e = o.1.fill[s] as usize;
        let ghost j0 = j as int;
        let ghost m0 = mm@.len();
        while j < e
            invariant
                bouts_ok(bo@, kv, hp, nt as int), kv == keys@, n == kv.len(), n < 0x8000_0000, s < NSEG, hp_ok(hp), t < nt,
                sbase as int == s * hp.gl, lo == lo_e as int, lo == split(n as int, nt as int, t as int), hi == split(n as int, nt as int, t as int + 1),
                0 <= lo <= hi <= n, *o == bo@[t as int], o.4, bout_ok(*o, kv, hp, lo, hi), gsv == gsegs(kv, hp, lo, hi - lo),
                grp_ok(o.1.perm@, o.1.start@, o.1.fill@, gsv, hi - lo, s as int), o.1.ng == NSEG,
                j0 == o.1.start@[s as int], e == o.1.fill@[s as int], j0 <= j <= e, m0 <= mm@.len(), mm@.len() == lg@.len(),
                forall|q: int| 0 <= q < mm@.len() ==> (#[trigger] mm@[q]) < hi && gsg(kv, hp, mm@[q] as int) == s
                    && lg@[q] as int == hgv(kv, hp, mm@[q] as int) - s * hp.gl && lg@[q] < hp.gl,
                forall|q: int| 0 <= q < m0 ==> (#[trigger] mm@[q]) < lo,
                forall|q: int, j2: int| 0 <= q < mm@.len() && j <= j2 < e ==> (#[trigger] mm@[q]) < lo + #[trigger] o.1.perm@[j2],
                forall|q: int, q2: int| 0 <= q < q2 < mm@.len() ==> #[trigger] mm@[q] < #[trigger] mm@[q2],
                forall|i: int| 0 <= i < lo && #[trigger] gsg(kv, hp, i) == s ==> exists|q: int| 0 <= q < mm@.len() && #[trigger] mm@[q] as int == i,
                forall|j2: int| j0 <= j2 < j ==> exists|q: int| 0 <= q < mm@.len() && #[trigger] mm@[q] as int == lo + #[trigger] o.1.perm@[j2],
            decreases e - j,
        {
            let k = o.1.perm[j] as usize;
            proof {
                assert(k < hi - lo);
                assert(gsv[k as int] == s);
            }
            let i = lo_e + k;
            proof { assert(o.1.fill@[s as int] <= o.1.perm@.len()); }
            let g = o.5[j];
            proof {
                assert(g == o.0@[k as int]);
                assert(g as int == hgv(kv, hp, lo + k));
                lemma_key_segs(kv, hp, i as int);
                assert(gsg(kv, hp, i as int) == s);
            }
            let ghost (mp, lp) = (mm@, lg@);
            mm.push(i as u32);
            lg.push(((g as u64) - sbase) as u32);
            proof {
                assert forall|q: int, j2: int| 0 <= q < mm@.len() && j + 1 <= j2 < e implies (#[trigger] mm@[q]) < lo + #[trigger] o.1.perm@[j2] by {
                    assert(o.1.perm@[j as int] < o.1.perm@[j2]);
                    if q < mp.len() { assert(mm@[q] == mp[q]); }
                }
                assert forall|q: int, q2: int| 0 <= q < q2 < mm@.len() implies #[trigger] mm@[q] < #[trigger] mm@[q2] by {
                    if q2 < mp.len() { assert(mm@[q] == mp[q] && mm@[q2] == mp[q2]); }
                    else { assert(mm@[q] == mp[q]); assert(mp[q] < lo + o.1.perm@[j as int]); }
                }
                assert forall|q: int| 0 <= q < mm@.len() implies (#[trigger] mm@[q]) < hi && gsg(kv, hp, mm@[q] as int) == s
                    && lg@[q] as int == hgv(kv, hp, mm@[q] as int) - s * hp.gl && lg@[q] < hp.gl by {
                    if q < mp.len() { assert(mm@[q] == mp[q] && lg@[q] == lp[q]); }
                }
                assert forall|q: int| 0 <= q < m0 implies (#[trigger] mm@[q]) < lo by { assert(mm@[q] == mp[q]); }
                assert forall|i2: int| 0 <= i2 < lo && #[trigger] gsg(kv, hp, i2) == s implies exists|q: int| 0 <= q < mm@.len() && #[trigger] mm@[q] as int == i2 by {
                    let q = choose|q: int| 0 <= q < mp.len() && #[trigger] mp[q] as int == i2;
                    assert(mm@[q] == mp[q]);
                }
                assert forall|j2: int| j0 <= j2 < j + 1 implies exists|q: int| 0 <= q < mm@.len() && #[trigger] mm@[q] as int == lo + #[trigger] o.1.perm@[j2] by {
                    if j2 < j {
                        let q = choose|q: int| 0 <= q < mp.len() && #[trigger] mp[q] as int == lo + o.1.perm@[j2];
                        assert(mm@[q] == mp[q]);
                    } else {
                        assert(mm@[mp.len() as int] as int == lo + o.1.perm@[j2]);
                    }
                }
            }
            j = j + 1;
        }
        proof {
            assert forall|i: int| 0 <= i < hi && #[trigger] gsg(kv, hp, i) == s implies exists|q: int| 0 <= q < mm@.len() && #[trigger] mm@[q] as int == i by {
                if i >= lo {
                    let k = i - lo;
                    assert(gsv[k] as int == gsg(kv, hp, lo + k));
                    lemma_key_segs(kv, hp, i);
                    assert(gsv[k] == s as u32);
                    assert(in_grp(o.1.perm@, o.1.start@, o.1.fill@, k, gsv[k] as int));
                    let j2 = choose|j2: int| o.1.start@[s as int] <= j2 < o.1.fill@[s as int] && #[trigger] o.1.perm@[j2] as int == k;
                    assert(o.1.perm@[j2] as int == k);
                }
            }
        }
        t = t + 1;
    }
    proof { lemma_split(n as int, nt as int, nt as int, nt as int); }
    (mm, lg)
}

/// The coarse words of coarse segment `s`.
fn s_coarse(keys: &Vec<i64>, bo: &Vec<BOut>, nt: usize, s: usize, hp: HP) -> (r: (Vec<u64>, usize))
    requires bouts_ok(bo@, keys@, hp, nt as int), s < NSEG, hp_ok(hp), keys@.len() < 0x8000_0000,
    ensures
        r.0@.len() == hp.wpc,
        forall|i: int| 0 <= i < keys@.len() && #[trigger] csg(keys@, hp, i) == s ==> wbit(r.0@, hcv(keys@, hp, i) - s * 64 * hp.wpc),
{
    let ghost kv = keys@;
    let n = keys.len();
    proof { lemma_pow2_pos(hp.wsb as nat); }
    proof {
        assert((s as int) * 64 * (hp.wpc as int) < 0x1_0000_0000) by (nonlinear_arith) requires s < 64, 4096 * hp.wpc <= 0x1_0000_0000;
    }
    let cbase: u64 = (s as u64) * 64 * hp.wpc;
    let wn = hp.wpc as usize;
    let mut words: Vec<u64> = vec![0u64; wn];
    let mut cnt: usize = 0;
    let mut t: usize = 0;
    proof { lemma_split(n as int, nt as int, 0, 0); }
    while t < nt
        invariant
            bouts_ok(bo@, kv, hp, nt as int), kv == keys@, n == kv.len(), n < 0x8000_0000, s < NSEG, hp_ok(hp), t <= nt,
            cbase as int == s * 64 * hp.wpc, words@.len() == hp.wpc, wn as int == hp.wpc as int,
            forall|i: int| 0 <= i < split(n as int, nt as int, t as int) && #[trigger] csg(kv, hp, i) == s ==> wbit(words@, hcv(kv, hp, i) - s * 64 * hp.wpc),
        decreases nt - t,
    {
        let ghost lo = split(n as int, nt as int, t as int);
        let ghost hi = split(n as int, nt as int, t as int + 1);
        proof {
            lemma_split(n as int, nt as int, t as int, t as int + 1);
            lemma_split(n as int, nt as int, t as int + 1, nt as int);
            assert(bo@[t as int].4 && bout_ok(bo@[t as int], kv, hp, lo, hi));
        }
        let o = &bo[t];
        let ghost csv = csegs(kv, hp, lo, hi - lo);
        proof { assert(grp_ok(o.3.perm@, o.3.start@, o.3.fill@, csv, hi - lo, s as int)); }
        let mut j = o.3.start[s] as usize;
        let e = o.3.fill[s] as usize;
        let ghost j0 = j as int;
        while j < e
            invariant
                bouts_ok(bo@, kv, hp, nt as int), kv == keys@, n == kv.len(), n < 0x8000_0000, s < NSEG, hp_ok(hp), t < nt,
                cbase as int == s * 64 * hp.wpc, words@.len() == hp.wpc, wn as int == hp.wpc as int,
                lo == split(n as int, nt as int, t as int), hi == split(n as int, nt as int, t as int + 1), 0 <= lo <= hi <= n,
                *o == bo@[t as int], o.4, bout_ok(*o, kv, hp, lo, hi), csv == csegs(kv, hp, lo, hi - lo),
                grp_ok(o.3.perm@, o.3.start@, o.3.fill@, csv, hi - lo, s as int),
                j0 == o.3.start@[s as int], e == o.3.fill@[s as int], j0 <= j <= e,
                forall|i: int| 0 <= i < lo && #[trigger] csg(kv, hp, i) == s ==> wbit(words@, hcv(kv, hp, i) - s * 64 * hp.wpc),
                forall|j2: int| j0 <= j2 < j ==> wbit(words@, hcv(kv, hp, lo + #[trigger] o.3.perm@[j2]) - s * 64 * hp.wpc),
            decreases e - j,
        {
            let k = o.3.perm[j] as usize;
            proof { assert(k < hi - lo); assert(csv[k as int] == s); }
            proof { assert(o.3.fill@[s as int] <= o.3.perm@.len()); }
            let c = o.6[j];
            proof {
                assert(c == o.2@[k as int]);
                assert(c as int == hcv(kv, hp, lo + k));
                lemma_key_segs(kv, hp, lo + k);
            }
            let lv = (c as u64) - cbase;
            proof {
                assert((lv as int) < 64 * hp.wpc);
                assert((lv as int) / 64 < hp.wpc as int) by (nonlinear_arith) requires 0 <= lv < 64 * hp.wpc;
            }
            let ghost w0 = words@;
            if !wbit_test(&words, wn, lv) {
                cnt = if cnt < usize::MAX { cnt + 1 } else { cnt };
            }
            wbit_set(&mut words, lv);
            proof {
                assert forall|i: int| 0 <= i < lo && #[trigger] csg(kv, hp, i) == s implies wbit(words@, hcv(kv, hp, i) - s * 64 * hp.wpc) by {
                    assert(wbit(w0, hcv(kv, hp, i) - s * 64 * hp.wpc));
                }
                assert forall|j2: int| j0 <= j2 < j + 1 implies wbit(words@, hcv(kv, hp, lo + #[trigger] o.3.perm@[j2]) - s * 64 * hp.wpc) by {
                    if j2 < j { assert(wbit(w0, hcv(kv, hp, lo + o.3.perm@[j2]) - s * 64 * hp.wpc)); }
                }
            }
            j = j + 1;
        }
        proof {
            assert forall|i: int| 0 <= i < hi && #[trigger] csg(kv, hp, i) == s implies wbit(words@, hcv(kv, hp, i) - s * 64 * hp.wpc) by {
                if i >= lo {
                    let k = i - lo;
                    lemma_key_segs(kv, hp, i);
                    assert(csv[k] == s as u32);
                    assert(in_grp(o.3.perm@, o.3.start@, o.3.fill@, k, csv[k] as int));
                    let j2 = choose|j2: int| o.3.start@[s as int] <= j2 < o.3.fill@[s as int] && #[trigger] o.3.perm@[j2] as int == k;
                    assert(wbit(words@, hcv(kv, hp, lo + o.3.perm@[j2]) - s * 64 * hp.wpc));
                }
            }
        }
        t = t + 1;
    }
    proof { lemma_split(n as int, nt as int, nt as int, nt as int); }
    (words, cnt)
}

fn s_fail() -> (o: SOut)
    ensures !o.6,
{
    (Vec::new(), Vec::new(), Vec::new(), Vec::new(), 0, false, false)
}

fn s_run(keys: &Vec<i64>, bo: &Vec<BOut>, nt: usize, s: usize, base: usize, hp: HP) -> (o: SOut)
    requires bouts_ok(bo@, keys@, hp, nt as int), s < NSEG, hp_ok(hp), keys@.len() < 0x8000_0000,
    ensures sout_ok(o, keys@, hp, s as int, base as int),
{
    let ghost kv = keys@;
    let (mm, lg) = s_collect(keys, bo, nt, s, hp);
    let m = mm.len();
    if m >= 0x8000_0000 || base >= 0x8000_0000 {
        return s_fail();
    }
    proof { lemma_pow2_pos(hp.sb as nat); }
    let gl = hp.gl as usize;
    proof {
        assert(gl as int == hp.gl as int);
        assert forall|q: int| 0 <= q < m implies (#[trigger] lg@[q]) < gl by { assert(mm@[q] < kv.len()); }
    }
    let hl = match build_hidx(&lg, m, gl) { Some(h) => h, None => { return s_fail(); } };
    let np = hl.perm.len();
    if np >= 0x8000_0000 {
        return s_fail();
    }
    // the keys at the index's positions
    let mut perm: Vec<u32> = Vec::with_capacity(np);
    let mut j: usize = 0;
    while j < np
        invariant
            np == hl.perm@.len(), j <= np, perm@.len() == j, m == mm@.len(),
            forall|j2: int| 0 <= j2 < j && (hl.perm@[j2] as int) < m ==> #[trigger] perm@[j2] == mm@[hl.perm@[j2] as int],
        decreases np - j,
    {
        let q = hl.perm[j] as usize;
        let v = if q < m { mm[q] } else { 0 };
        perm.push(v);
        j = j + 1;
    }
    let mut start: Vec<u32> = Vec::with_capacity(gl);
    let mut fill: Vec<u32> = Vec::with_capacity(gl);
    let b32 = base as u32;
    let mut x: usize = 0;
    while x < gl
        invariant
            hidx_ok(hl, lg@, m as int), hl.ng == gl, gl as int == hp.gl, x <= gl, start@.len() == x, fill@.len() == x,
            np == hl.perm@.len(), np < 0x8000_0000, base < 0x8000_0000, b32 as int == base as int,
            forall|x2: int| 0 <= x2 < x ==> #[trigger] start@[x2] as int == base + hl.start@[x2] && fill@[x2] as int == base + hl.fill@[x2],
        decreases gl - x,
    {
        proof { assert(grp_ok(hl.perm@, hl.start@, hl.fill@, lg@, m as int, x as int)); }
        start.push(b32 + hl.start[x]);
        fill.push(b32 + hl.fill[x]);
        x = x + 1;
    }
    proof { assert(start@.len() == gl && fill@.len() == gl); }
    let (words, cnt) = s_coarse(keys, bo, nt, s, hp);
    let long = hidx_long(&hl, GROUP_MAX);
    let o = (perm, start, fill, words, cnt, long, true);
    proof {
        let b = base as int;
        assert(o.0@.len() == np);
        assert forall|x: int| 0 <= x < hp.gl implies base <= #[trigger] o.1@[x] && o.1@[x] <= o.2@[x] && o.2@[x] <= b + o.0@.len() by {
            assert(grp_ok(hl.perm@, hl.start@, hl.fill@, lg@, m as int, x));
            assert(0 <= x < gl);
            assert(start@[x] as int == b + hl.start@[x]);
            assert(o.1@ == start@);
            assert(o.1@[x] as int == b + hl.start@[x] && o.2@[x] as int == b + hl.fill@[x]);
            assert(hl.fill@[x] <= hl.perm@.len());
        }
        assert forall|x: int, j: int| #![trigger o.1@[x], o.0@[j - b]] 0 <= x < hp.gl && o.1@[x] <= j < o.2@[x] implies
            o.0@[j - b] < kv.len() && hgv(kv, hp, o.0@[j - b] as int) == s * hp.gl + x by {
            assert(grp_ok(hl.perm@, hl.start@, hl.fill@, lg@, m as int, x));
            let q = hl.perm@[j - b];
            assert(q < m && lg@[q as int] as int == x);
            assert(o.0@[j - b] == mm@[q as int]);
        }
        assert forall|x: int, j: int, j2: int| #![trigger o.1@[x], o.0@[j - b], o.0@[j2 - b]] 0 <= x < hp.gl && o.1@[x] <= j < j2 < o.2@[x] implies
            o.0@[j - b] < o.0@[j2 - b] by {
            assert(grp_ok(hl.perm@, hl.start@, hl.fill@, lg@, m as int, x));
            let (q, q2) = (hl.perm@[j - b], hl.perm@[j2 - b]);
            assert(q < q2 && q2 < m);
            assert(o.0@[j - b] == mm@[q as int] && o.0@[j2 - b] == mm@[q2 as int]);
        }
        assert forall|i: int| 0 <= i < kv.len() && #[trigger] gsg(kv, hp, i) == s implies
            exists|j: int| o.1@[hgv(kv, hp, i) - s * hp.gl] <= j < o.2@[hgv(kv, hp, i) - s * hp.gl] && #[trigger] o.0@[j - b] as int == i by {
            let q = choose|q: int| 0 <= q < mm@.len() && #[trigger] mm@[q] as int == i;
            let x = lg@[q] as int;
            assert(x == hgv(kv, hp, i) - s * hp.gl);
            assert(in_grp(hl.perm@, hl.start@, hl.fill@, q, lg@[q] as int));
            let jl = choose|jl: int| hl.start@[x] <= jl < hl.fill@[x] && #[trigger] hl.perm@[jl] as int == q;
            assert(grp_ok(hl.perm@, hl.start@, hl.fill@, lg@, m as int, x));
            assert(o.0@[(jl + b) - b] == mm@[q]);
            assert(o.1@[x] <= jl + b < o.2@[x]);
        }
    }
    o
}

pub struct STask {
    pub keys: Arc<Vec<i64>>,
    pub bo: Arc<Vec<BOut>>,
    pub nt: usize,
    pub s: usize,
    pub base: usize,
    pub hp: HP,
}

impl WorkerTask for STask {
    type Output = SOut;

    open spec fn pre(&self) -> bool {
        bouts_ok((*self.bo)@, (*self.keys)@, self.hp, self.nt as int) && self.s < NSEG && hp_ok(self.hp)
            && (*self.keys)@.len() < 0x8000_0000
    }

    open spec fn post(&self, o: SOut) -> bool {
        sout_ok(o, (*self.keys)@, self.hp, self.s as int, self.base as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        let a = self.s as u64;
        (a, if a < 0xFFFF_FFFF { a + 1 } else { a })
    }

    fn run(self) -> (o: SOut) {
        let STask { keys, bo, nt, s, base, hp } = self;
        s_run(&*keys, &*bo, nt, s, base, hp)
    }
}

/// `dst` followed by `src`.
pub fn append_u32(dst: &mut Vec<u32>, src: &[u32])
    ensures final(dst)@ == old(dst)@ + src@,
{
    let ghost d0 = dst@;
    dst.extend_from_slice(src);
    proof {
        assert forall|i: int| d0.len() <= i < dst@.len() implies #[trigger] dst@[i] == src@[i - d0.len()] by {
            assert(vstd::pervasive::cloned(src@[i - d0.len()], dst@[i]));
        }
        assert(dst@ =~= d0 + src@);
    }
}

/// `dst` followed by `src`.
pub fn append_u64(dst: &mut Vec<u64>, src: &[u64])
    ensures final(dst)@ == old(dst)@ + src@,
{
    let ghost d0 = dst@;
    dst.extend_from_slice(src);
    proof {
        assert forall|i: int| d0.len() <= i < dst@.len() implies #[trigger] dst@[i] == src@[i - d0.len()] by {
            assert(vstd::pervasive::cloned(src@[i - d0.len()], dst@[i]));
        }
        assert(dst@ =~= d0 + src@);
    }
}

/// The parallel set's sizes for `n` keys under the multipliers `cmul`, `gmul`: at least `n` groups and `16 n` coarse
/// bits, powers of two (`None` when `n >= 2^26`).
fn hp_of(n: usize, cmul: u64, gmul: u64) -> (r: Option<HP>)
    ensures r matches Some(hp) ==> hp_ok(hp) && hp.gmul == gmul && hp.cmul == cmul && hp.gmask as int + 1 >= n && n < 0x0400_0000,
{
    if n >= 0x0400_0000 {
        return None;
    }
    let mut gl: u64 = 1;
    let mut sb: u64 = 0;
    proof { vstd::arithmetic::power2::lemma2_to64(); }
    while sb < 25 && gl * 64 < n as u64
        invariant gl as int == pow2(sb as nat), 1 <= gl, gl * 64 <= 0x0800_0000, n < 0x0400_0000, sb <= 25,
        decreases 25 - sb,
    {
        proof { lemma_pow2_unfold((sb + 1) as nat); }
        gl = gl * 2;
        sb = sb + 1;
    }
    let mut wpc: u64 = 1;
    let mut wsb: u64 = 0;
    while wsb < 25 && wpc * 4096 < 16 * (n as u64)
        invariant wpc as int == pow2(wsb as nat), 1 <= wpc, wpc * 4096 <= 0x8000_0000, n < 0x0400_0000, wsb <= 25,
        decreases 25 - wsb,
    {
        proof { lemma_pow2_unfold((wsb + 1) as nat); }
        wpc = wpc * 2;
        wsb = wsb + 1;
    }
    if gl * 64 < n as u64 || wpc * 4096 < 16 * (n as u64) {
        return None;
    }
    proof {
        assert(sb < 32 && gl as int == pow2(sb as nat));
        assert((gl * 64 - 1) as int + 1 == NSEG * gl);
        assert(wsb < 32 && wpc as int == pow2(wsb as nat));
        assert((wpc * 4096 - 1) as int + 1 == 64 * NSEG * wpc);
    }
    Some(HP { gmul, gmask: gl * 64 - 1, gl, sb, cmul, cmask: wpc * 4096 - 1, wpc, wsb })
}

/// The global index so far: the groups of the first `s` segments and the coarse words of the first `s` coarse
/// segments.
pub open spec fn asm_ok(perm: Seq<u32>, start: Seq<u32>, fill: Seq<u32>, coarse: Seq<u64>, hg: Seq<u32>, keys: Seq<i64>, hp: HP, s: int) -> bool {
    let n = keys.len() as int;
    &&& start.len() == s * hp.gl && fill.len() == s * hp.gl && coarse.len() == s * hp.wpc
    &&& forall|g: int| 0 <= g < s * hp.gl ==> #[trigger] grp_ok(perm, start, fill, hg, n, g)
    &&& forall|i: int| 0 <= i < n && gsg(keys, hp, i) < s ==> #[trigger] in_grp(perm, start, fill, i, hg[i] as int)
    &&& forall|i: int| 0 <= i < n && csg(keys, hp, i) < s ==> #[trigger] wbit(coarse, hcv(keys, hp, i))
}

/// Appending the piece of segment `s` keeps `asm_ok` for `s + 1` segments.
proof fn lemma_asm_step(perm: Seq<u32>, start: Seq<u32>, fill: Seq<u32>, coarse: Seq<u64>, hg: Seq<u32>, keys: Seq<i64>, hp: HP, s: int, o: SOut)
    requires
        hp_ok(hp), 0 <= s < NSEG, keys.len() < 0x8000_0000, hg.len() == keys.len(),
        forall|i: int| 0 <= i < keys.len() ==> #[trigger] hg[i] as int == hgv(keys, hp, i),
        asm_ok(perm, start, fill, coarse, hg, keys, hp, s),
        o.6, sout_ok(o, keys, hp, s, perm.len() as int),
        forall|g: int| 0 <= g < s * hp.gl ==> #[trigger] fill[g] <= perm.len(),
    ensures
        asm_ok(perm + o.0@, start + o.1@, fill + o.2@, coarse + o.3@, hg, keys, hp, s + 1),
        forall|g: int| 0 <= g < (s + 1) * hp.gl ==> #[trigger] (fill + o.2@)[g] <= (perm + o.0@).len(),
{
    let n = keys.len() as int;
    let b = perm.len() as int;
    let (p2, s2, f2, c2) = (perm + o.0@, start + o.1@, fill + o.2@, coarse + o.3@);
    let gl = hp.gl as int;
    let wpc = hp.wpc as int;
    lemma_pow2_pos(hp.sb as nat);
    lemma_pow2_pos(hp.wsb as nat);
    assert(s2.len() == (s + 1) * gl && f2.len() == (s + 1) * gl && c2.len() == (s + 1) * wpc) by (nonlinear_arith)
        requires s2.len() == s * gl + gl, f2.len() == s * gl + gl, c2.len() == s * wpc + wpc;
    assert forall|g: int| 0 <= g < (s + 1) * gl implies #[trigger] grp_ok(p2, s2, f2, hg, n, g) && f2[g] <= p2.len() by {
        if g < s * gl {
            assert(grp_ok(perm, start, fill, hg, n, g));
            assert(s2[g] == start[g] && f2[g] == fill[g]);
            assert forall|j: int| s2[g] <= j < f2[g] implies (#[trigger] p2[j]) < n && hg[p2[j] as int] as int == g by {
                assert(p2[j] == perm[j]);
            }
            assert forall|j: int, k: int| s2[g] <= j < k < f2[g] implies #[trigger] p2[j] < #[trigger] p2[k] by {
                assert(p2[j] == perm[j] && p2[k] == perm[k]);
            }
        } else {
            let x = g - s * gl;
            assert(0 <= x < gl) by (nonlinear_arith) requires s * gl <= g < (s + 1) * gl, x == g - s * gl;
            assert(s2[g] == o.1@[x] && f2[g] == o.2@[x]);
            assert(b <= o.1@[x] && o.1@[x] <= o.2@[x] && o.2@[x] <= b + o.0@.len());
            assert forall|j: int| s2[g] <= j < f2[g] implies (#[trigger] p2[j]) < n && hg[p2[j] as int] as int == g by {
                assert(p2[j] == o.0@[j - b]);
                assert(o.0@[j - b] < n && hgv(keys, hp, o.0@[j - b] as int) == s * gl + x);
            }
            assert forall|j: int, k: int| s2[g] <= j < k < f2[g] implies #[trigger] p2[j] < #[trigger] p2[k] by {
                assert(p2[j] == o.0@[j - b] && p2[k] == o.0@[k - b]);
                assert(o.0@[j - b] < o.0@[k - b]);
            }
        }
    }
    assert forall|g: int| 0 <= g < (s + 1) * gl implies #[trigger] f2[g] <= p2.len() by {
        assert(grp_ok(p2, s2, f2, hg, n, g));
    }
    assert forall|i: int| 0 <= i < n && gsg(keys, hp, i) < s + 1 implies #[trigger] in_grp(p2, s2, f2, i, hg[i] as int) by {
        lemma_key_segs(keys, hp, i);
        let g = hg[i] as int;
        if gsg(keys, hp, i) < s {
            assert(in_grp(perm, start, fill, i, g));
            let j = choose|j: int| start[g] <= j < fill[g] && #[trigger] perm[j] as int == i;
            assert(g < s * gl) by (nonlinear_arith) requires g < gsg(keys, hp, i) * gl + gl, gsg(keys, hp, i) < s, gl > 0;
            assert(grp_ok(perm, start, fill, hg, n, g));
            assert(s2[g] == start[g] && f2[g] == fill[g] && p2[j] == perm[j]);
        } else {
            let x = g - s * gl;
            let j = choose|j: int| o.1@[x] <= j < o.2@[x] && #[trigger] o.0@[j - b] as int == i;
            assert(s * gl <= g < s * gl + gl);
            assert(s2[g] == o.1@[x] && f2[g] == o.2@[x]);
            assert(b <= o.1@[x]);
            assert(p2[j] == o.0@[j - b]);
        }
    }
    assert forall|i: int| 0 <= i < n && csg(keys, hp, i) < s + 1 implies #[trigger] wbit(c2, hcv(keys, hp, i)) by {
        lemma_key_segs(keys, hp, i);
        let c = hcv(keys, hp, i);
        let cs = csg(keys, hp, i);
        lemma_fundamental_div_mod(c, 64);
        lemma_mod_pos_bound(c, 64);
        if cs < s {
            assert(wbit(coarse, c));
            assert(c / 64 < coarse.len());
            assert(c2[c / 64] == coarse[c / 64]);
        } else {
            let lv = c - s * 64 * wpc;
            assert(wbit(o.3@, lv));
            assert(0 <= lv < 64 * wpc);
            let (q, r) = (c / 64, c % 64);
            assert(lv == (q - s * wpc) * 64 + r) by (nonlinear_arith) requires c == 64 * q + r, lv == c - s * 64 * wpc;
            lemma_fundamental_div_mod_converse(lv, 64, q - s * wpc, r);
            assert(c2[c / 64] == o.3@[lv / 64]);
        }
    }
}

/// One parallel try under the multipliers `cmul`, `gmul`: the set and whether the keys collide under them (as
/// `build_hashed`'s tries); `None` when a size does not fit or a piece failed.
fn try_par(keys: &Vec<i64>, cmul: u64, gmul: u64, dispatch: &mut Dispatch) -> (r: Option<(KeyBits, bool)>)
    ensures r matches Some((kb, _)) ==> kb_ok(kb, ints(keys@)) && !kb.dense && !kb.sorted,
{
    let n = keys.len();
    let hp = match hp_of(n, cmul, gmul) { Some(h) => h, None => { return None; } };
    let ghost kv = keys@;
    let ka = Arc::new(keys.clone());
    proof { assert((*ka)@ == kv); }
    // pass 1: the splits
    let nt = NSEG;
    let mut bt: Vec<BTask> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            nt == NSEG, t <= nt, bt@.len() == t, (*ka)@ == kv, n == kv.len(), n < 0x0400_0000, hp_ok(hp),
            forall|i: int| 0 <= i < t ==> (#[trigger] bt@[i]).pre() && (*bt@[i].keys)@ == kv && bt@[i].hp == hp
                && bt@[i].lo as int == split(n as int, nt as int, i) && bt@[i].hi as int == split(n as int, nt as int, i + 1),
        decreases nt - t,
    {
        let lo = split_exec(n, nt, t);
        let hi = split_exec(n, nt, t + 1);
        proof { lemma_split(n as int, nt as int, t as int, t as int + 1); lemma_split(n as int, nt as int, t as int + 1, nt as int); }
        bt.push(BTask { keys: ka.clone(), lo, hi, hp });
        t = t + 1;
    }
    let ghost btv = bt@;
    let bo = match fork_join(dispatch, bt) { Ok(x) => x, Err(_) => { return None; } };
    let mut t: usize = 0;
    while t < nt
        invariant
            nt == NSEG, t <= nt, bo@.len() == nt, btv.len() == nt,
            forall|i: int| 0 <= i < nt ==> (#[trigger] btv[i]).post(bo@[i]) && (*btv[i].keys)@ == kv && btv[i].hp == hp
                && btv[i].lo as int == split(n as int, nt as int, i) && btv[i].hi as int == split(n as int, nt as int, i + 1),
            forall|i: int| 0 <= i < t ==> (#[trigger] bo@[i]).4,
            hp_ok(hp), n == kv.len(), n < 0x0400_0000, (*ka)@ == kv,
        decreases nt - t,
    {
        if !bo[t].4 {
            return None;
        }
        t = t + 1;
    }
    proof {
        assert forall|i: int| 0 <= i < nt implies #[trigger] (bo@[i].4) && bout_ok(bo@[i], kv, hp, split(kv.len() as int, nt as int, i), split(kv.len() as int, nt as int, i + 1)) by {
            assert(btv[i].post(bo@[i]));
        }
        assert(bouts_ok(bo@, kv, hp, nt as int));
    }
    // the global groups, and the bases of the group segments (positions before them)
    let mut hg: Vec<u32> = Vec::with_capacity(n);
    let mut segn: Vec<usize> = vec![0usize; NSEG];
    let mut t: usize = 0;
    proof { lemma_split(n as int, nt as int, 0, 0); }
    while t < nt
        invariant
            nt == NSEG, t <= nt, bouts_ok(bo@, kv, hp, nt as int), n == kv.len(), segn@.len() == NSEG,
            hp_ok(hp), n < 0x0400_0000, (*ka)@ == kv, bo@.len() == nt,
            hg@.len() == split(n as int, nt as int, t as int),
            forall|i: int| 0 <= i < hg@.len() ==> #[trigger] hg@[i] as int == hgv(kv, hp, i),
        decreases nt - t,
    {
        proof {
            lemma_split(n as int, nt as int, t as int, t as int + 1);
            assert(bo@[t as int].4);
        }
        let ghost h0 = hg@;
        let ghost lo = split(n as int, nt as int, t as int);
        append_u32(&mut hg, bo[t].0.as_slice());
        proof {
            assert forall|i: int| 0 <= i < hg@.len() implies #[trigger] hg@[i] as int == hgv(kv, hp, i) by {
                if i >= lo { assert(hg@[i] == bo@[t as int].0@[i - lo]); } else { assert(hg@[i] == h0[i]); }
            }
        }
        let mut s: usize = 0;
        while s < NSEG
            invariant s <= NSEG, segn@.len() == NSEG, t < nt, bo@.len() == nt,
            decreases NSEG - s,
        {
            let h = &bo[t].1;
            if s < h.ng && s < h.fill.len() && s < h.start.len() && h.fill[s] >= h.start[s] {
                let c = (h.fill[s] - h.start[s]) as usize;
                let v = segn[s];
                segn.set(s, if v <= usize::MAX - c { v + c } else { v });
            }
            s = s + 1;
        }
        t = t + 1;
    }
    proof { lemma_split(n as int, nt as int, nt as int, nt as int); }
    // pass 2: the segments
    let ba = Arc::new(bo);
    let mut st: Vec<STask> = Vec::new();
    let mut bases: Vec<usize> = Vec::new();
    let mut base: usize = 0;
    let mut s: usize = 0;
    while s < NSEG
        invariant
            s <= NSEG, st@.len() == s, bases@.len() == s, (*ka)@ == kv, n == kv.len(), n < 0x0400_0000, hp_ok(hp),
            bouts_ok((*ba)@, kv, hp, nt as int), nt == NSEG, segn@.len() == NSEG,
            forall|i: int| 0 <= i < s ==> (#[trigger] st@[i]).pre() && (*st@[i].keys)@ == kv && st@[i].hp == hp && st@[i].s == i
                && st@[i].base == bases@[i],
        decreases NSEG - s,
    {
        st.push(STask { keys: ka.clone(), bo: ba.clone(), nt, s, base, hp });
        bases.push(base);
        base = if base <= usize::MAX - segn[s] { base + segn[s] } else { base };
        s = s + 1;
    }
    let ghost stv = st@;
    let so = match fork_join(dispatch, st) { Ok(x) => x, Err(_) => { return None; } };
    // the pieces, appended in segment order
    let ng = (hp.gmask + 1) as usize;
    let mut perm: Vec<u32> = Vec::with_capacity(n);
    let mut start: Vec<u32> = Vec::with_capacity(ng + 1);
    let mut fill: Vec<u32> = Vec::with_capacity(ng);
    proof { assert(hp_ok(hp)); assert(hp.cmask as int + 1 == 4096 * hp.wpc); assert(hp.wpc * 4096 <= 0x1_0000_0000); }
    let mut coarse: Vec<u64> = Vec::with_capacity((hp.wpc as usize) * NSEG);
    let mut cbits: usize = 0;
    let mut long = false;
    let mut s: usize = 0;
    proof {
        assert(asm_ok(perm@, start@, fill@, coarse@, hg@, kv, hp, 0)) by {
            assert forall|i: int| 0 <= i < n && gsg(kv, hp, i) < 0 implies #[trigger] in_grp(perm@, start@, fill@, i, hg@[i] as int) by {
                lemma_key_segs(kv, hp, i);
            }
            assert forall|i: int| 0 <= i < n && csg(kv, hp, i) < 0 implies #[trigger] wbit(coarse@, hcv(kv, hp, i)) by {
                lemma_key_segs(kv, hp, i);
            }
        }
    }
    while s < NSEG
        invariant
            s <= NSEG, so@.len() == NSEG, stv.len() == NSEG, n == kv.len(), n < 0x0400_0000, hp_ok(hp),
            forall|i: int| 0 <= i < NSEG ==> (#[trigger] stv[i]).post(so@[i]) && (*stv[i].keys)@ == kv && stv[i].hp == hp && stv[i].s == i
                && stv[i].base == bases@[i],
            bases@.len() == NSEG, hg@.len() == n, forall|i: int| 0 <= i < n ==> #[trigger] hg@[i] as int == hgv(kv, hp, i),
            asm_ok(perm@, start@, fill@, coarse@, hg@, kv, hp, s as int),
            forall|g: int| 0 <= g < s * hp.gl ==> #[trigger] fill@[g] <= perm@.len(),
            perm@.len() < 0x8000_0000,
        decreases NSEG - s,
    {
        let o = &so[s];
        proof { assert(stv[s as int].post(so@[s as int])); }
        if !o.6 || perm.len() != bases[s] || o.0.len() >= 0x8000_0000 - perm.len() {
            return None;
        }
        proof { assert(sout_ok(*o, kv, hp, s as int, perm@.len() as int)); lemma_asm_step(perm@, start@, fill@, coarse@, hg@, kv, hp, s as int, *o); }
        append_u32(&mut perm, o.0.as_slice());
        append_u32(&mut start, o.1.as_slice());
        append_u32(&mut fill, o.2.as_slice());
        append_u64(&mut coarse, o.3.as_slice());
        cbits = if cbits <= usize::MAX - o.4 { cbits + o.4 } else { cbits };
        long = long || o.5;
        s = s + 1;
    }
    let ghost (p0, s0, f0, c0) = (perm@, start@, fill@, coarse@);
    proof {
        assert(asm_ok(p0, s0, f0, c0, hg@, kv, hp, NSEG as int));
        assert(s0.len() == ng);
    }
    start.push(perm.len() as u32);
    let ncw = coarse.len();
    let hx = Hidx { perm, start, fill, ng };
    let hkeys = keys.clone();
    proof {
        assert(hkeys@ == kv);
        assert forall|g: int| 0 <= g < ng implies #[trigger] grp_ok(hx.perm@, hx.start@, hx.fill@, hg@, n as int, g) by {
            assert(grp_ok(p0, s0, f0, hg@, n as int, g));
            assert(hx.start@[g] == s0[g]);
            assert forall|j: int, k: int| hx.start@[g] <= j < k < hx.fill@[g] implies #[trigger] hx.perm@[j] < #[trigger] hx.perm@[k] by {
                assert(p0[j] < p0[k]);
            }
        }
        assert forall|i: int| 0 <= i < n implies (#[trigger] hg@[i]) < hx.ng && in_grp(hx.perm@, hx.start@, hx.fill@, i, hg@[i] as int) by {
            lemma_key_segs(kv, hp, i);
            assert(in_grp(p0, s0, f0, i, hg@[i] as int));
            let g = hg@[i] as int;
            let j = choose|j: int| s0[g] <= j < f0[g] && #[trigger] p0[j] as int == i;
            assert(hx.start@[g] == s0[g]);
            assert(hx.perm@[j] as int == i);
        }
        assert(hidx_ok(hx, hg@, n as int));
    }
    let kb = KeyBits {
        dense: false, base: 0, span: 0, cs: 0, bits: Vec::new(), nw: 0, coarse, ncw, cmask: hp.cmask, hkeys, hg, hx,
        gmask: hp.gmask, sorted: false, ord: Vec::new(), cmul, gmul,
    };
    proof {
        assert forall|i: int| 0 <= i < kb.hkeys@.len() implies #[trigger] kb.hg@[i] as int == hmask(kb.hkeys@[i], kb.gmul, kb.gmask) as int by {}
        assert(kb_wf(kb));
        assert forall|v: int| #[trigger] ints(kv).contains(v) implies coarse_hit(kb, v) by {
            let i = choose|i: int| 0 <= i < ints(kv).len() && ints(kv)[i] == v;
            lemma_key_segs(kv, hp, i);
            assert(wbit(c0, hcv(kv, hp, i)));
            assert((v as i64) == kv[i]);
        }
    }
    let bad = long || cbits < n / 2;
    Some((kb, bad))
}

/// A hashed set of `keys` by parallel tasks: the first multiplier pair under which the keys do not collide (as
/// `build_hashed`); `None` when they collide under every pair or a size does not fit (the caller then builds it
/// serially).
pub fn build_hashed_par(keys: &Vec<i64>, dispatch: &mut Dispatch) -> (r: Option<KeyBits>)
    ensures r matches Some(kb) ==> kb_ok(kb, ints(keys@)),
{
    let mut a: usize = 0;
    loop
        invariant a <= 2,
        decreases 2 - a,
    {
        let (cm, gm) = mul_pair_exec(a);
        if a < 2 && sample_bad(keys, cm, gm) {
            a = a + 1;
            continue;
        }
        match try_par(keys, cm, gm, dispatch) {
            Some((kb, bad)) => {
                if !bad {
                    return Some(kb);
                }
            },
            None => { return None; },
        }
        if a == 2 {
            return None;
        }
        a = a + 1;
    }
}

} // verus!
