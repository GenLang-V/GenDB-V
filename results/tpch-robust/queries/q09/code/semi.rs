//! The lineitem scan as a semi-join, for orders whose keys do not increase in row order and lineitem rows of few
//! orders: it never indexes every order.
//!
//! 1. `HitTask` (per lineitem row range): the part filter and the record probe of `scan2` in blocks; the rows with
//!    a record are the range's hits, in row order (`hits_ok`: offset, record id and order key of each; every other
//!    row of the range has no record).
//! 2. A bit filter of the hits' order keys (`hit_filter`, `hindex::fpass`).
//! 3. The index of the orders whose key passes the filter (`olook::orders_sub`): it finds the order of every hit.
//! 4. `AccTask` (per range, over its hits only): blocks of hits as candidate lists of `scan2` (`lemma_sub_cands`),
//!    then the order lookup and the table stages of `scan2` (`gtab_ok` of the range); the tables merge as in `scan2`.
//! Each task allocates its block buffers and what it fills (the hit lists, the table) itself.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::ast::Literal;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::gendb_entry::work::put;
use crate::agent::tables::*;
use crate::agent::lines::*;
use crate::agent::columns::*;
use crate::agent::olook::*;
use crate::agent::psent::*;
use crate::agent::scan2::*;
use crate::agent::common::split::*;
use crate::agent::common::zeroed::*;
use crate::agent::common::hindex::*;

verus! {

// ------------------------------------------------------------------------------------------------ hits

/// Hit `i`: its record id has the part and supplier keys of its row, and `hk[i]` is the row's order key.
pub open spec fn hit_ok(hc: Seq<u32>, hr: Seq<u64>, hk: Seq<i64>, i: int, lo: int, ks: KeySrc, sv: StoresView) -> bool {
    &&& ks_valid(ks, hr[i] as int) && ks_k1(ks, hr[i] as int) == lpk(sv)[lo + hc[i]] && ks_k2(ks, hr[i] as int) == lsk(sv)[lo + hc[i]]
    &&& hk[i] == lok(sv)[lo + hc[i]]
}

/// The hits of rows `lo..hi`: the rows with a record, in order (`cands_ok`), with their record ids and order keys.
pub open spec fn hits_ok(hc: Seq<u32>, hr: Seq<u64>, hk: Seq<i64>, n: int, lo: int, hi: int, ks: KeySrc, sv: StoresView) -> bool {
    &&& cands_ok(hc, n, lo, hi, ks, sv) && n <= hr.len() && n <= hk.len()
    &&& forall|i: int| 0 <= i < n ==> #[trigger] hit_ok(hc, hr, hk, i, lo, ks, sv)
}

/// A candidate list stays complete when rows `p..q` have no record.
pub proof fn lemma_cands_ext(cand: Seq<u32>, n: int, lo: int, p: int, q: int, ks: KeySrc, sv: StoresView)
    requires cands_ok(cand, n, lo, p, ks, sv), p <= q, forall|l: int| p <= l < q ==> #[trigger] no_rec(ks, sv, l),
    ensures cands_ok(cand, n, lo, q, ks, sv),
{
    assert forall|i: int, l: int| #[trigger] in_gap(cand, n, lo, q, i, l) implies no_rec(ks, sv, l) by {
        if i < n {
            assert(in_gap(cand, n, lo, p, i, l));
        } else if l < p {
            assert(in_gap(cand, n, lo, p, i, l));
        }
    }
}

/// A complete list up to `p`, rows `p..l` without a record, and row `l` appended: complete up to `l + 1`.
pub proof fn lemma_cands_push(cand: Seq<u32>, cand2: Seq<u32>, n: int, lo: int, p: int, l: int, ks: KeySrc, sv: StoresView)
    requires
        cands_ok(cand, n, lo, p, ks, sv), p <= l, forall|x: int| p <= x < l ==> #[trigger] no_rec(ks, sv, x),
        n < cand2.len(), forall|j: int| 0 <= j < n ==> cand2[j] == cand[j], lo + cand2[n] == l,
    ensures cands_ok(cand2, n + 1, lo, l + 1, ks, sv),
{
    assert forall|i: int, j: int| 0 <= i < j < n + 1 implies cand2[i] < cand2[j] by {
        if j < n { assert(cand[i] < cand[j]); } else { assert(lo + cand[i] < p); }
    }
    assert forall|i: int| 0 <= i < n + 1 implies lo + #[trigger] cand2[i] < l + 1 by {
        if i < n { assert(lo + cand[i] < p); }
    }
    assert forall|i: int, x: int| #[trigger] in_gap(cand2, n + 1, lo, l + 1, i, x) implies no_rec(ks, sv, x) by {
        if i < n {
            assert(gap_lo(cand2, lo, i) == gap_lo(cand, lo, i));
            assert(in_gap(cand, n, lo, p, i, x));
        } else if i == n {
            assert(gap_lo(cand2, lo, i) == gap_lo(cand, lo, i));
            if x < p { assert(in_gap(cand, n, lo, p, i, x)); }
        }
    }
}

/// A strictly increasing list grows by at least one per position.
pub proof fn lemma_incr_gap(s: Seq<u32>, n: int, a: int, j: int)
    requires forall|x: int, y: int| 0 <= x < y < n ==> s[x] < s[y], 0 <= a, 0 <= j, a + j < n,
    ensures s[a + j] >= s[a] + j,
    decreases j,
{
    if j > 0 {
        lemma_incr_gap(s, n, a, j - 1);
        assert(s[a + j - 1] < s[a + j]);
    }
}

/// Hits `i0..i1` of a complete list of `lo..hi`, as offsets from `b0` (the end of hit `i0 - 1`): a complete list of
/// `b0..b1` (`b1`: the end of hit `i1 - 1`, or `hi` after the last hit).
pub proof fn lemma_sub_cands(hc: Seq<u32>, n: int, lo: int, hi: int, i0: int, i1: int, b0: int, b1: int, cand: Seq<u32>,
    ks: KeySrc, sv: StoresView)
    requires
        cands_ok(hc, n, lo, hi, ks, sv), 0 <= i0 < i1 <= n, b0 == gap_lo(hc, lo, i0),
        b1 == (if i1 == n { hi } else { lo + hc[i1 - 1] + 1 }), i1 - i0 <= cand.len(),
        forall|j: int| 0 <= j < i1 - i0 ==> #[trigger] cand[j] as int == lo + hc[i0 + j] - b0,
    ensures cands_ok(cand, i1 - i0, b0, b1, ks, sv),
{
    let m = i1 - i0;
    if i0 > 0 { assert(hc[i0 - 1] < hc[i0]); }
    assert(b0 <= lo + hc[i0]);
    assert(lo + hc[i1 - 1] < hi);
    assert forall|i: int, j: int| 0 <= i < j < m implies cand[i] < cand[j] by {
        assert(hc[i0 + i] < hc[i0 + j]);
    }
    assert forall|i: int| 0 <= i < m implies b0 + #[trigger] cand[i] < b1 by {
        if i < m - 1 { assert(hc[i0 + i] < hc[i1 - 1]); }
    }
    lemma_incr_gap(hc, n, i0, m - 1);
    assert(m <= b1 - b0);
    assert forall|i: int, x: int| #[trigger] in_gap(cand, m, b0, b1, i, x) implies no_rec(ks, sv, x) by {
        if i < m {
            if i > 0 { assert(gap_lo(cand, b0, i) == gap_lo(hc, lo, i0 + i)); }
            assert(gap_hi(cand, m, b0, b1, i) == gap_hi(hc, n, lo, hi, i0 + i));
            assert(in_gap(hc, n, lo, hi, i0 + i, x));
        } else {
            assert(gap_lo(cand, b0, m) == lo + hc[i1 - 1] + 1);
            if i1 == n {
                assert(in_gap(hc, n, lo, hi, n, x));
            }
        }
    }
}

/// Every chunk record id is below `u64::MAX`.
proof fn lemma_rid_small(ks: KeySrc, id: int)
    requires ks_wf(ks), ks is Chunks, ks_valid(ks, id),
    ensures id < u64::MAX,
{
    let nch = ks->nch;
    assert(id / (HI as int) < 64);
    assert(id < u64::MAX) by (nonlinear_arith) requires id / (HI as int) < 64, id >= 0;
}

/// The hits of lineitem rows `lo..hi`; the task allocates its block buffers and its hit lists in `run`.
pub struct HitTask {
    pub c: Cols,
    pub bits: Arc<Vec<u64>>,
    pub ppos: bool,
    pub pbase: i64,
    pub kf: Arc<KFilter>,
    pub hps: Arc<HIndex>,
    pub recs: Arc<Vec<Vec<i64>>>,
    pub nch: usize,
    pub greps: Ghost<Seq<usize>>,
    pub lo: usize,
    pub hi: usize,
    pub sv: Ghost<StoresView>,
    pub ps: Ghost<Seq<Literal>>,
}

pub struct HitOut {
    pub hc: Vec<u32>,
    pub hr: Vec<u64>,
    pub hk: Vec<i64>,
    pub n: usize,
    pub touch: u64,
}

impl WorkerTask for HitTask {
    type Output = HitOut;

    open spec fn pre(&self) -> bool {
        &&& scan_ctx(self.c, self.bits@, self.ppos, self.pbase, *self.kf, *self.hps, rec_src(self.recs, self.nch), self.greps@, self.sv@, self.ps@)
        &&& self.lo <= self.hi <= self.c.nl && self.hi - self.lo < 0xFFFF_0000
    }

    open spec fn post(&self, out: HitOut) -> bool {
        &&& out.n <= self.hi - self.lo && out.hc@.len() == out.n
        &&& hits_ok(out.hc@, out.hr@, out.hk@, out.n as int, self.lo as int, self.hi as int, rec_src(self.recs, self.nch), self.sv@)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: HitOut) {
        let HitTask { c, bits, ppos, pbase, kf, hps, recs, nch, greps, lo, hi, sv, ps } = self;
        let ghost svv = sv@;
        let ghost psv = ps@;
        let ghost gr = greps@;
        let bits: &Vec<u64> = &*bits;
        let kf: &KFilter = &*kf;
        let hps: &HIndex = &*hps;
        let ks = KeySrc::Chunks { ch: recs.clone(), nch };
        let mut cand = zeros_u32(SBLK);
        let mut rid = zeros_u64(SBLK);
        let mut hc: Vec<u32> = Vec::with_capacity(hi - lo);
        let mut hr: Vec<u64> = Vec::with_capacity(hi - lo);
        let mut hk: Vec<i64> = Vec::with_capacity(hi - lo);
        let mut n: usize = 0;
        let mut tch: u64 = 0;
        let ghost len = hi - lo;
        proof {
            assert forall|i: int, l: int| #[trigger] in_gap(hc@, 0, lo as int, lo as int, i, l) implies no_rec(ks, svv, l) by {}
        }
        let mut b0 = lo;
        while b0 < hi
            invariant
                lo <= b0 <= hi <= c.nl, hi - lo < 0xFFFF_0000, scan_ctx(c, bits@, ppos, pbase, *kf, *hps, ks, gr, svv, psv),
                ks == rec_src(recs, nch), cand@.len() == SBLK, rid@.len() == SBLK,
                hc@.len() == n && hr@.len() == n && hk@.len() == n, len == hi - lo, n <= b0 - lo,
                hits_ok(hc@, hr@, hk@, n as int, lo as int, b0 as int, ks, svv),
            decreases hi - b0,
        {
            let step = if tch == ONE_ROW_TOUCH { 1 } else { SBLK };
            let b1 = if hi - b0 > step { b0 + step } else { hi };
            let nb = stage_filter2(&c, bits, ppos, pbase, kf, &ks, b0, b1, &mut cand, Ghost(*hps), Ghost(gr), Ghost(svv), Ghost(psv));
            tch = tch ^ stage_touch_ps(&c, hps, &ks, b0, &cand, nb, Ghost(svv));
            tch = tch ^ stage_touch_rec_keys(&c, hps, &ks, b0, &cand, nb, Ghost(svv));
            stage_find_ps(&c, hps, &ks, b0, b1, &cand, nb, &mut rid, Ghost(svv));
            let mut i: usize = 0;
            while i < nb
                invariant
                    i <= nb, nb <= SBLK, lo <= b0 < b1 <= hi <= c.nl, hi - lo < 0xFFFF_0000, cols_ok(c, svv), ks_wf(ks), ks is Chunks,
                    cand@.len() == SBLK, rid@.len() == SBLK,
                    cands_ok(cand@, nb as int, b0 as int, b1 as int, ks, svv), rids_ok(rid@, cand@, nb as int, b0 as int, ks, svv),
                    hc@.len() == n && hr@.len() == n && hk@.len() == n, len == hi - lo,
                    b0 <= gap_lo(cand@, b0 as int, i as int) <= b1, n <= gap_lo(cand@, b0 as int, i as int) - lo,
                    hits_ok(hc@, hr@, hk@, n as int, lo as int, gap_lo(cand@, b0 as int, i as int), ks, svv),
                decreases nb - i,
            {
                let l = b0 + cand[i] as usize;
                let ghost p = gap_lo(cand@, b0 as int, i as int);
                proof {
                    lemma_gap_order(cand@, nb as int, b0 as int, b1 as int, ks, svv, i as int);
                    assert forall|x: int| p <= x < l implies #[trigger] no_rec(ks, svv, x) by {
                        assert(in_gap(cand@, nb as int, b0 as int, b1 as int, i as int, x));
                    }
                }
                let r = rid[i];
                if r != u64::MAX {
                    let ghost hc0 = hc@;
                    let ghost hr0 = hr@;
                    let ghost hk0 = hk@;
                    hc.push((l - lo) as u32);
                    hr.push(r);
                    hk.push(c.lokey[l]);
                    proof {
                        lemma_cands_push(hc0, hc@, n as int, lo as int, p, l as int, ks, svv);
                        assert forall|j: int| 0 <= j < n + 1 implies #[trigger] hit_ok(hc@, hr@, hk@, j, lo as int, ks, svv) by {
                            if j < n {
                                assert(hit_ok(hc0, hr0, hk0, j, lo as int, ks, svv));
                                assert(hc@[j] == hc0[j] && hr@[j] == hr0[j] && hk@[j] == hk0[j]);
                            }
                        }
                    }
                    n = n + 1;
                } else {
                    proof {
                        assert(no_rec(ks, svv, l as int));
                        assert forall|x: int| p <= x < l + 1 implies #[trigger] no_rec(ks, svv, x) by {
                            if x < l { assert(in_gap(cand@, nb as int, b0 as int, b1 as int, i as int, x)); }
                        }
                        lemma_cands_ext(hc@, n as int, lo as int, p, l + 1, ks, svv);
                    }
                }
                proof { assert(gap_lo(cand@, b0 as int, i + 1) == l + 1); }
                i = i + 1;
            }
            proof {
                lemma_gap_order(cand@, nb as int, b0 as int, b1 as int, ks, svv, nb as int);
                let p = gap_lo(cand@, b0 as int, nb as int);
                assert forall|x: int| p <= x < b1 implies #[trigger] no_rec(ks, svv, x) by {
                    assert(in_gap(cand@, nb as int, b0 as int, b1 as int, nb as int, x));
                }
                lemma_cands_ext(hc@, n as int, lo as int, p, b1 as int, ks, svv);
            }
            b0 = b1;
        }
        HitOut { hc, hr, hk, n, touch: tch }
    }
}

// ------------------------------------------------------------------------------------------------ the filter

/// Setting bit `b` of a word keeps its other set bits.
proof fn lemma_set_bit(x: u64, b: u64, u: u64)
    requires b < 64, u < 64,
    ensures
        (x >> u) & 1u64 == 1u64 ==> ((x | (1u64 << b)) >> u) & 1u64 == 1u64,
        ((x | (1u64 << b)) >> b) & 1u64 == 1u64,
{
    assert((x >> u) & 1u64 == 1u64 ==> ((x | (1u64 << b)) >> u) & 1u64 == 1u64) by (bit_vector) requires b < 64, u < 64;
    assert(((x | (1u64 << b)) >> b) & 1u64 == 1u64) by (bit_vector) requires b < 64;
}

/// Bit `s` of the filter words `f` that start at word `base`.
pub open spec fn fbit(f: Seq<u64>, base: int, s: int) -> bool {
    (f[s / 64 - base] >> ((s % 64) as u64)) & 1u64 == 1u64
}

/// Bound `x` is at most the next one.
pub open spec fn le_next(b: Seq<usize>, x: int) -> bool { b[x] <= b[x + 1] }

/// Filter words from word `w0` on: the bit of every hit key whose filter word lies in `w0..w1` is set.
#[verifier::opaque]
pub open spec fn fpart(o: Seq<u64>, hks: Seq<Vec<i64>>, nw: int, w0: int, w1: int) -> bool {
    forall|t: int, i: int| 0 <= t < hks.len() && 0 <= i < hks[t]@.len() && w0 <= fslot(#[trigger] hks[t]@[i], nw) / 64 < w1
        ==> fbit(o, w0, fslot(hks[t]@[i], nw))
}

/// Words `w0..w1` of a filter of `nw` words: the bits of the hit keys `hks` whose filter word lies in the range.
pub struct FTask {
    pub hks: Arc<Vec<Vec<i64>>>,
    pub nw: usize,
    pub w0: usize,
    pub w1: usize,
}

impl WorkerTask for FTask {
    type Output = Vec<u64>;

    open spec fn pre(&self) -> bool {
        1 <= self.nw < 0x100_0000 && self.w0 <= self.w1 <= self.nw
    }

    open spec fn post(&self, out: Vec<u64>) -> bool {
        out@.len() == self.w1 - self.w0 && fpart(out@, self.hks@, self.nw as int, self.w0 as int, self.w1 as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.w0 as u64, self.w1 as u64)
    }

    fn run(self) -> (out: Vec<u64>) {
        let hks: &Vec<Vec<i64>> = &*self.hks;
        let (nw, w0, w1) = (self.nw, self.w0, self.w1);
        let ghost nwi = nw as int;
        let mut f = zeros_u64(w1 - w0);
        let k = hks.len();
        let mut t: usize = 0;
        while t < k
            invariant
                t <= k, k == hks@.len(), f@.len() == w1 - w0, 1 <= nw < 0x100_0000, w0 <= w1 <= nw, nwi == nw, *hks == *self.hks,
                forall|q: int, i: int| 0 <= q < t && 0 <= i < hks@[q]@.len() && w0 <= fslot(#[trigger] hks@[q]@[i], nwi) / 64 < w1
                    ==> fbit(f@, w0 as int, fslot(hks@[q]@[i], nwi)),
            decreases k - t,
        {
            let hk: &Vec<i64> = &hks[t];
            let n = hk.len();
            let mut i: usize = 0;
            while i < n
                invariant
                    i <= n, n == hk@.len(), hk@ == hks@[t as int]@, t < k, k == hks@.len(), f@.len() == w1 - w0, 1 <= nw < 0x100_0000,
                    w0 <= w1 <= nw, nwi == nw,
                    forall|q: int, j: int| (0 <= q < t && 0 <= j < hks@[q]@.len() || q == t && 0 <= j < i)
                        && w0 <= fslot(#[trigger] hks@[q]@[j], nwi) / 64 < w1 ==> fbit(f@, w0 as int, fslot(hks@[q]@[j], nwi)),
                decreases n - i,
            {
                let key = hk[i];
                let sl = fslot_exec(key, nw);
                let w = sl / 64;
                if w0 <= w && w < w1 {
                    let b = (sl % 64) as u64;
                    let ghost f0 = f@;
                    let old = f[w - w0];
                    f.set(w - w0, old | (1u64 << b));
                    proof {
                        assert forall|q: int, j: int| (0 <= q < t && 0 <= j < hks@[q]@.len() || q == t && 0 <= j < i + 1)
                            && w0 <= fslot(#[trigger] hks@[q]@[j], nwi) / 64 < w1 implies fbit(f@, w0 as int, fslot(hks@[q]@[j], nwi)) by {
                            let s2 = fslot(hks@[q]@[j], nwi);
                            lemma_fslot_bound(hks@[q]@[j], nwi);
                            if q == t && j == i {
                                assert(s2 == sl);
                                lemma_set_bit(old, b, b);
                            } else {
                                assert(fbit(f0, w0 as int, s2));
                                if s2 / 64 == w {
                                    lemma_set_bit(old, b, (s2 % 64) as u64);
                                } else {
                                    assert(f@[s2 / 64 - w0] == f0[s2 / 64 - w0]);
                                }
                            }
                        }
                    }
                }
                i = i + 1;
            }
            t = t + 1;
        }
        proof { reveal(fpart); }
        f
    }
}

/// The filter words before a range, and the range's words appended: the bits of both.
proof fn lemma_fcat(hks: Seq<Vec<i64>>, nw: int, f0: Seq<u64>, ow: Seq<u64>, f1: Seq<u64>, w0: int, w1: int)
    requires
        nw >= 1, f1 == f0 + ow, f0.len() == w0, ow.len() == w1 - w0, 0 <= w0 <= w1,
        fpart(f0, hks, nw, 0, w0), fpart(ow, hks, nw, w0, w1),
    ensures fpart(f1, hks, nw, 0, w1),
{
    reveal(fpart);
    assert forall|t: int, i: int| 0 <= t < hks.len() && 0 <= i < hks[t]@.len() && 0 <= fslot(#[trigger] hks[t]@[i], nw) / 64 < w1
        implies fbit(f1, 0, fslot(hks[t]@[i], nw)) by {
        let s2 = fslot(hks[t]@[i], nw);
        lemma_fslot_bound(hks[t]@[i], nw);
        if s2 / 64 < w0 {
            assert(fbit(f0, 0, s2));
            assert(f1[s2 / 64] == f0[s2 / 64]);
        } else {
            assert(fbit(ow, w0, s2));
            assert(f1[s2 / 64] == ow[s2 / 64 - w0]);
        }
    }
}

/// The words of a bit filter for `total` keys: about 8 bits per key.
fn filter_words(total: usize) -> (nw: usize)
    ensures 1 <= nw < 0x100_0000,
{
    let mut nw: usize = 1;
    while nw * 8 < total && nw <= 0x10_0000
        invariant 1 <= nw <= 0x20_0000,
        decreases 0x20_0000 - nw,
    {
        nw = nw * 2;
    }
    nw
}

/// The bit filter of the hit keys `hks` in parallel (one task per range of filter words): every key passes (`fpass`).
fn hit_filter_par(hks: Arc<Vec<Vec<i64>>>, total: usize, workers: usize, dispatch: &mut Dispatch) -> (r: Result<Vec<u64>, WorkerFailure>)
    requires 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(fb) ==> fb@.len() < 0x100_0000
        && forall|t: int, i: int| 0 <= t < hks@.len() && 0 <= i < hks@[t]@.len() ==> fpass(fb@, #[trigger] hks@[t]@[i]),
{
    let nw = filter_words(total);
    let nt = workers;
    // word bounds: bnd[0] = 0 <= .. <= bnd[nt] = nw
    let mut bnd: Vec<usize> = Vec::new();
    bnd.push(0);
    let mut q: usize = 1;
    while q < nt
        invariant
            1 <= q <= nt, nt <= MAX_WORKERS, 1 <= nw < 0x100_0000, bnd@.len() == q, bnd@[0] == 0,
            forall|x: int| 0 <= x < q ==> #[trigger] bnd@[x] <= nw,
            forall|x: int| 0 <= x < q - 1 ==> #[trigger] le_next(bnd@, x),
        decreases nt - q,
    {
        proof { assert((nw as u64) * (q as u64) <= 0x100_0000 * 64) by (nonlinear_arith) requires (nw as u64) < 0x100_0000, q <= 64; }
        let c = ((nw as u64) * (q as u64) / (nt as u64)) as usize;
        let prev = bnd[q - 1];
        let v = if c < prev { prev } else if c > nw { nw } else { c };
        let ghost b0 = bnd@;
        bnd.push(v);
        proof {
            assert forall|x: int| 0 <= x < q implies #[trigger] le_next(bnd@, x) by {
                if x < q - 1 { assert(le_next(b0, x)); assert(bnd@[x] == b0[x] && bnd@[x + 1] == b0[x + 1]); }
            }
            assert forall|x: int| 0 <= x < q + 1 implies #[trigger] bnd@[x] <= nw by { if x < q { assert(bnd@[x] == b0[x]); } }
        }
        q = q + 1;
    }
    let ghost b1 = bnd@;
    bnd.push(nw);
    let ghost bv = bnd@;
    proof {
        assert forall|x: int| 0 <= x < nt implies #[trigger] le_next(bv, x) by {
            if x < nt - 1 { assert(le_next(b1, x)); assert(bv[x] == b1[x] && bv[x + 1] == b1[x + 1]); }
            else { assert(bv[x] == b1[x] && b1[x] <= nw); }
        }
        assert forall|x: int| 0 <= x <= nt implies #[trigger] bv[x] <= nw by { if x < nt { assert(bv[x] == b1[x]); } }
    }
    let mut tasks: Vec<FTask> = Vec::new();
    let mut q: usize = 0;
    while q < nt
        invariant
            q <= nt, bnd@ == bv, bv.len() == nt + 1, bv[0] == 0, bv[nt as int] == nw, 1 <= nw < 0x100_0000,
            forall|x: int| 0 <= x < nt ==> #[trigger] le_next(bv, x),
            forall|x: int| 0 <= x <= nt ==> #[trigger] bv[x] <= nw,
            tasks@.len() == q,
            forall|x: int| 0 <= x < q ==> (#[trigger] tasks@[x]).pre() && tasks@[x].hks@ == hks@ && tasks@[x].nw == nw
                && tasks@[x].w0 == bv[x] && tasks@[x].w1 == bv[x + 1],
        decreases nt - q,
    {
        proof { assert(le_next(bv, q as int)); }
        tasks.push(FTask { hks: hks.clone(), nw, w0: bnd[q], w1: bnd[q + 1] });
        q = q + 1;
    }
    let ghost tv = tasks@;
    let outs = match run_tasks(tasks, workers, dispatch) { Ok(o) => o, Err(e) => { return Err(e); } };
    let ghost ov = outs@;
    let mut outs = outs;
    let mut fb: Vec<u64> = Vec::with_capacity(nw);
    let ghost nwi = nw as int;
    let mut q: usize = 0;
    proof {
        assert(outs@ =~= ov.subrange(0, nt as int));
        reveal(fpart);
    }
    while q < nt
        invariant
            q <= nt, outs@ == ov.subrange(q as int, nt as int), ov.len() == nt, tv.len() == nt, nwi == nw,
            bv.len() == nt + 1, bv[0] == 0, bv[nt as int] == nw, 1 <= nw < 0x100_0000,
            forall|x: int| 0 <= x < nt ==> #[trigger] le_next(bv, x),
            forall|x: int| 0 <= x < nt ==> #[trigger] tv[x].post(ov[x]) && tv[x].hks@ == hks@ && tv[x].nw == nw
                && tv[x].w0 == bv[x] && tv[x].w1 == bv[x + 1],
            fb@.len() == bv[q as int], fpart(fb@, hks@, nwi, 0, bv[q as int] as int),
        decreases nt - q,
    {
        let ghost o2 = outs@;
        let mut o = outs.remove(0);
        proof {
            assert(o2[0] == ov[q as int]);
            assert(outs@ =~= ov.subrange(q + 1, nt as int));
            assert(tv[q as int].post(o));
        }
        let ghost f0 = fb@;
        let ghost ow = o@;
        fb.append(&mut o);
        proof {
            assert(le_next(bv, q as int));
            lemma_fcat(hks@, nwi, f0, ow, fb@, bv[q as int] as int, bv[q + 1] as int);
        }
        q = q + 1;
    }
    proof {
        reveal(fpart);
        assert forall|t: int, i: int| 0 <= t < hks@.len() && 0 <= i < hks@[t]@.len() implies fpass(fb@, #[trigger] hks@[t]@[i]) by {
            lemma_fslot_bound(hks@[t]@[i], nwi);
            assert(fbit(fb@, 0, fslot(hks@[t]@[i], nwi)));
        }
    }
    Ok(fb)
}

// ------------------------------------------------------------------------------------------------ the table

/// The table of lineitem rows `lo..hi` over their hits; the task allocates its block buffers and its table in `run`.
pub struct AccTask {
    pub c: Cols,
    pub recs: Arc<Vec<Vec<i64>>>,
    pub nch: usize,
    pub ol: Arc<OLook>,
    pub yt: Arc<YTab>,
    pub ng: usize,
    pub greps: Ghost<Seq<usize>>,
    pub lo: usize,
    pub hi: usize,
    pub hc: Vec<u32>,
    pub hr: Vec<u64>,
    pub hk: Ghost<Seq<i64>>,
    pub n: usize,
    pub sv: Ghost<StoresView>,
    pub ps: Ghost<Seq<Literal>>,
}

impl WorkerTask for AccTask {
    type Output = LineOut2;

    open spec fn pre(&self) -> bool {
        &&& cols_ok(self.c, self.sv@) && recs_ok(rec_src(self.recs, self.nch), self.greps@, self.sv@, self.ps@)
        &&& self.lo <= self.hi <= self.c.nl && self.hi - self.lo < 0xFFFF_0000
        &&& olook_ok(*self.ol, self.c) && ytab2_ok(*self.yt) && greps_distinct(self.greps@)
        &&& self.ng == self.greps@.len() && self.ng * self.yt.w <= MAX_SLOTS
        &&& hits_ok(self.hc@, self.hr@, self.hk@, self.n as int, self.lo as int, self.hi as int, rec_src(self.recs, self.nch), self.sv@)
        &&& forall|i: int| 0 <= i < self.n ==> #[trigger] ol_covers(*self.ol, self.hk@[i])
    }

    open spec fn post(&self, out: LineOut2) -> bool {
        out.ok ==> gtab_ok(out.acc@, out.cnt@, out.mass, self.greps@, self.yt.ylo as int, self.yt.w as int,
            self.sv@, self.ps@, self.lo as int, self.hi as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: LineOut2) {
        let AccTask { c, recs, nch, ol, yt, ng, greps, lo, hi, hc, hr, hk, n, sv, ps } = self;
        let ghost svv = sv@;
        let ghost psv = ps@;
        let ghost gr = greps@;
        let ghost hkv = hk@;
        let ol: &OLook = &*ol;
        let yt: &YTab = &*yt;
        let ghost ks = KeySrc::Chunks { ch: recs, nch };
        let recs: &Vec<Vec<i64>> = &*recs;
        let SBufs { mut cand, mut rid, mut orow } = new_sbufs();
        let mut acc = zeros_i128(ng * yt.w);
        let mut cnt = zeros_u64(ng * yt.w);
        let mut mass: u128 = 0;
        let mut tch: u64 = 0;
        proof { lemma_gtab_empty(acc@, cnt@, gr, yt.ylo as int, yt.w as int, svv, psv, lo as int); }
        if n == 0 {
            proof {
                assert forall|i: int, l: int| #[trigger] in_gap(cand@, 0, lo as int, hi as int, i, l) implies no_rec(ks, svv, l) by {
                    assert(in_gap(hc@, 0, lo as int, hi as int, i, l));
                }
            }
            proof { lemma_irids(rid@, cand@, 0, lo as int, ks, gr, svv, psv); }
            let ok = stage_acc2(&c, recs, yt, lo, hi, &cand, &rid, &orow, 0, &mut acc, &mut cnt, &mut mass,
                Ghost(ks), Ghost(gr), Ghost(svv), Ghost(psv), Ghost(lo as int));
            return LineOut2 { acc, cnt, mass, ok, touch: tch };
        }
        let mut i0: usize = 0;
        let mut b0: usize = lo;
        while i0 < n
            invariant
                i0 <= n, n >= 1, lo <= b0 <= hi <= c.nl, hi - lo < 0xFFFF_0000, cols_ok(c, svv), recs_ok(ks, gr, svv, psv),
                ks->ch@ == recs@,
                olook_ok(*ol, c), ytab2_ok(*yt), greps_distinct(gr), gr.len() * yt.w <= MAX_SLOTS,
                cand@.len() == SBLK, rid@.len() == SBLK, orow@.len() == SBLK,
                hits_ok(hc@, hr@, hkv, n as int, lo as int, hi as int, ks, svv),
                forall|i: int| 0 <= i < n ==> #[trigger] ol_covers(*ol, hkv[i]),
                i0 < n ==> b0 as int == gap_lo(hc@, lo as int, i0 as int),
                i0 == n ==> b0 == hi,
                gtab_ok(acc@, cnt@, mass, gr, yt.ylo as int, yt.w as int, svv, psv, lo as int, b0 as int),
            decreases n - i0,
        {
            let i1 = if n - i0 > SBLK { i0 + SBLK } else { n };
            let m = i1 - i0;
            proof {
                assert(cands_ok(hc@, n as int, lo as int, hi as int, ks, svv));
                assert(lo + hc@[i1 - 1] < hi);
                if i0 > 0 { assert(hc@[i0 - 1] < hc@[i1 - 1]); }
            }
            let b1 = if i1 == n { hi } else { lo + hc[i1 - 1] as usize + 1 };
            let mut j: usize = 0;
            while j < m
                invariant
                    j <= m, m == i1 - i0, i0 < i1 <= n, m <= SBLK, cand@.len() == SBLK, rid@.len() == SBLK,
                    hits_ok(hc@, hr@, hkv, n as int, lo as int, hi as int, ks, svv), hi - lo < 0xFFFF_0000,
                    b0 as int == gap_lo(hc@, lo as int, i0 as int), b0 <= lo + hc@[i0 as int],
                    forall|x: int| 0 <= x < j ==> #[trigger] cand@[x] as int == lo + hc@[i0 + x] - b0,
                    forall|x: int| 0 <= x < j ==> #[trigger] rid@[x] == hr@[i0 + x],
                decreases m - j,
            {
                proof {
                    lemma_incr_gap(hc@, n as int, i0 as int, j as int);
                    assert(lo + hc@[i0 + j] < hi);
                }
                let ghost c0 = cand@;
                let ghost r0 = rid@;
                put(&mut cand, j, (lo + hc[i0 + j] as usize - b0) as u32);
                put(&mut rid, j, hr[i0 + j]);
                proof {
                    assert forall|x: int| 0 <= x < j + 1 implies #[trigger] cand@[x] as int == lo + hc@[i0 + x] - b0 by {
                        if x < j { assert(cand@[x] == c0[x]); }
                    }
                    assert forall|x: int| 0 <= x < j + 1 implies #[trigger] rid@[x] == hr@[i0 + x] by {
                        if x < j { assert(rid@[x] == r0[x]); }
                    }
                }
                j = j + 1;
            }
            proof {
                lemma_sub_cands(hc@, n as int, lo as int, hi as int, i0 as int, i1 as int, b0 as int, b1 as int, cand@, ks, svv);
                assert forall|x: int| 0 <= x < m && (#[trigger] rid@[x]) != u64::MAX implies ks_valid(ks, rid@[x] as int)
                    && ks_k1(ks, rid@[x] as int) == lpk(svv)[b0 + cand@[x]] && ks_k2(ks, rid@[x] as int) == lsk(svv)[b0 + cand@[x]] by {
                    assert(hit_ok(hc@, hr@, hkv, i0 + x, lo as int, ks, svv));
                }
                assert forall|x: int| 0 <= x < m && (#[trigger] rid@[x]) == u64::MAX implies no_rec(ks, svv, b0 + cand@[x]) by {
                    assert(hit_ok(hc@, hr@, hkv, i0 + x, lo as int, ks, svv));
                    lemma_rid_small(ks, hr@[i0 + x] as int);
                }
                assert(rids_ok(rid@, cand@, m as int, b0 as int, ks, svv));
                assert forall|x: int| 0 <= x < m && rid@[x] != u64::MAX implies #[trigger] ol_covers(*ol, lok(svv)[b0 + cand@[x]]) by {
                    assert(hit_ok(hc@, hr@, hkv, i0 + x, lo as int, ks, svv));
                    assert(ol_covers(*ol, hkv[i0 + x]));
                }
            }
            tch = tch ^ stage_touch_o(&c, ol, b0, &cand, &rid, m, Ghost(svv));
            stage_find_o(&c, ol, b0, b1, &cand, &rid, m, &mut orow, Ghost(ks), Ghost(svv));
            tch = tch ^ stage_touch_od(&c, &orow, m, Ghost(svv));
            proof { lemma_irids(rid@, cand@, m as int, b0 as int, ks, gr, svv, psv); }
            if !stage_acc2(&c, recs, yt, b0, b1, &cand, &rid, &orow, m, &mut acc, &mut cnt, &mut mass,
                Ghost(ks), Ghost(gr), Ghost(svv), Ghost(psv), Ghost(lo as int)) {
                return LineOut2 { acc, cnt, mass, ok: false, touch: tch };
            }
            proof {
                if i1 < n { assert(gap_lo(hc@, lo as int, i1 as int) == b1); }
            }
            i0 = i1;
            b0 = b1;
        }
        LineOut2 { acc, cnt, mass, ok: true, touch: tch }
    }
}

// ------------------------------------------------------------------------------------------------ the scan

/// The semi-join scan of all lineitem rows: the merged table (`None` when a step could not be completed).
pub fn semi_scan(c: &Cols, bits: Arc<Vec<u64>>, ppos: bool, pbase: i64, kf: Arc<KFilter>, hps: Arc<HIndex>, recs: Arc<Vec<Vec<i64>>>,
    nch: usize, yt: Arc<YTab>, ng: usize, greps: &Vec<usize>, workers: usize, dispatch: &mut Dispatch,
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (r: Result<Option<(Vec<i128>, Vec<u64>, u128)>, WorkerFailure>)
    requires
        scan_ctx(*c, bits@, ppos, pbase, *kf, *hps, rec_src(recs, nch), greps@, sv, ps), ytab2_ok(*yt),
        greps_distinct(greps@), ng == greps@.len(), ng * yt.w <= MAX_SLOTS, 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(Some((acc, cnt, mass))) ==> gtab_ok(acc@, cnt@, mass, greps@, yt.ylo as int, yt.w as int, sv, ps, 0, n_l(sv)),
{
    let nl = c.nl;
    let nt = ng * yt.w;
    let k = task_count(nl, nt, workers);
    if nl / k >= 0xFFFE_0000 {
        return Ok(None);
    }
    let ghost ks = rec_src(recs, nch);
    // 1. the hits of each range
    let mut htasks: Vec<HitTask> = Vec::new();
    let mut t: usize = 0;
    while t < k
        invariant
            t <= k, 1 <= k <= workers, workers <= MAX_WORKERS, htasks@.len() == t, nl == c.nl, nl / k < 0xFFFE_0000,
            scan_ctx(*c, bits@, ppos, pbase, *kf, *hps, rec_src(recs, nch), greps@, sv, ps),
            forall|j: int| 0 <= j < t ==> (#[trigger] htasks@[j]).pre() && htasks@[j].sv@ == sv && htasks@[j].ps@ == ps
                && htasks@[j].recs == recs && htasks@[j].nch == nch
                && htasks@[j].lo == split(nl as int, k as int, j) && htasks@[j].hi == split(nl as int, k as int, j + 1),
        decreases k - t,
    {
        proof {
            lemma_split(nl as int, k as int, t as int, t + 1); lemma_split(nl as int, k as int, t + 1, k as int);
            lemma_split_width(nl as int, k as int, t as int);
        }
        let lo = split_exec(nl, k, t);
        let hi = split_exec(nl, k, t + 1);
        htasks.push(HitTask { c: *c, bits: bits.clone(), ppos, pbase, kf: kf.clone(), hps: hps.clone(), recs: recs.clone(), nch,
            greps: Ghost(greps@), lo, hi, sv: Ghost(sv), ps: Ghost(ps) });
        t = t + 1;
    }
    let ghost htv = htasks@;
    let houts = match run_tasks(htasks, workers, dispatch) { Ok(o) => o, Err(e) => { return Err(e); } };
    let ghost hov = houts@;
    proof {
        assert forall|j: int| 0 <= j < k implies #[trigger] htv[j].post(hov[j]) by {}
    }
    // 2. the filter of the hits' order keys
    let mut total: usize = 0;
    let mut tch: u64 = 0;
    let mut j: usize = 0;
    while j < k
        invariant j <= k, k == houts@.len(), total <= nl,
        decreases k - j,
    {
        tch = tch ^ houts[j].touch;
        let nj = houts[j].n;
        if nj > nl - total { return Ok(None); }
        total = total + nj;
        j = j + 1;
    }
    proof {
        assert forall|q: int| 0 <= q < houts@.len() implies (#[trigger] houts@[q]).n <= houts@[q].hk@.len() by {
            assert(htv[q].post(hov[q]));
        }
    }
    // the hits' order keys apart (the tables need only their positions and record ids)
    let mut houts = houts;
    let mut hcs: Vec<Vec<u32>> = Vec::new();
    let mut hrs: Vec<Vec<u64>> = Vec::new();
    let mut hks: Vec<Vec<i64>> = Vec::new();
    let mut hns: Vec<usize> = Vec::new();
    let mut j: usize = 0;
    proof { assert(houts@ =~= hov.subrange(0, k as int)); }
    while j < k
        invariant
            j <= k, k == hov.len(), houts@ == hov.subrange(j as int, k as int),
            hcs@.len() == j, hrs@.len() == j, hks@.len() == j, hns@.len() == j,
            forall|q: int| 0 <= q < j ==> (#[trigger] hcs@[q])@ == hov[q].hc@,
            forall|q: int| 0 <= q < j ==> (#[trigger] hrs@[q])@ == hov[q].hr@,
            forall|q: int| 0 <= q < j ==> (#[trigger] hks@[q])@ == hov[q].hk@,
            forall|q: int| 0 <= q < j ==> (#[trigger] hns@[q]) == hov[q].n,
        decreases k - j,
    {
        let ghost h0 = houts@;
        let o = houts.remove(0);
        proof {
            assert(o == hov[j as int]);
            assert(houts@ =~= hov.subrange(j + 1, k as int));
        }
        let HitOut { hc, hr, hk, n, touch } = o;
        let ghost (c0, r0, k0, n0) = (hcs@, hrs@, hks@, hns@);
        hcs.push(hc);
        hrs.push(hr);
        hks.push(hk);
        hns.push(n);
        proof {
            assert forall|q: int| 0 <= q < j + 1 implies (#[trigger] hcs@[q])@ == hov[q].hc@ by { if q < j { assert(hcs@[q] == c0[q]); } }
            assert forall|q: int| 0 <= q < j + 1 implies (#[trigger] hrs@[q])@ == hov[q].hr@ by { if q < j { assert(hrs@[q] == r0[q]); } }
            assert forall|q: int| 0 <= q < j + 1 implies (#[trigger] hks@[q])@ == hov[q].hk@ by { if q < j { assert(hks@[q] == k0[q]); } }
            assert forall|q: int| 0 <= q < j + 1 implies (#[trigger] hns@[q]) == hov[q].n by { if q < j { assert(hns@[q] == n0[q]); } }
        }
        j = j + 1;
    }
    let hksa = Arc::new(hks);
    let fb = match hit_filter_par(hksa.clone(), total, workers, dispatch) { Ok(x) => x, Err(e) => { return Err(e); } };
    proof {
        assert forall|q: int, i: int| 0 <= q < k && 0 <= i < hov[q].n implies fpass(fb@, #[trigger] hov[q].hk@[i]) by {
            assert(htv[q].post(hov[q]));
            assert(hksa@[q]@ == hov[q].hk@);
            assert(fpass(fb@, hksa@[q]@[i]));
        }
    }
    let fba = Arc::new(fb);
    // 3. the orders whose key passes
    let ol = match orders_sub(c, fba.clone(), workers, dispatch, Ghost(sv)) {
        Ok(Some(x)) => x, Ok(None) => { return Ok(None); }, Err(e) => { return Err(e); } };
    let ola = Arc::new(ol);
    // 4. the tables of the ranges, over their hits
    let mut atasks: Vec<AccTask> = Vec::new();
    let mut t: usize = 0;
    while t < k
        invariant
            t <= k, 1 <= k <= workers, workers <= MAX_WORKERS, atasks@.len() == t, nl == c.nl, nt == ng * yt.w, nl / k < 0xFFFE_0000,
            hcs@.len() == k - t, hrs@.len() == k - t, hns@.len() == k - t,
            forall|q: int| 0 <= q < k - t ==> (#[trigger] hcs@[q])@ == hov[t + q].hc@,
            forall|q: int| 0 <= q < k - t ==> (#[trigger] hrs@[q])@ == hov[t + q].hr@,
            forall|q: int| 0 <= q < k - t ==> (#[trigger] hns@[q]) == hov[t + q].n,
            forall|q: int| 0 <= q < k ==> #[trigger] htv[q].post(hov[q]) && htv[q].sv@ == sv && htv[q].recs == recs && htv[q].nch == nch
                && htv[q].lo == split(nl as int, k as int, q) && htv[q].hi == split(nl as int, k as int, q + 1),
            forall|q: int, i: int| 0 <= q < k && 0 <= i < hov[q].n ==> fpass(fba@, #[trigger] hov[q].hk@[i]),
            olook_ok(*ola, *c), ol_sub_of(*ola, fba@),
            cols_ok(*c, sv), recs_ok(rec_src(recs, nch), greps@, sv, ps), ytab2_ok(*yt),
            greps_distinct(greps@), ng == greps@.len(), ng * yt.w <= MAX_SLOTS,
            forall|q: int| 0 <= q < t ==> (#[trigger] atasks@[q]).pre() && atasks@[q].sv@ == sv && atasks@[q].ps@ == ps
                && atasks@[q].greps@ == greps@ && atasks@[q].yt == yt
                && atasks@[q].lo == split(nl as int, k as int, q) && atasks@[q].hi == split(nl as int, k as int, q + 1),
        decreases k - t,
    {
        proof {
            lemma_split(nl as int, k as int, t as int, t + 1); lemma_split(nl as int, k as int, t + 1, k as int);
            lemma_split_width(nl as int, k as int, t as int);
        }
        let ghost c0 = hcs@;
        let ghost r0 = hrs@;
        let ghost n0 = hns@;
        let hc = hcs.remove(0);
        let hr = hrs.remove(0);
        let n = hns.remove(0);
        proof {
            assert(c0[0]@ == hov[t + 0].hc@ && r0[0]@ == hov[t + 0].hr@ && n0[0] == hov[t + 0].n);
            assert(hc@ == hov[t as int].hc@ && hr@ == hov[t as int].hr@ && n == hov[t as int].n);
            assert forall|q: int| 0 <= q < k - (t + 1) implies (#[trigger] hcs@[q])@ == hov[(t + 1) + q].hc@ by {
                assert(hcs@[q] == c0[q + 1]); assert(c0[q + 1]@ == hov[t + (q + 1)].hc@);
            }
            assert forall|q: int| 0 <= q < k - (t + 1) implies (#[trigger] hrs@[q])@ == hov[(t + 1) + q].hr@ by {
                assert(hrs@[q] == r0[q + 1]); assert(r0[q + 1]@ == hov[t + (q + 1)].hr@);
            }
            assert forall|q: int| 0 <= q < k - (t + 1) implies (#[trigger] hns@[q]) == hov[(t + 1) + q].n by {
                assert(hns@[q] == n0[q + 1]); assert(n0[q + 1] == hov[t + (q + 1)].n);
            }
            assert(htv[t as int].post(hov[t as int]));
        }
        let lo = split_exec(nl, k, t);
        let hi = split_exec(nl, k, t + 1);
        let ghost hkv = hov[t as int].hk@;
        proof {
            assert forall|i: int| 0 <= i < n implies #[trigger] ol_covers(*ola, hkv[i]) by {
                assert(fpass(fba@, hov[t as int].hk@[i]));
            }
        }
        atasks.push(AccTask { c: *c, recs: recs.clone(), nch, ol: ola.clone(), yt: yt.clone(), ng, greps: Ghost(greps@), lo, hi,
            hc, hr, hk: Ghost(hkv), n, sv: Ghost(sv), ps: Ghost(ps) });
        t = t + 1;
    }
    let ghost atv = atasks@;
    let aouts = match run_tasks(atasks, workers, dispatch) { Ok(o) => o, Err(e) => { return Err(e); } };
    proof {
        assert forall|q: int| 0 <= q < k && (#[trigger] aouts@[q]).ok implies gtab_ok(aouts@[q].acc@, aouts@[q].cnt@, aouts@[q].mass, greps@,
            yt.ylo as int, yt.w as int, sv, ps, split(nl as int, k as int, q), split(nl as int, k as int, q + 1)) by {
            assert(atv[q].post(aouts@[q]));
        }
    }
    if tch == ONE_ROW_TOUCH { return Ok(None); }
    merge_tables(aouts, nt, Ghost(greps@), Ghost(yt.ylo as int), Ghost(yt.w as int), Ghost(sv), Ghost(ps), Ghost(nl as int), Ghost(k as int))
}

} // verus!
