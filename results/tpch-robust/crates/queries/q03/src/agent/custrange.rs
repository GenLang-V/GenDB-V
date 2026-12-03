//! Customers by key range: when the keys of `c_custkey` span at most `RANGE_FACTOR` times the customer count, one bit
//! per key of the range `kmin .. kmin + nr` says whether a customer of segment `$1` has that key (`CustSet::Range`), so
//! an order finds its customer's segment test with one bit read and no hashing, in any row order and with any gaps.
//!
//! 1. `KeyRangeTask` (one task per range of customer rows): the minimum and maximum key.
//! 2. `RangeBitsTask` (at most `RANGE_BUDGET_WORDS / words` tasks, so their bitmaps stay bounded): each sets the bits
//!    of the segment customers of its rows in a bitmap of its own.
//! 3. `RangeMergeTask` (one task per range of words): the OR of the tasks' bitmaps.
//! A wider key range answers `None`; the caller then builds the hashed set. Each task allocates the bitmap it fills.
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::agent::tables::*;
use crate::agent::normal_form::*;
use crate::agent::customers::*;
use crate::agent::plan::{split_at, lemma_split};
use crate::agent::common::bits::*;
use crate::agent::common::fresh::*;

verus! {

/// The key range may be at most this many times the customer count (a bitmap of at most 4 bytes per customer).
pub const RANGE_FACTOR: i128 = 32;

/// The build tasks' bitmaps together hold at most this many words (64 MB).
pub const RANGE_BUDGET_WORDS: usize = 0x80_0000;

/// Some customer row of `lo..hi` has key `key` and segment `seg`.
pub open spec fn seg_key_in(sv: StoresView, seg: Seq<u8>, lo: int, hi: int, key: int) -> bool {
    exists|r: int| lo <= r < hi && 0 <= r < n_c(sv) && ck(sv)[r] as int == key && #[trigger] cseg(sv, r) == seg
}

/// Every customer key lies in `kmin .. kmin + nr`.
pub open spec fn keys_within(sv: StoresView, kmin: int, nr: int) -> bool {
    forall|r: int| 0 <= r < n_c(sv) ==> kmin <= #[trigger] ck(sv)[r] as int && (ck(sv)[r] as int) < kmin + nr
}

/// Bit `x` of `bits` is `seg_key_in(lo, hi, kmin + x)` for every `x < nr`.
pub open spec fn range_bits_ok(bits: Seq<u64>, sv: StoresView, seg: Seq<u8>, kmin: int, nr: int, lo: int, hi: int) -> bool {
    &&& nr <= 64 * bits.len()
    &&& forall|x: int| 0 <= x < nr ==> #[trigger] word_bit(bits, x) == seg_key_in(sv, seg, lo, hi, kmin + x)
}

/// The range set over all customers.
pub open spec fn range_ok(bits: Seq<u64>, sv: StoresView, seg: Seq<u8>, kmin: int, nr: int) -> bool {
    &&& range_bits_ok(bits, sv, seg, kmin, nr, 0, n_c(sv))
    &&& keys_within(sv, kmin, nr)
}

/// Over all rows, `seg_key_in` is `cust_ok`.
pub proof fn lemma_ski_all(sv: StoresView, seg: Seq<u8>, key: int)
    ensures seg_key_in(sv, seg, 0, n_c(sv), key) == cust_ok(sv, seg, key),
{
    if cust_ok(sv, seg, key) {
        let r = choose|r: int| 0 <= r < n_c(sv) && ck(sv)[r] as int == key && #[trigger] cseg(sv, r) == seg;
        assert(0 <= r < n_c(sv) && cseg(sv, r) == seg);
    }
    if seg_key_in(sv, seg, 0, n_c(sv), key) {
        let r = choose|r: int| 0 <= r < n_c(sv) && 0 <= r < n_c(sv) && ck(sv)[r] as int == key && #[trigger] cseg(sv, r) == seg;
        assert(cseg(sv, r) == seg);
    }
}

/// `lo..hi` splits at `mid`.
proof fn lemma_ski_split(sv: StoresView, seg: Seq<u8>, lo: int, mid: int, hi: int, key: int)
    requires lo <= mid <= hi,
    ensures seg_key_in(sv, seg, lo, hi, key) == (seg_key_in(sv, seg, lo, mid, key) || seg_key_in(sv, seg, mid, hi, key)),
{
    if seg_key_in(sv, seg, lo, hi, key) {
        let r = choose|r: int| lo <= r < hi && 0 <= r < n_c(sv) && ck(sv)[r] as int == key && #[trigger] cseg(sv, r) == seg;
        if r < mid {
            assert(lo <= r < mid && cseg(sv, r) == seg);
        } else {
            assert(mid <= r < hi && cseg(sv, r) == seg);
        }
    }
    if seg_key_in(sv, seg, lo, mid, key) {
        let r = choose|r: int| lo <= r < mid && 0 <= r < n_c(sv) && ck(sv)[r] as int == key && #[trigger] cseg(sv, r) == seg;
        assert(lo <= r < hi && cseg(sv, r) == seg);
    }
    if seg_key_in(sv, seg, mid, hi, key) {
        let r = choose|r: int| mid <= r < hi && 0 <= r < n_c(sv) && ck(sv)[r] as int == key && #[trigger] cseg(sv, r) == seg;
        assert(lo <= r < hi && cseg(sv, r) == seg);
    }
}

/// One more row.
proof fn lemma_ski_step(sv: StoresView, seg: Seq<u8>, lo: int, r: int, key: int)
    requires 0 <= lo <= r < n_c(sv),
    ensures seg_key_in(sv, seg, lo, r + 1, key) == (seg_key_in(sv, seg, lo, r, key) || (ck(sv)[r] as int == key && cseg(sv, r) == seg)),
{
    lemma_ski_split(sv, seg, lo, r, r + 1, key);
    if seg_key_in(sv, seg, r, r + 1, key) {
        let r2 = choose|r2: int| r <= r2 < r + 1 && 0 <= r2 < n_c(sv) && ck(sv)[r2] as int == key && #[trigger] cseg(sv, r2) == seg;
        assert(r2 == r);
        assert(ck(sv)[r] as int == key && cseg(sv, r) == seg);
    }
    if ck(sv)[r] as int == key && cseg(sv, r) == seg {
        assert(r <= r < r + 1 && cseg(sv, r) == seg);
    }
}

/// Bits of an OR with one set bit.
proof fn lemma_bit_or1(m: u64, t: u64, u: u64)
    requires t < 64, u < 64,
    ensures bit(m | (1u64 << t), u) == (bit(m, u) || u == t),
{
    assert(t < 64 && u < 64 ==> ((((m | (1u64 << t)) >> u) & 1u64 == 1u64) == (((m >> u) & 1u64 == 1u64) || u == t))) by (bit_vector);
}

/// Bits of an OR.
proof fn lemma_bit_or(a: u64, b: u64, u: u64)
    ensures bit(a | b, u) == (bit(a, u) || bit(b, u)),
{
    assert((((a | b) >> u) & 1u64 == 1u64) == (((a >> u) & 1u64 == 1u64) || ((b >> u) & 1u64 == 1u64))) by (bit_vector);
}

// ------------------------------------------------------------------------------------------------ 2. bitmaps

/// One bitmap task: the bits of the segment customers of rows `lo..hi`, in a zeroed bitmap of `nw` words of its own.
pub struct RangeBitsTask {
    pub ckey: &'static [i64],
    pub cbits: Arc<Vec<u64>>,
    pub nc: usize,
    pub lo: usize,
    pub hi: usize,
    pub kmin: i64,
    pub nr: usize,
    pub nw: usize,
    pub sv: Ghost<StoresView>,
    pub seg: Ghost<Seq<u8>>,
}

impl WorkerTask for RangeBitsTask {
    type Output = Vec<u64>;

    open spec fn pre(&self) -> bool {
        &&& self.ckey@ == ck(self.sv@) && self.nc as int == n_c(self.sv@)
        &&& self.nc <= 64 * self.cbits@.len()
        &&& forall|r: int| 0 <= r < self.nc ==> #[trigger] word_bit(self.cbits@, r) == (cseg(self.sv@, r) == self.seg@)
        &&& keys_within(self.sv@, self.kmin as int, self.nr as int)
        &&& self.lo <= self.hi <= self.nc
        &&& self.nr <= 64 * self.nw
    }

    open spec fn post(&self, out: Vec<u64>) -> bool {
        &&& out@.len() == self.nw
        &&& range_bits_ok(out@, self.sv@, self.seg@, self.kmin as int, self.nr as int, self.lo as int, self.hi as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: Vec<u64>) {
        let ghost (sv, seg) = (self.sv@, self.seg@);
        let ghost (kmin, nr, lo) = (self.kmin as int, self.nr as int, self.lo as int);
        let cbits: &Vec<u64> = &*self.cbits;
        let mut out = fresh_u64(self.nw);
        let ghost nw = out@.len();
        proof {
            assert forall|x: int| 0 <= x < nr implies #[trigger] word_bit(out@, x) == seg_key_in(sv, seg, lo, lo, kmin + x) by {
                assert(out@[x / 64] == 0u64);
                lemma_bit_zero((x % 64) as u64);
            }
        }
        let mut r = self.lo;
        while r < self.hi
            invariant
                self.ckey@ == ck(sv), self.nc as int == n_c(sv), self.nc <= 64 * cbits@.len(), *cbits == *self.cbits,
                forall|r2: int| 0 <= r2 < self.nc ==> #[trigger] word_bit(cbits@, r2) == (cseg(sv, r2) == seg),
                keys_within(sv, kmin, nr), kmin == self.kmin as int, nr == self.nr as int, lo == self.lo as int,
                self.lo <= r <= self.hi, self.hi <= self.nc,
                out@.len() == nw, nr <= 64 * nw,
                forall|x: int| 0 <= x < nr ==> #[trigger] word_bit(out@, x) == seg_key_in(sv, seg, lo, r as int, kmin + x),
            decreases self.hi - r,
        {
            assert(r / 64 < cbits@.len()) by (nonlinear_arith) requires r < self.nc, self.nc <= 64 * cbits@.len();
            let inseg = (cbits[r / 64] >> ((r % 64) as u64)) & 1 == 1;
            assert(word_bit(cbits@, r as int) == inseg);
            proof {
                assert forall|x: int| 0 <= x < nr && !inseg implies #[trigger] word_bit(out@, x) == seg_key_in(sv, seg, lo, r + 1, kmin + x) by {
                    lemma_ski_step(sv, seg, lo, r as int, kmin + x);
                }
            }
            if inseg {
                let k = self.ckey[r];
                assert(kmin <= k as int && (k as int) < kmin + nr);
                let x0 = (k as i128 - self.kmin as i128) as usize;
                assert(x0 / 64 < nw) by (nonlinear_arith) requires x0 < nr, nr <= 64 * nw;
                let wi = x0 / 64;
                let t = (x0 % 64) as u64;
                let w = out[wi];
                let ghost out0 = out@;
                crate::gendb_entry::work::put(&mut out, wi, w | (1u64 << t));
                proof {
                    assert forall|x: int| 0 <= x < nr implies #[trigger] word_bit(out@, x) == seg_key_in(sv, seg, lo, r + 1, kmin + x) by {
                        lemma_ski_step(sv, seg, lo, r as int, kmin + x);
                        assert(word_bit(out0, x) == seg_key_in(sv, seg, lo, r as int, kmin + x));
                        if x / 64 == wi as int {
                            lemma_bit_or1(w, t, (x % 64) as u64);
                            assert((x % 64 == t as int) == (x == x0 as int));
                        } else {
                            assert(out@[x / 64] == out0[x / 64]);
                            assert(x != x0 as int);
                        }
                    }
                }
            }
            r = r + 1;
        }
        out
    }
}

/// One merge task: the words `w_lo..w_hi` of the OR of the bitmaps, built by the task.
pub struct RangeMergeTask {
    pub parts: Arc<Vec<Vec<u64>>>,
    pub np: usize,
    pub nw: usize,
    pub bounds: Ghost<Seq<int>>,
    pub w_lo: usize,
    pub w_hi: usize,
    pub kmin: i64,
    pub nr: usize,
    pub sv: Ghost<StoresView>,
    pub seg: Ghost<Seq<u8>>,
}

/// The build tasks' bitmaps cover rows `0..n_c` in consecutive ranges `bounds`.
pub open spec fn parts_bits_ok(parts: Seq<Vec<u64>>, bounds: Seq<int>, nw: int, sv: StoresView, seg: Seq<u8>, kmin: int, nr: int) -> bool {
    &&& bounds.len() == parts.len() + 1
    &&& bounds[0] == 0 && bounds[parts.len() as int] == n_c(sv)
    &&& forall|t: int| 0 <= t < parts.len() ==> bounds[t] <= #[trigger] bounds[t + 1]
    &&& forall|t: int| 0 <= t < parts.len() ==> (#[trigger] parts[t])@.len() == nw
        && range_bits_ok(parts[t]@, sv, seg, kmin, nr, bounds[t], bounds[t + 1])
}

impl WorkerTask for RangeMergeTask {
    type Output = Vec<u64>;

    open spec fn pre(&self) -> bool {
        &&& self.parts@.len() == self.np
        &&& self.w_lo <= self.w_hi
        &&& parts_bits_ok(self.parts@, self.bounds@, self.nw as int, self.sv@, self.seg@, self.kmin as int, self.nr as int)
        &&& self.np >= 1
        &&& self.w_hi <= self.nw
    }

    open spec fn post(&self, out: Vec<u64>) -> bool {
        &&& out@.len() == self.w_hi - self.w_lo
        &&& forall|x: int| 64 * self.w_lo <= x < 64 * self.w_hi && x < self.nr ==>
                #[trigger] bit(out@[x / 64 - self.w_lo], (x % 64) as u64) == seg_key_in(self.sv@, self.seg@, 0, n_c(self.sv@), self.kmin + x)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.w_lo as u64, self.w_hi as u64)
    }

    fn run(self) -> (out: Vec<u64>) {
        let ghost (sv, seg, bounds) = (self.sv@, self.seg@, self.bounds@);
        let ghost (kmin, nr) = (self.kmin as int, self.nr as int);
        let parts: &Vec<Vec<u64>> = &*self.parts;
        let np = self.np;
        let ghost nw = self.nw as int;
        let mut out: Vec<u64> = Vec::with_capacity(self.w_hi - self.w_lo);
        let mut w = self.w_lo;
        while w < self.w_hi
            invariant
                parts@.len() == np, np >= 1, *parts == *self.parts, self.w_lo <= w <= self.w_hi, self.w_hi <= nw,
                parts_bits_ok(parts@, bounds, nw, sv, seg, kmin, nr),
                kmin == self.kmin as int, nr == self.nr as int, sv == self.sv@, seg == self.seg@,
                out@.len() == w - self.w_lo,
                forall|x: int| 64 * self.w_lo <= x < 64 * w && x < nr ==>
                    #[trigger] bit(out@[x / 64 - self.w_lo], (x % 64) as u64) == seg_key_in(sv, seg, 0, n_c(sv), kmin + x),
            decreases self.w_hi - w,
        {
            let mut acc: u64 = 0;
            let mut t: usize = 0;
            proof {
                assert forall|u: u64| u < 64 && 64 * w + u < nr implies #[trigger] bit(acc, u) == seg_key_in(sv, seg, 0, bounds[0], kmin + 64 * w + u) by {
                    lemma_bit_zero(u);
                }
            }
            while t < np
                invariant
                    parts@.len() == np, np >= 1, self.w_lo <= w < self.w_hi, self.w_hi <= nw,
                    parts_bits_ok(parts@, bounds, nw, sv, seg, kmin, nr), t <= np,
                    forall|u: u64| u < 64 && 64 * w + u < nr ==> #[trigger] bit(acc, u) == seg_key_in(sv, seg, 0, bounds[t as int], kmin + 64 * w + u),
                decreases np - t,
            {
                let ghost tt = t as int;
                assert(parts@[tt]@.len() == nw && range_bits_ok(parts@[tt]@, sv, seg, kmin, nr, bounds[tt], bounds[tt + 1]));
                assert(bounds[tt] <= bounds[tt + 1]);
                let y = parts[t][w];
                let ghost acc0 = acc;
                acc = acc | y;
                proof {
                    assert forall|u: u64| u < 64 && 64 * w + u < nr implies #[trigger] bit(acc, u) == seg_key_in(sv, seg, 0, bounds[tt + 1], kmin + 64 * w + u) by {
                        let x = 64 * w + u;
                        lemma_bit_or(acc0, y, u);
                        assert(x / 64 == w as int && x % 64 == u as int);
                        assert(word_bit(parts@[tt]@, x) == seg_key_in(sv, seg, bounds[tt], bounds[tt + 1], kmin + x));
                        lemma_bounds_nonneg(bounds, np as int, tt);
                        lemma_ski_split(sv, seg, 0, bounds[tt], bounds[tt + 1], kmin + x);
                    }
                }
                t = t + 1;
            }
            let ghost out0 = out@;
            out.push(acc);
            proof {
                assert forall|x: int| 64 * self.w_lo <= x < 64 * (w + 1) && x < nr implies
                    #[trigger] bit(out@[x / 64 - self.w_lo], (x % 64) as u64) == seg_key_in(sv, seg, 0, n_c(sv), kmin + x) by {
                    if x < 64 * w {
                        assert(out@[x / 64 - self.w_lo] == out0[x / 64 - self.w_lo]);
                    } else {
                        assert(x / 64 == w as int);
                        let u = (x - 64 * w) as u64;
                        assert(x % 64 == u as int);
                        assert(bit(acc, u) == seg_key_in(sv, seg, 0, bounds[np as int], kmin + 64 * w + u));
                    }
                }
            }
            w = w + 1;
        }
        out
    }
}

/// `0 <= bounds[t]`.
proof fn lemma_bounds_nonneg(bounds: Seq<int>, np: int, t: int)
    requires bounds.len() == np + 1, bounds[0] == 0, 0 <= t <= np, forall|u: int| 0 <= u < np ==> bounds[u] <= #[trigger] bounds[u + 1],
    ensures 0 <= bounds[t],
    decreases t,
{
    if t > 0 {
        lemma_bounds_nonneg(bounds, np, t - 1);
        let t1 = t - 1;
        assert(bounds[t1] <= bounds[t1 + 1]);
    }
}

/// The range set of the customers when their keys span at most `RANGE_FACTOR` times their count; `None` otherwise.
pub fn range_set(cc: CustCols, shared: Arc<Vec<u64>>, mn: i64, mx: i64, workers: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>,
    Ghost(seg): Ghost<Seq<u8>>) -> (r: Result<Option<(Vec<u64>, i64, usize)>, WorkerFailure>)
    requires
        cust_cols_ok(cc, sv, seg), 1 <= workers <= MAX_WORKERS,
        cc.nc <= 64 * shared@.len(),
        forall|r: int| 0 <= r < cc.nc ==> #[trigger] word_bit(shared@, r) == (cseg(sv, r) == seg),
        forall|r: int| 0 <= r < cc.nc ==> mn <= #[trigger] ck(sv)[r] && ck(sv)[r] <= mx,
    ensures r matches Ok(Some((bits, kmin, nr))) ==> range_ok(bits@, sv, seg, kmin as int, nr as int),
{
    let nc = cc.nc;
    if nc == 0 {
        return Ok(None);
    }
    let span: i128 = mx as i128 - mn as i128 + 1;
    if span < 1 || span > RANGE_FACTOR * (nc as i128) || span > 0x100_0000_0000 || span >= usize::MAX as i128 {
        return Ok(None);
    }
    let nr = span as usize;
    assert(nr as int == span as int);
    let nw = nr / 64 + 1;
    proof {
        assert(nr as int == mx as int - mn as int + 1);
        assert forall|r: int| 0 <= r < n_c(sv) implies mn as int <= #[trigger] ck(sv)[r] as int && (ck(sv)[r] as int) < mn as int + nr as int by {
            assert(mn <= ck(sv)[r] && ck(sv)[r] <= mx);
        }
        assert(keys_within(sv, mn as int, nr as int));
        assert(nr <= 64 * nw) by (nonlinear_arith) requires nw == nr / 64 + 1;
    }
    // 2. one bitmap per build task, within the budget
    let most = RANGE_BUDGET_WORDS / nw;
    let nb0 = if most < 1 { 1 } else if most < workers { most } else { workers };
    let want = nc / 131072 + 1;
    let nb = if want < nb0 { want } else { nb0 };
    let q = nc / nb;
    let rm = nc % nb;
    let mut btasks: Vec<RangeBitsTask> = Vec::new();
    let mut lo: usize = 0;
    let mut k: usize = 0;
    while k < nb
        invariant
            cust_cols_ok(cc, sv, seg), 1 <= nb <= MAX_WORKERS, k <= nb, nc == cc.nc, btasks@.len() == k,
            q == nc / nb, rm == nc % nb, lo == split_at(nc as int, nb as int, k as int),
            cc.nc <= 64 * shared@.len(),
            forall|r: int| 0 <= r < cc.nc ==> #[trigger] word_bit(shared@, r) == (cseg(sv, r) == seg),
            keys_within(sv, mn as int, nr as int), nr <= 64 * nw,
            forall|t: int| 0 <= t < k ==> (#[trigger] btasks@[t]).pre() && btasks@[t].sv@ == sv && btasks@[t].seg@ == seg
                && btasks@[t].kmin == mn && btasks@[t].nr == nr && btasks@[t].nw == nw
                && btasks@[t].lo == split_at(nc as int, nb as int, t) && btasks@[t].hi == split_at(nc as int, nb as int, t + 1),
        decreases nb - k,
    {
        proof { lemma_split(nc as int, nb as int, k as int); }
        let hi = lo + q + if k < rm { 1 } else { 0 };
        btasks.push(RangeBitsTask { ckey: cc.ckey, cbits: shared.clone(), nc, lo, hi, kmin: mn, nr, nw, sv: Ghost(sv), seg: Ghost(seg) });
        lo = hi;
        k = k + 1;
    }
    let ghost btasks0 = btasks@;
    let parts = match fork_join(dispatch, btasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    let ghost bounds = Seq::new((nb + 1) as nat, |t: int| split_at(nc as int, nb as int, t));
    proof {
        lemma_split(nc as int, nb as int, 0);
        lemma_split(nc as int, nb as int, (nb - 1) as int);
        assert forall|t: int| 0 <= t < nb implies bounds[t] <= #[trigger] bounds[t + 1] by {
            lemma_split(nc as int, nb as int, t);
        }
        assert forall|t: int| 0 <= t < nb implies (#[trigger] parts@[t])@.len() == nw
            && range_bits_ok(parts@[t]@, sv, seg, mn as int, nr as int, bounds[t], bounds[t + 1]) by {
            assert(btasks0[t].post(parts@[t]));
        }
        assert(parts_bits_ok(parts@, bounds, nw as int, sv, seg, mn as int, nr as int));
    }
    // 3. the OR of the bitmaps, by word ranges
    let parts = Arc::new(parts);
    let mwant = nw / 2048 + 1;
    let nm0 = if nw < workers { nw } else { workers };
    let nm = if mwant < nm0 { mwant } else { nm0 };
    let mq = nw / nm;
    let mrm = nw % nm;
    let mut mtasks: Vec<RangeMergeTask> = Vec::new();
    let mut w_lo: usize = 0;
    let mut k: usize = 0;
    while k < nm
        invariant
            1 <= nm <= MAX_WORKERS, nm <= nw, k <= nm, mtasks@.len() == k, parts@.len() == nb, nb >= 1,
            mq == nw / nm, mrm == nw % nm, w_lo == split_at(nw as int, nm as int, k as int),
            parts_bits_ok(parts@, bounds, nw as int, sv, seg, mn as int, nr as int),
            forall|t: int| 0 <= t < k ==> (#[trigger] mtasks@[t]).pre() && mtasks@[t].sv@ == sv && mtasks@[t].seg@ == seg
                && mtasks@[t].kmin == mn && mtasks@[t].nw == nw && mtasks@[t].nr == nr
                && mtasks@[t].w_lo == split_at(nw as int, nm as int, t) && mtasks@[t].w_hi == split_at(nw as int, nm as int, t + 1),
        decreases nm - k,
    {
        proof { lemma_split(nw as int, nm as int, k as int); }
        let w_hi = w_lo + mq + if k < mrm { 1 } else { 0 };
        mtasks.push(RangeMergeTask { parts: parts.clone(), np: nb, nw, bounds: Ghost(bounds), w_lo, w_hi, kmin: mn, nr,
            sv: Ghost(sv), seg: Ghost(seg) });
        w_lo = w_hi;
        k = k + 1;
    }
    let ghost mtasks0 = mtasks@;
    let mouts = match fork_join(dispatch, mtasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    let ghost mouts0 = mouts@;
    let mut mouts = mouts;
    let mut bits: Vec<u64> = Vec::with_capacity(nw);
    let mut t: usize = 0;
    proof { lemma_split(nw as int, nm as int, 0); }
    while t < nm
        invariant
            1 <= nm, t <= nm, mouts0.len() == nm, mtasks0.len() == nm,
            mouts@ == mouts0.subrange(t as int, nm as int),
            bits@.len() == split_at(nw as int, nm as int, t as int),
            forall|u: int| 0 <= u < nm ==> (#[trigger] mtasks0[u]).post(mouts0[u]) && mtasks0[u].sv@ == sv && mtasks0[u].seg@ == seg
                && mtasks0[u].kmin == mn && mtasks0[u].nr == nr
                && mtasks0[u].w_lo == split_at(nw as int, nm as int, u) && mtasks0[u].w_hi == split_at(nw as int, nm as int, u + 1),
            forall|x: int| 0 <= x < 64 * split_at(nw as int, nm as int, t as int) && x < nr ==>
                #[trigger] word_bit(bits@, x) == seg_key_in(sv, seg, 0, n_c(sv), mn + x),
        decreases nm - t,
    {
        proof { lemma_split(nw as int, nm as int, t as int); }
        let ghost (wl, wh) = (split_at(nw as int, nm as int, t as int), split_at(nw as int, nm as int, t + 1));
        let mut w = mouts.remove(0);
        let ghost bits0 = bits@;
        let ghost w0 = w@;
        assert(w0 == mouts0[t as int]@);
        assert(mtasks0[t as int].post(mouts0[t as int]));
        bits.append(&mut w);
        proof {
            assert(bits@ == bits0 + w0);
            assert forall|x: int| 0 <= x < 64 * wh && x < nr implies #[trigger] word_bit(bits@, x) == seg_key_in(sv, seg, 0, n_c(sv), mn + x) by {
                if x < 64 * wl {
                    assert(word_bit(bits0, x) == seg_key_in(sv, seg, 0, n_c(sv), mn + x));
                    assert(x / 64 < wl);
                    assert(bits@[x / 64] == bits0[x / 64]);
                } else {
                    assert(x / 64 >= wl);
                    assert(bits@[x / 64] == w0[x / 64 - wl]);
                    assert(bit(w0[x / 64 - wl], (x % 64) as u64) == seg_key_in(sv, seg, 0, n_c(sv), mn + x));
                }
            }
            assert(mouts@ =~= mouts0.subrange(t + 1, nm as int));
        }
        t = t + 1;
    }
    proof {
        lemma_split(nw as int, nm as int, (nm - 1) as int);
        assert(bits@.len() == nw);
        assert forall|x: int| 0 <= x < nr implies #[trigger] word_bit(bits@, x) == seg_key_in(sv, seg, 0, n_c(sv), mn as int + x) by {
            assert(x < 64 * nw);
        }
    }
    Ok(Some((bits, mn, nr)))
}

} // verus!
