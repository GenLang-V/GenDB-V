//! The partsupp scan of one row range `[lo, hi)` (`ScanTask`, one worker task per range; ranges are fixed row
//! counts, a part's rows may lie in several ranges).
//!
//! Per block of `BLK` rows: (1) the selection of the qualifying rows by the supplier probe (`Probe`): either an
//! exact bitmap over the supplier keys `base .. base + nbits` (`select_exact`, branch-free), or, for supplier keys
//! spread too widely for such a bitmap, a hashed filter bitmap with the keys of the qualifying suppliers in hash
//! buckets behind it (`select_hashed`: a set filter bit is confirmed in the key's bucket, or by a binary search of
//! the sorted keys when a bucket would hold more than `probe::MAX_BUCKET` keys); (2) a gather of the selected rows'
//! part key and value `ps_supplycost * ps_availqty` into small buffers (`gather_block`); (3) run aggregation
//! (`push_row`): consecutive qualifying rows with the same part key form one run `(sum, key)`. Every closed run is
//! stored, in row order; `sorted` tells whether the runs' keys only increased.
//!
//! State (`RunState::inv` at row position `pos`): the ghost list `all` of every closed run plus the open run
//! describe `[lo, pos)` (for every key, their sums add up to the range sum and the key occurs exactly when some row
//! has it); the stored runs are `all`; `sorted` records that the keys have only increased; `total` and `mass` are
//! the range's value sum and absolute mass, the mass at most `i128::MAX` (a row that would exceed it stops the scan
//! with `OVER`: the statement is then outside the capacity domain); the runs' absolute sums add up to at most the
//! mass, and there are at most as many runs as rows (so a buffer of `hi - lo` slots never fills).
//!
//! Buffers: each task allocates its own: the run lists with one slot per row of its range, at least `BIG` slots,
//! so that the allocator maps fresh zero pages for them (no memset) and only the slots the task writes are ever
//! touched; and the block buffers (`BLK` entries each).
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::numeric::abs;
use crate::gendb_entry::parallel::WorkerTask;
use crate::gendb_entry::stores::StoresView;
use crate::agent::model::*;
use crate::agent::normal::*;
use crate::agent::groups::*;
use crate::agent::runs::*;
use crate::agent::sem::lemma_product_bound;
use crate::agent::common::msort::{pairs, lemma_pairs_push, lemma_pairs_frame};
use crate::agent::common::bitmap::bit_at;
use crate::agent::common::kset::{has_key, incr, kset_has};
use crate::agent::filter::Sorted;

verus! {

/// Rows per block.
pub const BLK: usize = 1024;

/// Run slots of a task: at least 32 MiB of `i64` keys, so that the run lists are fresh lazily zeroed mappings (see
/// the module header on buffers).
pub const BIG: usize = 4_400_000;

/// Scan status: done, or the absolute mass leaves `i128`.
pub const GO: u8 = 0;
pub const OVER: u8 = 1;

/// `i128::MAX` as an integer.
pub open spec fn imax() -> int { i128::MAX as int }

/// `2^113`: a bound of every row value (`sem::lemma_val_bound`).
pub open spec fn vbound() -> int { 0x2_0000_0000_0000_0000_0000_0000_0000 }

// ------------------------------------------------------------------------------------------ the supplier probe

/// Bit `b` of the supplier row bitmap is the supplier flag of row `b`.
pub open spec fn bits_ok(words: Seq<u64>, nbits: int, sv: StoresView, p: Seq<u8>) -> bool {
    &&& nbits == supp_n(sv)
    &&& 64 * words.len() >= nbits
    &&& forall|b: int| 0 <= b < nbits ==> #[trigger] bit_at(words, b) == supp_ok(sv, p, b)
}

/// Bit `o` of the exact bitmap tells whether supplier key `base + o` belongs to a supplier of a nation named `p`;
/// no such supplier has a key outside `base .. base + nbits`.
pub open spec fn kbits_ok(words: Seq<u64>, base: int, nbits: int, sv: StoresView, p: Seq<u8>) -> bool {
    &&& words.len() >= 1 && 64 * words.len() >= nbits && nbits >= 0
    &&& forall|o: int| 0 <= o < nbits ==> #[trigger] bit_at(words, o) == key_ok(sv, p, base + o)
    &&& forall|s: int| #[trigger] key_ok(sv, p, s) ==> base <= s < base + nbits
}

/// The multiplier of the filter hash (an odd 64-bit constant with well-mixed bits).
pub const HMUL: u64 = 0x9E37_79B9_7F4A_7C15;

/// The filter slot of key `s`: the top `64 - shift` bits of `s * HMUL mod 2^64`.
pub open spec fn slot(s: i64, shift: u64) -> int {
    ((((s as u64) as u128 * (HMUL as u128)) as u64) >> shift) as int
}

/// The filter slot of key `s`.
#[inline(always)]
pub fn hash_slot(s: i64, shift: u64) -> (h: u64)
    requires shift < 64,
    ensures h == slot(s, shift),
    no_unwind
{
    let a: u128 = (s as u64) as u128;
    let m: u128 = HMUL as u128;
    proof {
        assert(a * m <= 0xFFFF_FFFF_FFFF_FFFFu128 * 0xFFFF_FFFF_FFFF_FFFFu128) by (nonlinear_arith)
            requires a <= 0xFFFF_FFFF_FFFF_FFFFu128, m <= 0xFFFF_FFFF_FFFF_FFFFu128;
    }
    let x: u64 = (a * m) as u64;
    x >> shift
}

/// The key's bits with its high half folded into its low half (keys below `2^32` are unchanged), so that key sets
/// built as multiples of the multiplier's inverse do not all share the top bits of the product.
pub open spec fn premix(s: i64) -> u64 {
    (s as u64) ^ ((s as u64) >> 32u64)
}

/// The bucket (and partition) slot of key `s`: the top `64 - shift` bits of `premix(s) * HMUL mod 2^64`. The
/// filter keeps the cheaper `slot`: a filter that does not spread the keys costs one bucket search per row, while
/// buckets and partitions that do not spread them would cost far more.
pub open spec fn pslot(s: i64, shift: u64) -> int {
    (((premix(s) as u128 * (HMUL as u128)) as u64) >> shift) as int
}

/// The filter slot of key `s` under either hash (`fmix`: premixed, used when the plain hash puts most qualifying
/// keys on shared slots, see `probe::hashed_filter`).
pub open spec fn fslot(s: i64, shift: u64, fmix: bool) -> int {
    if fmix { pslot(s, shift) } else { slot(s, shift) }
}

/// The bucket slot of key `s`.
#[inline(always)]
pub fn hash_pslot(s: i64, shift: u64) -> (h: u64)
    requires shift < 64,
    ensures h == pslot(s, shift),
    no_unwind
{
    let u: u64 = s as u64;
    let a: u128 = (u ^ (u >> 32u64)) as u128;
    let m: u128 = HMUL as u128;
    proof {
        assert(a * m <= 0xFFFF_FFFF_FFFF_FFFFu128 * 0xFFFF_FFFF_FFFF_FFFFu128) by (nonlinear_arith)
            requires a <= 0xFFFF_FFFF_FFFF_FFFFu128, m <= 0xFFFF_FFFF_FFFF_FFFFu128;
    }
    let x: u64 = (a * m) as u64;
    x >> shift
}

/// Key `s` lies in bucket `b` (`[offs[b], offs[b + 1])`) of the bucketed keys `qk`.
pub open spec fn bucket_has(qk: Seq<i64>, offs: Seq<usize>, b: int, s: int) -> bool {
    exists|i: int| offs[b] <= i < offs[b + 1] && #[trigger] qk[i] as int == s
}

/// `qkeys` holds exactly the keys of the suppliers of nations named `p`, each in its bucket `pslot(key, 64 - qlg)`
/// (`2^qlg` buckets), and the filter bitmap (`2^(64 - shift)` slots) has the slot of each of them set.
pub open spec fn hashed_ok(words: Seq<u64>, shift: u64, fmix: bool, qkeys: Seq<i64>, qoffs: Seq<usize>, qlg: u64,
    sv: StoresView, p: Seq<u8>) -> bool
{
    &&& 1 <= shift < 64 && (0xFFFF_FFFF_FFFF_FFFFu64 >> shift) < 64 * words.len()
    &&& 1 <= qlg <= 24 && qoffs.len() == ((1u64 << qlg) as int) + 1
    &&& forall|b: int, c: int| 0 <= b <= c < qoffs.len() ==> qoffs[b] <= qoffs[c]
    &&& qoffs[qoffs.len() - 1] <= qkeys.len()
    &&& forall|s: i64| #[trigger] key_ok(sv, p, s as int) == bucket_has(qkeys, qoffs, pslot(s, (64 - qlg) as u64), s as int)
    &&& forall|s: i64| #[trigger] key_ok(sv, p, s as int) ==> bit_at(words, fslot(s, shift, fmix))
}

/// The hashed filter with the strictly increasing keys of the qualifying suppliers behind it (searched by
/// bisection; used when the hash buckets are too unequal, see `probe::MAX_BUCKET`).
pub open spec fn sorted_ok(words: Seq<u64>, shift: u64, fmix: bool, qkeys: Seq<i64>, sv: StoresView, p: Seq<u8>) -> bool {
    &&& 1 <= shift < 64 && (0xFFFF_FFFF_FFFF_FFFFu64 >> shift) < 64 * words.len()
    &&& incr(qkeys)
    &&& forall|s: i64| #[trigger] key_ok(sv, p, s as int) == has_key(qkeys, s as int)
    &&& forall|s: i64| #[trigger] key_ok(sv, p, s as int) ==> bit_at(words, fslot(s, shift, fmix))
}

/// The hashed filter with either layout of the qualifying keys behind it.
pub open spec fn hprobe_ok(words: Seq<u64>, shift: u64, fmix: bool, qkeys: Seq<i64>, qoffs: Seq<usize>, qlg: u64,
    bsearch: bool, sv: StoresView, p: Seq<u8>) -> bool
{
    if bsearch { sorted_ok(words, shift, fmix, qkeys, sv, p) } else { hashed_ok(words, shift, fmix, qkeys, qoffs, qlg, sv, p) }
}

/// How a scan tells qualifying partsupp rows by their supplier key.
pub struct Probe {
    pub hashed: bool,
    /// Hashed filter: the qualifying keys are strictly increasing and searched by bisection (else bucketed).
    pub bsearch: bool,
    /// Hashed filter: its slots are `pslot` (else `slot`).
    pub fmix: bool,
    pub words: Arc<Vec<u64>>,
    /// Exact bitmap: the key of bit 0 and the number of bits.
    pub base: i64,
    pub nbits: usize,
    /// Hashed filter: the shift of `slot`, and the qualifying keys in hash buckets.
    pub shift: u64,
    pub qkeys: Arc<Vec<i64>>,
    pub qoffs: Arc<Vec<usize>>,
    pub qlg: u64,
}

/// The probe decides `key_ok` for every supplier key.
pub open spec fn probe_ok(pr: Probe, sv: StoresView, p: Seq<u8>) -> bool {
    &&& !pr.hashed ==> kbits_ok((*pr.words)@, pr.base as int, pr.nbits as int, sv, p) && pr.nbits <= 0x4000_0000_0000_0000
    &&& pr.hashed ==> hprobe_ok((*pr.words)@, pr.shift, pr.fmix, (*pr.qkeys)@, (*pr.qoffs)@, pr.qlg, pr.bsearch, sv, p)
}

/// Whether `s` lies in its bucket of the bucketed keys (a linear search of the bucket).
#[inline(always)]
pub fn bucket_find(qk: &Vec<i64>, qoffs: &Vec<usize>, qlg: u64, s: i64) -> (r: bool)
    requires
        1 <= qlg <= 24, qoffs@.len() == ((1u64 << qlg) as int) + 1,
        forall|b: int, c: int| 0 <= b <= c < qoffs@.len() ==> qoffs@[b] <= qoffs@[c],
        qoffs@[qoffs@.len() - 1] <= qk@.len(),
    ensures r == bucket_has(qk@, qoffs@, pslot(s, (64 - qlg) as u64), s as int),
    no_unwind
{
    let h = hash_pslot(s, 64 - qlg);
    proof {
        lemma_slot_bucket(s, qlg);
        assert(qlg <= 24);
        assert((1u64 << qlg) <= 0x100_0000u64) by (bit_vector) requires qlg <= 24;
    }
    let b = h as usize;
    let lo = qoffs[b];
    let hi = qoffs[b + 1];
    proof {
        assert(qoffs@[b as int] <= qoffs@[b + 1] <= qoffs@[qoffs@.len() - 1]);
    }
    let mut i = lo;
    while i < hi
        invariant
            lo <= i <= hi, hi <= qk@.len(), lo == qoffs@[b as int], hi == qoffs@[b + 1], b == pslot(s, (64 - qlg) as u64),
            forall|x: int| lo <= x < i ==> qk@[x] != s,
        decreases hi - i,
    {
        if qk[i] == s {
            proof {
                assert(qk@[i as int] as int == s as int);
            }
            return true;
        }
        i = i + 1;
    }
    proof {
        assert forall|x: int| qoffs@[b as int] <= x < qoffs@[b + 1] implies #[trigger] qk@[x] as int != s as int by {}
    }
    false
}

/// A bucket index is below `2^qlg`.
pub proof fn lemma_slot_bucket(s: i64, qlg: u64)
    requires 1 <= qlg <= 24,
    ensures 0 <= pslot(s, (64 - qlg) as u64) < ((1u64 << qlg) as int),
{
    let x = (premix(s) as u128 * (HMUL as u128)) as u64;
    let sh = (64 - qlg) as u64;
    assert(x >> sh < (1u64 << qlg)) by (bit_vector) requires 1 <= qlg <= 24, sh == 64 - qlg;
}

/// Every filter slot lies inside the bitmap.
pub proof fn lemma_slot_in(s: i64, shift: u64, nw: int)
    requires 1 <= shift < 64, (0xFFFF_FFFF_FFFF_FFFFu64 >> shift) < 64 * nw,
    ensures
        0 <= slot(s, shift) < 64 * nw, slot(s, shift) <= (0xFFFF_FFFF_FFFF_FFFFu64 >> shift),
        0 <= pslot(s, shift) < 64 * nw, pslot(s, shift) <= (0xFFFF_FFFF_FFFF_FFFFu64 >> shift),
{
    let x = ((s as u64) as u128 * (HMUL as u128)) as u64;
    assert(x >> shift <= 0xFFFF_FFFF_FFFF_FFFFu64 >> shift) by (bit_vector);
    let y = (premix(s) as u128 * (HMUL as u128)) as u64;
    assert(y >> shift <= 0xFFFF_FFFF_FFFF_FFFFu64 >> shift) by (bit_vector);
}

// ------------------------------------------------------------------------------------------ run state

/// The run aggregation state of one task.
pub struct RunState {
    pub keys: Vec<i64>,
    pub sums: Vec<i128>,
    pub cap: usize,
    pub used: usize,
    pub have: bool,
    pub cur_key: i64,
    pub cur_sum: i128,
    pub sorted: bool,
    pub total: i128,
    pub mass: i128,
    /// Every closed run, in row order.
    pub all: Ghost<Seq<(int, int)>>,
}

impl RunState {
    /// The stored runs as (sum, key) pairs.
    pub open spec fn rs(&self) -> Seq<(int, int)> {
        pairs(self.sums@, self.keys@, 0, self.used as int)
    }

    /// The open run's contribution to key `k`.
    pub open spec fn open_sum(&self, k: int) -> int {
        if self.have && self.cur_key as int == k { self.cur_sum as int } else { 0 }
    }

    /// Key `k` has a closed run or is the open run's key.
    pub open spec fn key_in(&self, k: int) -> bool {
        rs_has(self.all@, k) || (self.have && self.cur_key as int == k)
    }

    /// The open run's absolute sum and count.
    pub open spec fn open_abs(&self) -> int {
        if self.have { abs(self.cur_sum as int) } else { 0 }
    }

    pub open spec fn open_cnt(&self) -> int {
        if self.have { 1 } else { 0 }
    }

    /// The buffers hold the stored runs (at most `cap`, the room reserved), and the stored runs are the closed runs.
    pub open spec fn wf(&self) -> bool {
        &&& self.keys@.len() == self.cap && self.sums@.len() == self.cap
        &&& self.used <= self.cap
        &&& self.rs() == self.all@
    }

    /// The state describes the rows `[lo, pos)`.
    pub open spec fn inv(&self, sv: StoresView, p: Seq<u8>, lo: int, pos: int) -> bool {
        &&& self.wf()
        &&& 0 <= lo <= pos
        &&& forall|k: int| #[trigger] rs_sum(self.all@, k) + self.open_sum(k) == rsum(sv, p, t_sum(sv, k), lo, pos)
        &&& forall|k: int| #[trigger] self.key_in(k) == (rsum(sv, p, t_cnt(sv, k), lo, pos) > 0)
        &&& !self.have ==> self.all@.len() == 0
        &&& self.sorted ==> strict(self.all@) && (self.have ==> forall|i: int| 0 <= i < self.all@.len() ==> (#[trigger] self.all@[i]).1 < self.cur_key)
        &&& self.total == rsum(sv, p, t_val(sv), lo, pos)
        &&& self.mass == rsum(sv, p, t_absv(sv), lo, pos)
        &&& rs_abs(self.all@) + self.open_abs() <= self.mass
        &&& self.all@.len() + self.open_cnt() <= pos - lo
    }

    /// The finished state describes `[lo, hi)`.
    pub open spec fn done(&self, sv: StoresView, p: Seq<u8>, lo: int, hi: int) -> bool {
        &&& self.wf()
        &&& runs_ok(sv, p, lo, hi, self.all@)
        &&& self.sorted ==> strict(self.all@)
        &&& self.total == rsum(sv, p, t_val(sv), lo, hi)
        &&& self.mass == rsum(sv, p, t_absv(sv), lo, hi)
        &&& rs_abs(self.all@) <= self.mass
        &&& self.all@.len() <= hi - lo
    }
}

/// An empty state with room for `cap` runs (in the task; see the module header on buffers).
pub fn new_state(cap: usize) -> (st: RunState)
    ensures st.wf(), st.cap == cap, st.used == 0, !st.have, st.sorted, st.total == 0, st.mass == 0,
        st.all@ == Seq::<(int, int)>::empty(),
{
    let st = RunState { keys: vec![0i64; cap], sums: vec![0i128; cap], cap, used: 0, have: false, cur_key: 0,
        cur_sum: 0, sorted: true, total: 0, mass: 0, all: Ghost(Seq::empty()) };
    proof {
        assert(st.rs() =~= Seq::<(int, int)>::empty());
    }
    st
}

/// A fresh state describes the empty range `[lo, lo)`.
pub proof fn lemma_new_inv(st: RunState, sv: StoresView, p: Seq<u8>, lo: int)
    requires st.wf(), !st.have, st.sorted, st.total == 0, st.mass == 0, st.all@ == Seq::<(int, int)>::empty(), 0 <= lo,
    ensures st.inv(sv, p, lo, lo),
{
    assert forall|k: int| #[trigger] st.key_in(k) == (rsum(sv, p, t_cnt(sv, k), lo, lo) > 0) by {}
}

/// Rows `[a, b)` without a qualifying row leave the state's meaning unchanged.
pub proof fn lemma_inv_skip(st: RunState, sv: StoresView, p: Seq<u8>, lo: int, a: int, b: int)
    requires st.inv(sv, p, lo, a), a <= b, forall|x: int| a <= x < b ==> !#[trigger] qrow(sv, p, x),
    ensures st.inv(sv, p, lo, b),
{
    assert forall|k: int| #[trigger] rs_sum(st.all@, k) + st.open_sum(k) == rsum(sv, p, t_sum(sv, k), lo, b) by {
        lemma_rsum_skip(sv, p, t_sum(sv, k), lo, a, b);
    }
    assert forall|k: int| #[trigger] st.key_in(k) == (rsum(sv, p, t_cnt(sv, k), lo, b) > 0) by {
        lemma_rsum_skip(sv, p, t_cnt(sv, k), lo, a, b);
    }
    lemma_rsum_skip(sv, p, t_val(sv), lo, a, b);
    lemma_rsum_skip(sv, p, t_absv(sv), lo, a, b);
}

/// The open run continues with row `c` (same key): the state describes `[lo, c + 1)`.
proof fn lemma_push_same(st0: RunState, st1: RunState, sv: StoresView, p: Seq<u8>, lo: int, c: int)
    requires
        st0.inv(sv, p, lo, c), qrow(sv, p, c), 0 <= c < ps_n(sv),
        st0.have, st0.cur_key as int == ps_pkeys(sv)[c] as int,
        st1.keys == st0.keys, st1.sums == st0.sums, st1.cap == st0.cap, st1.used == st0.used,
        st1.all == st0.all,
        st1.have, st1.cur_key == st0.cur_key, st1.cur_sum as int == st0.cur_sum as int + val(sv, c),
        st1.sorted == st0.sorted,
        st1.total as int == st0.total as int + val(sv, c),
        st1.mass as int == st0.mass as int + abs(val(sv, c)),
    ensures st1.inv(sv, p, lo, c + 1),
{
    lemma_rsum_step(sv, p, t_val(sv), lo, c);
    lemma_rsum_step(sv, p, t_absv(sv), lo, c);
    assert forall|kk: int| #[trigger] rs_sum(st1.all@, kk) + st1.open_sum(kk) == rsum(sv, p, t_sum(sv, kk), lo, c + 1) by {
        lemma_rsum_step(sv, p, t_sum(sv, kk), lo, c);
        assert(rs_sum(st0.all@, kk) + st0.open_sum(kk) == rsum(sv, p, t_sum(sv, kk), lo, c));
    }
    assert forall|kk: int| #[trigger] st1.key_in(kk) == (rsum(sv, p, t_cnt(sv, kk), lo, c + 1) > 0) by {
        lemma_rsum_step(sv, p, t_cnt(sv, kk), lo, c);
        lemma_rsum_bounds(sv, p, kk, lo, c);
        assert(st0.key_in(kk) == (rsum(sv, p, t_cnt(sv, kk), lo, c) > 0));
    }
}

/// Row `c` opens a new run after the open run was closed (or after no row): the state describes `[lo, c + 1)`.
proof fn lemma_push_new(st0: RunState, st1: RunState, sv: StoresView, p: Seq<u8>, lo: int, c: int)
    requires
        st0.inv(sv, p, lo, c), qrow(sv, p, c), 0 <= c < ps_n(sv),
        !(st0.have && st0.cur_key as int == ps_pkeys(sv)[c] as int),
        st1.wf(), st1.cap == st0.cap,
        st0.have ==> st1.all@ == st0.all@.push((st0.cur_sum as int, st0.cur_key as int)),
        !st0.have ==> st1.all@ == st0.all@,
        st1.have, st1.cur_key as int == ps_pkeys(sv)[c] as int, st1.cur_sum as int == val(sv, c),
        st1.sorted == (st0.sorted && !(st0.have && (ps_pkeys(sv)[c] as int) < st0.cur_key as int)),
        st1.total as int == st0.total as int + val(sv, c),
        st1.mass as int == st0.mass as int + abs(val(sv, c)),
    ensures st1.inv(sv, p, lo, c + 1),
{
    let e = (st0.cur_sum as int, st0.cur_key as int);
    lemma_rsum_step(sv, p, t_val(sv), lo, c);
    lemma_rsum_step(sv, p, t_absv(sv), lo, c);
    lemma_rsum_nonneg(sv, p, t_absv(sv), lo, c);
    assert forall|kk: int| #[trigger] rs_sum(st1.all@, kk) + st1.open_sum(kk) == rsum(sv, p, t_sum(sv, kk), lo, c + 1) by {
        lemma_rsum_step(sv, p, t_sum(sv, kk), lo, c);
        assert(rs_sum(st0.all@, kk) + st0.open_sum(kk) == rsum(sv, p, t_sum(sv, kk), lo, c));
        if st0.have {
            lemma_rs_push(st0.all@, e, kk);
        }
    }
    assert forall|kk: int| #[trigger] st1.key_in(kk) == (rsum(sv, p, t_cnt(sv, kk), lo, c + 1) > 0) by {
        lemma_rsum_step(sv, p, t_cnt(sv, kk), lo, c);
        lemma_rsum_bounds(sv, p, kk, lo, c);
        assert(st0.key_in(kk) == (rsum(sv, p, t_cnt(sv, kk), lo, c) > 0));
        if st0.have {
            lemma_rs_push(st0.all@, e, kk);
        }
    }
    if st0.have {
        lemma_abs_push(st0.all@, e);
    }
    if st1.sorted && st0.have {
        let rs = st1.all@;
        assert forall|i: int, j: int| 0 <= i < j < rs.len() implies (#[trigger] rs[i]).1 < (#[trigger] rs[j]).1 by {
            if j < st0.all@.len() {
                assert(rs[i] == st0.all@[i] && rs[j] == st0.all@[j]);
            } else {
                assert(rs[i] == st0.all@[i]);
            }
        }
        assert forall|i: int| 0 <= i < st1.all@.len() implies (#[trigger] st1.all@[i]).1 < st1.cur_key by {
            if i < st0.all@.len() {
                assert(st1.all@[i] == st0.all@[i]);
            }
        }
    }
}

/// Close the open run: it joins the stored runs.
#[inline(always)]
fn close_run(st: &mut RunState)
    requires old(st).wf(), old(st).have, old(st).used < old(st).cap,
    ensures
        final(st).wf(),
        final(st).all@ == old(st).all@.push((old(st).cur_sum as int, old(st).cur_key as int)),
        final(st).cap == old(st).cap, final(st).have == old(st).have,
        final(st).cur_key == old(st).cur_key, final(st).cur_sum == old(st).cur_sum,
        final(st).sorted == old(st).sorted,
        final(st).total == old(st).total, final(st).mass == old(st).mass,
    no_unwind
{
    let ghost st0 = *st;
    let ghost e = (st.cur_sum as int, st.cur_key as int);
    let u = st.used;
    let ghost kv0 = st.keys@;
    let ghost sv0 = st.sums@;
    st.keys[u] = st.cur_key;
    st.sums[u] = st.cur_sum;
    st.used = u + 1;
    proof {
        lemma_pairs_frame(sv0, kv0, st.sums@, st.keys@, 0, u as int);
        lemma_pairs_push(st.sums@, st.keys@, 0, u as int);
    }
    st.all = Ghost(st0.all@.push(e));
}

/// Add qualifying row `c` (key `k`, value `v`) after rows `[pos, c)` without a qualifying row.
#[inline(always)]
fn push_row(st: &mut RunState, k: i64, v: i128, Ghost(sv): Ghost<StoresView>, Ghost(p): Ghost<Seq<u8>>,
    Ghost(lo): Ghost<int>, Ghost(pos): Ghost<int>, Ghost(c): Ghost<int>) -> (r: u8)
    requires
        old(st).inv(sv, p, lo, pos),
        pos <= c < ps_n(sv), c - lo < old(st).cap, forall|x: int| pos <= x < c ==> !#[trigger] qrow(sv, p, x),
        qrow(sv, p, c), k == ps_pkeys(sv)[c], v == val(sv, c),
        -vbound() < v < vbound(),
    ensures
        r == GO ==> final(st).inv(sv, p, lo, c + 1) && final(st).cap == old(st).cap,
        r == OVER ==> rsum(sv, p, t_absv(sv), lo, c + 1) > imax(),
        r <= OVER,
    no_unwind
{
    let ghost st0 = *st;
    proof {
        lemma_inv_skip(st0, sv, p, lo, pos, c);
        lemma_rsum_nonneg(sv, p, t_absv(sv), lo, c);
        lemma_rsum_bounds(sv, p, 0, lo, c);
        lemma_abs_nonneg(st0.all@);
    }
    let av: i128 = if v < 0 { -v } else { v };
    if av > i128::MAX - st.mass {
        proof {
            lemma_rsum_step(sv, p, t_absv(sv), lo, c);
        }
        return OVER;
    }
    let mass2 = st.mass + av;
    let total2 = st.total + v;
    if st.have && st.cur_key == k {
        st.cur_sum = st.cur_sum + v;
        st.mass = mass2;
        st.total = total2;
        proof {
            lemma_push_same(st0, *st, sv, p, lo, c);
        }
    } else {
        if st.have {
            if k < st.cur_key {
                st.sorted = false;
            }
            close_run(st);
        }
        st.have = true;
        st.cur_key = k;
        st.cur_sum = v;
        st.mass = mass2;
        st.total = total2;
        proof {
            lemma_push_new(st0, *st, sv, p, lo, c);
        }
    }
    GO
}

/// Close the open run at the end of the range.
fn flush(st: &mut RunState, Ghost(sv): Ghost<StoresView>, Ghost(p): Ghost<Seq<u8>>, Ghost(lo): Ghost<int>, Ghost(hi): Ghost<int>)
    requires old(st).inv(sv, p, lo, hi), hi - lo <= old(st).cap,
    ensures final(st).done(sv, p, lo, hi) && final(st).cap == old(st).cap,
    no_unwind
{
    let ghost st0 = *st;
    if st.have {
        close_run(st);
        proof {
            let st1 = *st;
            let e = (st0.cur_sum as int, st0.cur_key as int);
            lemma_abs_push(st0.all@, e);
            assert forall|k: int| #[trigger] rs_sum(st1.all@, k) == rsum(sv, p, t_sum(sv, k), lo, hi) by {
                lemma_rs_push(st0.all@, e, k);
            }
            assert forall|k: int| #[trigger] rs_has(st1.all@, k) <==> rsum(sv, p, t_cnt(sv, k), lo, hi) > 0 by {
                lemma_rs_push(st0.all@, e, k);
                assert(st0.key_in(k) == (rsum(sv, p, t_cnt(sv, k), lo, hi) > 0));
            }
            if st1.sorted {
                let rs = st1.all@;
                assert forall|i: int, j: int| 0 <= i < j < rs.len() implies (#[trigger] rs[i]).1 < (#[trigger] rs[j]).1 by {
                    if j < st0.all@.len() {
                        assert(rs[i] == st0.all@[i] && rs[j] == st0.all@[j]);
                    } else {
                        assert(rs[i] == st0.all@[i]);
                    }
                }
            }
        }
    } else {
        proof {
            assert(st0.all@ =~= Seq::<(int, int)>::empty());
            assert forall|k: int| #[trigger] rs_sum(st0.all@, k) == rsum(sv, p, t_sum(sv, k), lo, hi) by {
                assert(st0.open_sum(k) == 0);
            }
            assert forall|k: int| #[trigger] rs_has(st0.all@, k) <==> rsum(sv, p, t_cnt(sv, k), lo, hi) > 0 by {
                assert(st0.key_in(k) == (rsum(sv, p, t_cnt(sv, k), lo, hi) > 0));
            }
        }
    }
}

// ------------------------------------------------------------------------------------------ one block

/// `sel[0..m)` lists, as offsets from `b0` and increasing, exactly the qualifying rows of `[b0, b1)`.
pub open spec fn sel_ok(sel: Seq<u32>, m: int, b0: int, b1: int, sv: StoresView, p: Seq<u8>) -> bool {
    &&& 0 <= m <= sel.len()
    &&& forall|j: int| 0 <= j < m ==> b0 <= b0 + #[trigger] sel[j] < b1 && qrow(sv, p, b0 + sel[j])
    &&& forall|i: int, j: int| 0 <= i < j < m ==> #[trigger] sel[i] < #[trigger] sel[j]
    &&& forall|c: int| b0 <= c < b1 && #[trigger] qrow(sv, p, c) ==> exists|j: int| 0 <= j < m && b0 + sel[j] == c
}

/// With the exact bitmap, a partsupp row qualifies exactly when its supplier key is in range and its bit is set.
pub proof fn lemma_qrow_exact(words: Seq<u64>, sv: StoresView, p: Seq<u8>, base: int, nbits: int, c: int)
    requires kbits_ok(words, base, nbits, sv, p), 0 <= c < ps_n(sv),
    ensures ({
        let s = ps_skeys(sv)[c] as int;
        qrow(sv, p, c) == (base <= s < base + nbits && bit_at(words, s - base))
    }),
{
    let s = ps_skeys(sv)[c] as int;
    if base <= s < base + nbits {
        assert(bit_at(words, s - base) == key_ok(sv, p, base + (s - base)));
    }
}

/// With the hashed filter, a qualifying row has its filter bit set, and it qualifies exactly when its supplier key
/// is listed.
pub proof fn lemma_qrow_hashed(words: Seq<u64>, shift: u64, fmix: bool, qkeys: Seq<i64>, qoffs: Seq<usize>, qlg: u64,
    sv: StoresView, p: Seq<u8>, c: int)
    requires hashed_ok(words, shift, fmix, qkeys, qoffs, qlg, sv, p), 0 <= c < ps_n(sv),
    ensures ({
        let s = ps_skeys(sv)[c];
        &&& qrow(sv, p, c) ==> bit_at(words, fslot(s, shift, fmix))
        &&& qrow(sv, p, c) == bucket_has(qkeys, qoffs, pslot(s, (64 - qlg) as u64), s as int)
    }),
{
    let s = ps_skeys(sv)[c];
    assert(key_ok(sv, p, s as int) == bucket_has(qkeys, qoffs, pslot(s, (64 - qlg) as u64), s as int));
    if qrow(sv, p, c) {
        assert(bit_at(words, fslot(s, shift, fmix)));
    }
}

/// With the hashed filter in either layout, a qualifying row has its filter bit set, and it qualifies exactly when
/// its supplier key is found.
pub proof fn lemma_qrow_probe(words: Seq<u64>, shift: u64, fmix: bool, qkeys: Seq<i64>, qoffs: Seq<usize>, qlg: u64,
    bsearch: bool, sv: StoresView, p: Seq<u8>, c: int)
    requires hprobe_ok(words, shift, fmix, qkeys, qoffs, qlg, bsearch, sv, p), 0 <= c < ps_n(sv),
    ensures ({
        let s = ps_skeys(sv)[c];
        &&& 1 <= shift < 64 && (0xFFFF_FFFF_FFFF_FFFFu64 >> shift) < 64 * words.len()
        &&& qrow(sv, p, c) ==> bit_at(words, fslot(s, shift, fmix))
        &&& bsearch ==> qrow(sv, p, c) == has_key(qkeys, s as int)
        &&& !bsearch ==> qrow(sv, p, c) == bucket_has(qkeys, qoffs, pslot(s, (64 - qlg) as u64), s as int)
    }),
{
    let s = ps_skeys(sv)[c];
    if bsearch {
        assert(key_ok(sv, p, s as int) == has_key(qkeys, s as int));
        if qrow(sv, p, c) {
            assert(bit_at(words, fslot(s, shift, fmix)));
        }
    } else {
        lemma_qrow_hashed(words, shift, fmix, qkeys, qoffs, qlg, sv, p, c);
    }
}

/// One more selected (or skipped) row keeps `sel_ok`.
proof fn lemma_sel_step(sel0: Seq<u32>, sel: Seq<u32>, m: int, keep: int, b0: int, c: int, sv: StoresView, p: Seq<u8>)
    requires
        sel_ok(sel0, m, b0, c, sv, p), 0 <= m <= c - b0, c - b0 < sel.len(), sel.len() == sel0.len(),
        keep == 0 || keep == 1, (keep == 1) == qrow(sv, p, c),
        sel[m] == (c - b0) as u32, c - b0 < 0x1_0000_0000,
        forall|j: int| 0 <= j < sel.len() && j != m ==> sel[j] == sel0[j],
    ensures sel_ok(sel, m + keep, b0, c + 1, sv, p),
{
    let m2 = m + keep;
    assert(sel[m] as int == c - b0);
    assert forall|j: int| 0 <= j < m2 implies b0 <= b0 + #[trigger] sel[j] < c + 1 && qrow(sv, p, b0 + sel[j]) by {
        if j < m { assert(sel[j] == sel0[j]); }
    }
    assert forall|i: int, j: int| 0 <= i < j < m2 implies #[trigger] sel[i] < #[trigger] sel[j] by {
        if j < m { assert(sel[i] == sel0[i] && sel[j] == sel0[j]); } else { assert(sel[i] == sel0[i]); }
    }
    assert forall|x: int| b0 <= x < c + 1 && #[trigger] qrow(sv, p, x) implies exists|j: int| 0 <= j < m2 && b0 + sel[j] == x by {
        if x < c {
            let j = choose|j: int| 0 <= j < m && b0 + sel0[j] == x;
            assert(sel[j] == sel0[j]);
        } else {
            assert(b0 + sel[m] == x);
        }
    }
}

/// The qualifying rows of `[b0, b1)` by the exact bitmap, branch-free: every row's offset is written, the count
/// advances by its flag. Its own function so that the loop's values stay in registers.
#[inline(never)]
fn select_exact(sk: &[i64], bw: &Vec<u64>, nbits: usize, base: i64, b0: usize, b1: usize,
    sel: &mut Vec<u32>, Ghost(sv): Ghost<StoresView>, Ghost(p): Ghost<Seq<u8>>) -> (m: usize)
    requires
        stores_wf(sv), sk@ == ps_skeys(sv),
        b0 <= b1 <= ps_n(sv), b1 - b0 <= BLK, old(sel)@.len() == BLK,
        kbits_ok(bw@, base as int, nbits as int, sv, p), nbits <= 0x4000_0000_0000_0000,
    ensures final(sel)@.len() == BLK, m <= b1 - b0, sel_ok(final(sel)@, m as int, b0 as int, b1 as int, sv, p),
    no_unwind
{
    let nb = nbits as u64;
    let mut m: usize = 0;
    let mut c = b0;
    proof {
        assert forall|x: int| b0 <= x < b0 && #[trigger] qrow(sv, p, x) implies exists|j: int| 0 <= j < 0 && b0 + sel@[j] == x by {}
    }
    while c < b1
        invariant
            stores_wf(sv), sk@ == ps_skeys(sv),
            b0 <= c <= b1 <= ps_n(sv), b1 - b0 <= BLK, sel@.len() == BLK,
            kbits_ok(bw@, base as int, nbits as int, sv, p), nbits <= 0x4000_0000_0000_0000,
            nb == nbits as u64,
            m <= c - b0,
            sel_ok(sel@, m as int, b0 as int, c as int, sv, p),
        decreases b1 - c,
    {
        let s = sk[c];
        // the offset `s - base` in 64 bits: exact when `s >= base` (the difference is below 2^64)
        let ge = s >= base;
        let d: u64 = (s as i128 - base as i128) as u64;
        let lt = d < nb;
        let inr = ge && lt;
        let o2: usize = if inr { d as usize } else { 0 };
        proof {
            if ge {
                assert(d as int == s as int - base as int);
            }
            assert(o2 / 64 < bw@.len()) by (nonlinear_arith) requires o2 < nbits || o2 == 0, 64 * bw@.len() >= nbits, bw@.len() >= 1;
            lemma_qrow_exact(bw@, sv, p, base as int, nbits as int, c as int);
        }
        let w = bw[o2 / 64];
        let sh: u64 = (o2 % 64) as u64;
        let bitv: u64 = (w >> sh) & 1u64;
        let flag: u64 = if inr { 1u64 } else { 0u64 };
        let keep: usize = (bitv & flag) as usize;
        let ghost sel0 = sel@;
        sel[m] = (c - b0) as u32;
        proof {
            assert(bitv <= 1u64) by (bit_vector) requires bitv == (w >> sh) & 1u64;
            assert(bitv & flag == if flag == 1u64 { bitv } else { 0u64 }) by (bit_vector)
                requires bitv <= 1u64, flag == 0u64 || flag == 1u64;
            assert(keep == 1 <==> qrow(sv, p, c as int)) by {
                if inr {
                    assert(o2 as int == s - base);
                    assert(bit_at(bw@, o2 as int) == (bitv == 1u64));
                }
            }
            lemma_sel_step(sel0, sel@, m as int, keep as int, b0 as int, c as int, sv, p);
        }
        m = m + keep;
        c = c + 1;
    }
    m
}

/// `sel[0..m)` lists, as offsets from `b0` and increasing, rows of `[b0, b1)` among which are all its qualifying
/// rows (the candidates of the hashed filter).
pub open spec fn cand_ok(sel: Seq<u32>, m: int, b0: int, b1: int, sv: StoresView, p: Seq<u8>) -> bool {
    &&& 0 <= m <= sel.len()
    &&& forall|j: int| 0 <= j < m ==> b0 <= b0 + #[trigger] sel[j] < b1
    &&& forall|i: int, j: int| 0 <= i < j < m ==> #[trigger] sel[i] < #[trigger] sel[j]
    &&& forall|c: int| b0 <= c < b1 && #[trigger] qrow(sv, p, c) ==> exists|j: int| 0 <= j < m && b0 + sel[j] == c
}

/// The filter bitmap has the slot of every qualifying supplier key set.
pub open spec fn filter_ok(words: Seq<u64>, shift: u64, fmix: bool, sv: StoresView, p: Seq<u8>) -> bool {
    &&& 1 <= shift < 64 && (0xFFFF_FFFF_FFFF_FFFFu64 >> shift) < 64 * words.len()
    &&& forall|s: i64| #[trigger] key_ok(sv, p, s as int) ==> bit_at(words, fslot(s, shift, fmix))
}

/// Either layout of the hashed probe has a filter.
pub proof fn lemma_filter_ok(words: Seq<u64>, shift: u64, fmix: bool, qkeys: Seq<i64>, qoffs: Seq<usize>, qlg: u64,
    bsearch: bool, sv: StoresView, p: Seq<u8>)
    requires hprobe_ok(words, shift, fmix, qkeys, qoffs, qlg, bsearch, sv, p),
    ensures filter_ok(words, shift, fmix, sv, p),
{
}

/// The candidates of `[b0, b1)`: the rows whose filter bit is set (branch-free: every row's offset is written, the
/// count advances by its bit). Its own function so that the loop's values stay in registers.
#[inline(never)]
fn filter_cands(sk: &[i64], bw: &Vec<u64>, shift: u64, b0: usize, b1: usize, sel: &mut Vec<u32>,
    Ghost(sv): Ghost<StoresView>, Ghost(p): Ghost<Seq<u8>>) -> (m0: usize)
    requires
        stores_wf(sv), sk@ == ps_skeys(sv),
        b0 <= b1 <= ps_n(sv), b1 - b0 <= BLK, old(sel)@.len() == BLK,
        filter_ok(bw@, shift, false, sv, p),
    ensures final(sel)@.len() == BLK, m0 <= b1 - b0, cand_ok(final(sel)@, m0 as int, b0 as int, b1 as int, sv, p),
    no_unwind
{
    let bwl = bw.len();
    let mut m0: usize = 0;
    let mut c = b0;
    while c < b1
        invariant
            bwl == bw@.len(),
            stores_wf(sv), sk@ == ps_skeys(sv),
            b0 <= c <= b1 <= ps_n(sv), b1 - b0 <= BLK, sel@.len() == BLK,
            filter_ok(bw@, shift, false, sv, p),
            m0 <= c - b0,
            cand_ok(sel@, m0 as int, b0 as int, c as int, sv, p),
        decreases b1 - c,
    {
        let ghost sel0 = sel@;
        sel[m0] = (c - b0) as u32;
        let s = sk[c];
        let h = hash_slot(s, shift);
        proof {
            lemma_slot_in(s, shift, bw@.len() as int);
            assert((h / 64) < bw@.len()) by (nonlinear_arith) requires h < 64 * bw@.len();
            if qrow(sv, p, c as int) {
                assert(key_ok(sv, p, s as int));
            }
        }
        let w = bw[(h / 64) as usize];
        let bitv: u64 = (w >> (h % 64)) & 1u64;
        proof {
            let hi = h as int;
            assert(((h / 64) as usize) as int == hi / 64);
            assert(w == bw@[hi / 64]);
            assert((hi % 64) as u64 == h % 64);
            assert(bitv <= 1u64) by (bit_vector) requires bitv == (w >> (h % 64)) & 1u64;
            assert(bit_at(bw@, h as int) == (bitv == 1u64));
            lemma_cand_step(sel0, sel@, m0 as int, bitv as int, b0 as int, c as int, sv, p);
        }
        m0 = m0 + bitv as usize;
        c = c + 1;
    }
    m0
}

/// `filter_cands` with the premixed filter hash (`pslot`).
#[inline(never)]
fn filter_cands_mixed(sk: &[i64], bw: &Vec<u64>, shift: u64, b0: usize, b1: usize, sel: &mut Vec<u32>,
    Ghost(sv): Ghost<StoresView>, Ghost(p): Ghost<Seq<u8>>) -> (m0: usize)
    requires
        stores_wf(sv), sk@ == ps_skeys(sv),
        b0 <= b1 <= ps_n(sv), b1 - b0 <= BLK, old(sel)@.len() == BLK,
        filter_ok(bw@, shift, true, sv, p),
    ensures final(sel)@.len() == BLK, m0 <= b1 - b0, cand_ok(final(sel)@, m0 as int, b0 as int, b1 as int, sv, p),
    no_unwind
{
    let bwl = bw.len();
    let mut m0: usize = 0;
    let mut c = b0;
    while c < b1
        invariant
            bwl == bw@.len(),
            stores_wf(sv), sk@ == ps_skeys(sv),
            b0 <= c <= b1 <= ps_n(sv), b1 - b0 <= BLK, sel@.len() == BLK,
            filter_ok(bw@, shift, true, sv, p),
            m0 <= c - b0,
            cand_ok(sel@, m0 as int, b0 as int, c as int, sv, p),
        decreases b1 - c,
    {
        let ghost sel0 = sel@;
        sel[m0] = (c - b0) as u32;
        let s = sk[c];
        let h = hash_pslot(s, shift);
        proof {
            lemma_slot_in(s, shift, bw@.len() as int);
            assert((h / 64) < bw@.len()) by (nonlinear_arith) requires h < 64 * bw@.len();
            if qrow(sv, p, c as int) {
                assert(key_ok(sv, p, s as int));
            }
        }
        let w = bw[(h / 64) as usize];
        let bitv: u64 = (w >> (h % 64)) & 1u64;
        proof {
            let hi = h as int;
            assert(((h / 64) as usize) as int == hi / 64);
            assert(w == bw@[hi / 64]);
            assert((hi % 64) as u64 == h % 64);
            assert(bitv <= 1u64) by (bit_vector) requires bitv == (w >> (h % 64)) & 1u64;
            assert(bit_at(bw@, h as int) == (bitv == 1u64));
            lemma_cand_step(sel0, sel@, m0 as int, bitv as int, b0 as int, c as int, sv, p);
        }
        m0 = m0 + bitv as usize;
        c = c + 1;
    }
    m0
}

/// The qualifying rows of `[b0, b1)` by the hashed filter, in two passes: the rows whose filter bit is set
/// (branch-free), then each of them confirmed by the bucket index of the qualifying keys (independent lookups,
/// whose cache misses overlap).
#[inline(never)]
fn select_hashed(sk: &[i64], bw: &Vec<u64>, shift: u64, fmix: bool, qk: &Vec<i64>, qoffs: &Vec<usize>, qlg: u64, bsearch: bool,
    nq: usize, b0: usize, b1: usize, sel: &mut Vec<u32>, Ghost(sv): Ghost<StoresView>, Ghost(p): Ghost<Seq<u8>>) -> (m: usize)
    requires
        stores_wf(sv), sk@ == ps_skeys(sv),
        b0 <= b1 <= ps_n(sv), b1 - b0 <= BLK, old(sel)@.len() == BLK,
        hprobe_ok(bw@, shift, fmix, qk@, qoffs@, qlg, bsearch, sv, p), nq == qk@.len(),
    ensures final(sel)@.len() == BLK, m <= b1 - b0, sel_ok(final(sel)@, m as int, b0 as int, b1 as int, sv, p),
    no_unwind
{
    // candidates: the filter bit is set
    proof {
        lemma_filter_ok(bw@, shift, fmix, qk@, qoffs@, qlg, bsearch, sv, p);
    }
    let m0 = if fmix {
        filter_cands_mixed(sk, bw, shift, b0, b1, sel, Ghost(sv), Ghost(p))
    } else {
        filter_cands(sk, bw, shift, b0, b1, sel, Ghost(sv), Ghost(p))
    };
    // confirmed candidates (written over the candidates already read)
    let ghost cand = sel@;
    let mut m: usize = 0;
    let mut j: usize = 0;
    proof {
        assert forall|r: int| b0 <= r < b1 && #[trigger] qrow(sv, p, r) && (exists|x: int| 0 <= x < 0 && b0 + cand[x] == r)
            implies exists|y: int| 0 <= y < 0 && b0 + sel@[y] == r by {}
    }
    while j < m0
        invariant
            stores_wf(sv), sk@ == ps_skeys(sv),
            b0 <= b1 <= ps_n(sv), b1 - b0 <= BLK, sel@.len() == BLK, cand.len() == BLK,
            hprobe_ok(bw@, shift, fmix, qk@, qoffs@, qlg, bsearch, sv, p), nq == qk@.len(),
            m <= j <= m0, m0 <= b1 - b0,
            cand_ok(cand, m0 as int, b0 as int, b1 as int, sv, p),
            forall|x: int| j <= x < m0 ==> #[trigger] sel@[x] == cand[x],
            forall|y: int| 0 <= y < m ==> exists|x: int| 0 <= x < j && #[trigger] sel@[y] == cand[x],
            forall|y: int| 0 <= y < m ==> qrow(sv, p, b0 + #[trigger] sel@[y]),
            forall|y1: int, y2: int| 0 <= y1 < y2 < m ==> #[trigger] sel@[y1] < #[trigger] sel@[y2],
            forall|r: int| b0 <= r < b1 && #[trigger] qrow(sv, p, r) && (exists|x: int| 0 <= x < j && b0 + cand[x] == r)
                ==> exists|y: int| 0 <= y < m && b0 + sel@[y] == r,
        decreases m0 - j,
    {
        let o = sel[j];
        proof {
            assert(o == cand[j as int]);
            assert(b0 <= b0 + cand[j as int] < b1);
        }
        let s = sk[b0 + o as usize];
        let found = if bsearch { kset_has(qk, nq, s) } else { bucket_find(qk, qoffs, qlg, s) };
        let keep: usize = if found { 1 } else { 0 };
        let ghost sel1 = sel@;
        sel[m] = o;
        proof {
            lemma_qrow_probe(bw@, shift, fmix, qk@, qoffs@, qlg, bsearch, sv, p, b0 + o as int);
            assert((keep == 1) == qrow(sv, p, b0 + o as int));
            let m2 = m + keep;
            assert forall|x: int| j + 1 <= x < m0 implies #[trigger] sel@[x] == cand[x] by {
                assert(sel@[x] == sel1[x]);
            }
            assert forall|y: int| 0 <= y < m2 implies exists|x: int| 0 <= x < j + 1 && #[trigger] sel@[y] == cand[x] by {
                if y < m {
                    assert(sel@[y] == sel1[y]);
                    let x = choose|x: int| 0 <= x < j && #[trigger] sel1[y] == cand[x];
                    assert(sel@[y] == cand[x]);
                } else {
                    assert(sel@[y] == cand[j as int]);
                }
            }
            assert forall|y: int| 0 <= y < m2 implies qrow(sv, p, b0 + #[trigger] sel@[y]) by {
                if y < m { assert(sel@[y] == sel1[y]); }
            }
            assert forall|y1: int, y2: int| 0 <= y1 < y2 < m2 implies #[trigger] sel@[y1] < #[trigger] sel@[y2] by {
                assert(sel@[y1] == sel1[y1]);
                if y2 < m {
                    assert(sel@[y2] == sel1[y2]);
                } else {
                    let x = choose|x: int| 0 <= x < j && #[trigger] sel1[y1] == cand[x];
                    assert(cand[x] < cand[j as int]);
                }
            }
            assert forall|r: int| b0 <= r < b1 && #[trigger] qrow(sv, p, r) && (exists|x: int| 0 <= x < j + 1 && b0 + cand[x] == r)
                implies exists|y: int| 0 <= y < m2 && b0 + sel@[y] == r by {
                let x = choose|x: int| 0 <= x < j + 1 && b0 + cand[x] == r;
                if x < j {
                    let y = choose|y: int| 0 <= y < m && b0 + sel1[y] == r;
                    assert(sel@[y] == sel1[y]);
                } else {
                    assert(b0 + sel@[m as int] == r);
                }
            }
        }
        m = m + keep;
        j = j + 1;
    }
    proof {
        assert forall|r: int| b0 <= r < b1 && #[trigger] qrow(sv, p, r) implies exists|y: int| 0 <= y < m && b0 + sel@[y] == r by {
            let x = choose|x: int| 0 <= x < m0 && b0 + cand[x] == r;
        }
        assert forall|y: int| 0 <= y < m implies b0 <= b0 + #[trigger] sel@[y] < b1 && qrow(sv, p, b0 + sel@[y]) by {
            let x = choose|x: int| 0 <= x < m0 && #[trigger] sel@[y] == cand[x];
        }
    }
    m
}

/// One more row in (or out of) the candidates keeps `cand_ok`.
proof fn lemma_cand_step(sel0: Seq<u32>, sel: Seq<u32>, m: int, keep: int, b0: int, c: int, sv: StoresView, p: Seq<u8>)
    requires
        cand_ok(sel0, m, b0, c, sv, p), 0 <= m <= c - b0, c - b0 < sel.len(), sel.len() == sel0.len(),
        keep == 0 || keep == 1, qrow(sv, p, c) ==> keep == 1,
        sel[m] == (c - b0) as u32, c - b0 < 0x1_0000_0000,
        forall|j: int| 0 <= j < sel.len() && j != m ==> sel[j] == sel0[j],
    ensures cand_ok(sel, m + keep, b0, c + 1, sv, p),
{
    let m2 = m + keep;
    assert(sel[m] as int == c - b0);
    assert forall|j: int| 0 <= j < m2 implies b0 <= b0 + #[trigger] sel[j] < c + 1 by {
        if j < m { assert(sel[j] == sel0[j]); }
    }
    assert forall|i: int, j: int| 0 <= i < j < m2 implies #[trigger] sel[i] < #[trigger] sel[j] by {
        if j < m { assert(sel[i] == sel0[i] && sel[j] == sel0[j]); } else { assert(sel[i] == sel0[i]); }
    }
    assert forall|x: int| b0 <= x < c + 1 && #[trigger] qrow(sv, p, x) implies exists|j: int| 0 <= j < m2 && b0 + sel[j] == x by {
        if x < c {
            let j = choose|j: int| 0 <= j < m && b0 + sel0[j] == x;
            assert(sel[j] == sel0[j]);
        } else {
            assert(b0 + sel[m] == x);
        }
    }
}

/// `gk[j]`, `gv[j]` are the part key and value of selected row `j`.
pub open spec fn gathered(gk: Seq<i64>, gv: Seq<i128>, sel: Seq<u32>, m: int, b0: int, sv: StoresView) -> bool {
    forall|j: int| 0 <= j < m ==> #[trigger] gk[j] == ps_pkeys(sv)[b0 + sel[j]] && gv[j] == val(sv, b0 + sel[j])
}

/// Selected row `j`'s gathered key and value.
proof fn lemma_gathered_at(gk: Seq<i64>, gv: Seq<i128>, sel: Seq<u32>, m: int, b0: int, sv: StoresView, j: int)
    requires gathered(gk, gv, sel, m, b0, sv), 0 <= j < m,
    ensures gk[j] == ps_pkeys(sv)[b0 + sel[j]], gv[j] == val(sv, b0 + sel[j]),
{
    let c = b0 + sel[j];
    assert(gk[j] == ps_pkeys(sv)[c] && gv[j] == val(sv, c));
}

/// The part key and value of the selected rows.
fn gather_block(pk: &'static [i64], aq: &'static [i64], cost: &'static [i128], sel: &Vec<u32>, m: usize, b0: usize,
    b1: usize, gk: &mut Vec<i64>, gv: &mut Vec<i128>, Ghost(sv): Ghost<StoresView>, Ghost(p): Ghost<Seq<u8>>)
    requires
        stores_wf(sv), bounds_ok(sv),
        pk@ == ps_pkeys(sv), aq@ == ps_aqs(sv), cost@ == ps_costs(sv),
        b0 <= b1 <= ps_n(sv), m <= BLK, sel@.len() == BLK,
        sel_ok(sel@, m as int, b0 as int, b1 as int, sv, p),
        old(gk)@.len() == BLK, old(gv)@.len() == BLK,
    ensures
        final(gk)@.len() == BLK, final(gv)@.len() == BLK,
        gathered(final(gk)@, final(gv)@, sel@, m as int, b0 as int, sv),
    no_unwind
{
    let mut j: usize = 0;
    while j < m
        invariant
            stores_wf(sv), bounds_ok(sv),
            pk@ == ps_pkeys(sv), aq@ == ps_aqs(sv), cost@ == ps_costs(sv),
            b0 <= b1 <= ps_n(sv), m <= BLK, sel@.len() == BLK, j <= m,
            sel_ok(sel@, m as int, b0 as int, b1 as int, sv, p),
            gk@.len() == BLK, gv@.len() == BLK,
            forall|i: int| 0 <= i < j ==> #[trigger] gk@[i] == ps_pkeys(sv)[b0 + sel@[i]] && gv@[i] == val(sv, b0 + sel@[i]),
        decreases m - j,
    {
        let c = b0 + sel[j] as usize;
        proof {
            assert(b0 <= b0 + sel@[j as int] < b1);
            assert(-cost_bound() < ps_costs(sv)[c as int] < cost_bound());
            lemma_product_bound(ps_costs(sv)[c as int] as int, ps_aqs(sv)[c as int] as int);
        }
        gk[j] = pk[c];
        gv[j] = cost[c] * (aq[c] as i128);
        j = j + 1;
    }
}

// ------------------------------------------------------------------------------------------ the task

/// The scan of rows `[lo, hi)`.
pub struct ScanTask {
    pub pk: &'static [i64],
    pub sk: &'static [i64],
    pub aq: &'static [i64],
    pub cost: &'static [i128],
    pub lo: usize,
    pub hi: usize,
    pub probe: Probe,
    pub sv: Ghost<StoresView>,
    pub p: Ghost<Seq<u8>>,
}

/// The finished scan: the range's runs in row order (strictly increasing keys when `sorted`), the keys of the
/// first and the last run, the range's total and absolute mass.
pub struct ScanOut {
    pub list: Sorted,
    pub status: u8,
    pub sorted: bool,
    pub first_key: i64,
    pub last_key: i64,
    pub total: i128,
    pub mass: i128,
}

/// What a done scan of `[lo, hi)` establishes.
pub open spec fn out_done(sv: StoresView, p: Seq<u8>, lo: int, hi: int, out: ScanOut) -> bool {
    let l = out.list.view();
    &&& out.list.wf()
    &&& runs_ok(sv, p, lo, hi, l)
    &&& out.sorted ==> strict(l)
    &&& l.len() > 0 ==> out.first_key == l[0].1 && out.last_key == l[l.len() - 1].1
    &&& rs_abs(l) <= out.mass
    &&& l.len() <= hi - lo
    &&& out.total == rsum(sv, p, t_val(sv), lo, hi)
    &&& out.mass == rsum(sv, p, t_absv(sv), lo, hi)
}

/// What the scan of `[lo, hi)` establishes.
#[verifier::opaque]
pub open spec fn scan_post(sv: StoresView, p: Seq<u8>, lo: int, hi: int, out: ScanOut) -> bool {
    &&& out.status <= OVER
    &&& out.status == GO ==> out_done(sv, p, lo, hi, out)
    &&& out.status == OVER ==> rsum(sv, p, t_absv(sv), lo, hi) > imax()
}

impl ScanTask {
    pub open spec fn ready(&self) -> bool {
        let sv = self.sv@;
        let p = self.p@;
        &&& stores_wf(sv) && bounds_ok(sv)
        &&& self.pk@ == ps_pkeys(sv) && self.sk@ == ps_skeys(sv) && self.aq@ == ps_aqs(sv) && self.cost@ == ps_costs(sv)
        &&& self.lo <= self.hi <= ps_n(sv)
        &&& probe_ok(self.probe, sv, p)
    }
}

/// The output of a stopped scan (no list).
fn stopped(st: RunState, status: u8) -> (out: ScanOut)
    ensures out.status == status,
    no_unwind
{
    let RunState { keys, sums, cap: _, used: _, have: _, cur_key: _, cur_sum: _, sorted: _, total, mass, all: _ } = st;
    ScanOut { list: Sorted { v: sums, k: keys, n: 0 }, status, sorted: false, first_key: 0, last_key: 0, total, mass }
}

impl WorkerTask for ScanTask {
    type Output = ScanOut;

    open spec fn pre(&self) -> bool {
        self.ready()
    }

    open spec fn post(&self, out: ScanOut) -> bool {
        scan_post(self.sv@, self.p@, self.lo as int, self.hi as int, out)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: ScanOut) {
        let ghost task = self;
        let ScanTask { pk, sk, aq, cost, lo, hi, probe, sv, p } = self;
        let ghost sv = sv@;
        let ghost p = p@;
        // the task's buffers: the run lists (one slot per row, at least `BIG`), and the block buffers
        let rows = hi - lo;
        let mut st = new_state(if rows >= BIG { rows } else { BIG });
        let mut sel: Vec<u32> = vec![0u32; BLK];
        let mut gk: Vec<i64> = vec![0i64; BLK];
        let mut gv: Vec<i128> = vec![0i128; BLK];
        let hashed = probe.hashed;
        let bw: &Vec<u64> = &*probe.words;
        let qk: &Vec<i64> = &*probe.qkeys;
        let qoffs: &Vec<usize> = &*probe.qoffs;
        let qlg = probe.qlg;
        let nbits = probe.nbits;
        let base = probe.base;
        let shift = probe.shift;
        let bsearch = probe.bsearch;
        let fmix = probe.fmix;
        let nq = qk.len();
        proof {
            lemma_new_inv(st, sv, p, lo as int);
        }
        let mut b0 = lo;
        while b0 < hi
            invariant
                stores_wf(sv), bounds_ok(sv),
                pk@ == ps_pkeys(sv), sk@ == ps_skeys(sv), aq@ == ps_aqs(sv), cost@ == ps_costs(sv),
                lo <= b0 <= hi <= ps_n(sv),
                !hashed ==> kbits_ok(bw@, base as int, nbits as int, sv, p) && nbits <= 0x4000_0000_0000_0000,
                hashed ==> hprobe_ok(bw@, shift, fmix, qk@, qoffs@, qlg, bsearch, sv, p), nq == qk@.len(),
                sel@.len() == BLK, gk@.len() == BLK, gv@.len() == BLK,
                st.inv(sv, p, lo as int, b0 as int), st.cap >= hi - lo,
                task.sv@ == sv && task.p@ == p && task.lo == lo && task.hi == hi && task == self,
            decreases hi - b0,
        {
            let b1 = if hi - b0 > BLK { b0 + BLK } else { hi };
            let m = if hashed {
                select_hashed(sk, bw, shift, fmix, qk, qoffs, qlg, bsearch, nq, b0, b1, &mut sel, Ghost(sv), Ghost(p))
            } else {
                select_exact(sk, bw, nbits, base, b0, b1, &mut sel, Ghost(sv), Ghost(p))
            };
            gather_block(pk, aq, cost, &sel, m, b0, b1, &mut gk, &mut gv, Ghost(sv), Ghost(p));
            let mut j: usize = 0;
            let ghost mut pos: int = b0 as int;
            while j < m
                invariant
                    stores_wf(sv), bounds_ok(sv),
                    lo <= b0 <= b1 <= hi <= ps_n(sv), m <= BLK, j <= m,
                    sel@.len() == BLK, gk@.len() == BLK, gv@.len() == BLK,
                    sel_ok(sel@, m as int, b0 as int, b1 as int, sv, p),
                    gathered(gk@, gv@, sel@, m as int, b0 as int, sv),
                    pos == if j == 0 { b0 as int } else { b0 + sel@[j - 1] + 1 },
                    b0 <= pos <= b1,
                    st.inv(sv, p, lo as int, pos), st.cap >= hi - lo,
                    task.sv@ == sv && task.p@ == p && task.lo == lo && task.hi == hi && task == self,
                decreases m - j,
            {
                let ghost c = b0 + sel@[j as int];
                proof {
                    assert forall|x: int| pos <= x < c implies !#[trigger] qrow(sv, p, x) by {
                        if qrow(sv, p, x) {
                            let i = choose|i: int| 0 <= i < m && b0 + sel@[i] == x;
                            if i < j {
                                if i < j - 1 { assert(sel@[i] < sel@[j - 1]); }
                            } else if i > j {
                                assert(sel@[j as int] < sel@[i]);
                            }
                        }
                    }
                    if j > 0 { assert(sel@[j - 1] < sel@[j as int]); }
                    lemma_val_bound_pub(sv, c);
                    lemma_gathered_at(gk@, gv@, sel@, m as int, b0 as int, sv, j as int);
                }
                let r = push_row(&mut st, gk[j], gv[j], Ghost(sv), Ghost(p), Ghost(lo as int), Ghost(pos), Ghost(c));
                if r != GO {
                    proof {
                        assert forall|x: int| c + 1 <= x < hi implies #[trigger] (t_absv(sv))(x) >= 0 by {}
                        lemma_rsum_mono(sv, p, t_absv(sv), lo as int, c + 1, hi as int);
                    }
                    let out = stopped(st, r);
                    proof {
                        reveal(scan_post);
                    }
                    return out;
                }
                proof { pos = c + 1; }
                j = j + 1;
            }
            proof {
                assert forall|x: int| pos <= x < b1 implies !#[trigger] qrow(sv, p, x) by {
                    if qrow(sv, p, x) {
                        let i = choose|i: int| 0 <= i < m && b0 + sel@[i] == x;
                        if i < m - 1 { assert(sel@[i] < sel@[m - 1]); }
                    }
                }
                lemma_inv_skip(st, sv, p, lo as int, pos, b1 as int);
            }
            b0 = b1;
        }
        flush(&mut st, Ghost(sv), Ghost(p), Ghost(lo as int), Ghost(hi as int));
        let ghost all = st.all@;
        let first_key = if st.used > 0 { st.keys[0] } else { 0 };
        let last_key = if st.used > 0 { st.keys[st.used - 1] } else { 0 };
        let RunState { keys, sums, cap: _, used, have: _, cur_key: _, cur_sum: _, sorted, total, mass, all: _ } = st;
        let out = ScanOut { list: Sorted { v: sums, k: keys, n: used }, status: GO, sorted, first_key, last_key, total,
            mass };
        proof {
            let l = out.list.view();
            assert(l == all);
            if l.len() > 0 {
                assert(l[0].1 == first_key && l[l.len() - 1].1 == last_key);
            }
            reveal(scan_post);
        }
        out
    }
}

/// The facts of `scan_post`.
pub proof fn lemma_scan_post(sv: StoresView, p: Seq<u8>, lo: int, hi: int, out: ScanOut)
    requires scan_post(sv, p, lo, hi, out),
    ensures
        out.status <= OVER,
        out.status == GO ==> out_done(sv, p, lo, hi, out),
        out.status == OVER ==> rsum(sv, p, t_absv(sv), lo, hi) > imax(),
{
    reveal(scan_post);
}

/// `|val| < 2^113` (re-exported for the scan's row step).
pub proof fn lemma_val_bound_pub(sv: StoresView, c: int)
    requires stores_wf(sv), bounds_ok(sv), 0 <= c < ps_n(sv),
    ensures -vbound() < val(sv, c) < vbound(),
{
    crate::agent::sem::lemma_val_bound(sv, c);
}

} // verus!
