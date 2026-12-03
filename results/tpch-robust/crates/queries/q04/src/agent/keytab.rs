//! The hash path of Q4: which window orders have a late `lineitem` row, for `lineitem` in any row order.
//!
//! The window keys are split into `pn(pbits)` partitions by the top `pbits` bits of `khash`. Each partition has a
//! small table (`KeyTab`): slots of keys with a `used` flag, probed linearly with wrap-around (`mask`) from the home
//! slot `khash & mask`, at most `keys.len()` slots (`kslot`), and a filter bitmap with the bit of every stored key set
//! (`kt_wf`). Phases (each a `fork_join`):
//! 1. `PartTask` (an `orders` row range): its window rows in order, the partition of each, and the window keys of
//!    each partition in order (`pout_ok`);
//! 2. `BuildTask` (a partition): its table and filter;
//! 3. `ScatTask` (a `lineitem` row range): the keys of its late rows that pass the filter of their partition, by
//!    partition (a key is taken once per run of equal keys; `scat_ok`);
//! 4. `MarkTask` (a partition): `flags[s]` for the slots of the scattered keys, then for each window key of each
//!    `PartTask` whether it has a late row (`mark_ok`).
//! Correctness needs no property of the probing: `kslot` is one deterministic function of the table and the key, so
//! the slot that a scattered key marks is the slot that the same window key reads; a window key without a slot makes
//! the task report `ok == false`.
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::WorkerTask;
use crate::agent::cols::*;
use crate::agent::lists::*;
use crate::agent::jtask::lemma_kpart_bound;
use crate::agent::task::{BATCH, batch_window};

verus! {

/// No slot.
pub const NO_SLOT: usize = usize::MAX;

pub struct KeyTab {
    pub keys: Vec<i64>,
    pub used: Vec<bool>,
    pub mask: u64,
    pub filt: Vec<u64>,
    pub fmask: u64,
}

/// The hash of a key: a multiplicative mix.
pub open spec fn khash(k: i64) -> u64 {
    let m = (((k as u64) as int * 0x9E37_79B9_7F4A_7C15) % 0x1_0000_0000_0000_0000) as u64;
    m ^ (m >> 29u64)
}

/// The number of partitions.
pub open spec fn pn(pbits: u64) -> int {
    (1u64 << pbits) as int
}

/// The partition of a hash: its top `pbits` bits.
pub open spec fn kpart(h: u64, pbits: u64) -> int {
    if pbits == 0 { 0 } else { (h >> ((64 - pbits) as u64)) as int }
}

/// Row `x` of `lineitem` is late.
pub open spec fn late(l: LCols, x: int) -> bool {
    l.cm@[x] < l.rc@[x]
}

/// The filter bit of hash `h` (true outside the bitmap).
pub open spec fn fbit(filt: Seq<u64>, fmask: u64, h: u64) -> bool {
    let b = ((h >> 20u64) & fmask) as usize;
    let w = (b / 64) as int;
    w < filt.len() ==> ((filt[w] >> ((b % 64) as u64)) & 1u64) == 1u64
}

/// Every stored key passes the filter.
pub open spec fn kt_wf(t: KeyTab) -> bool {
    &&& t.used@.len() == t.keys@.len()
    &&& forall|s: int| 0 <= s < t.keys@.len() && #[trigger] t.used@[s] ==> fbit(t.filt@, t.fmask, khash(t.keys@[s]))
}

/// The slot after `s`.
pub open spec fn knext(t: KeyTab, s: int) -> int {
    ((((s + 1) as u64) & t.mask) as usize) as int
}

/// The probe for `k` from slot `s` with `c` slots seen: the first used slot holding `k` before a free slot, or -1.
pub open spec fn kfind(t: KeyTab, k: i64, s: int, c: int) -> int
    decreases t.keys@.len() - c,
{
    if c >= t.keys@.len() || s < 0 || s >= t.keys@.len() || s >= t.used@.len() || !t.used@[s] {
        -1
    } else if t.keys@[s] == k {
        s
    } else {
        kfind(t, k, knext(t, s), c + 1)
    }
}

/// The slot of key `k` in `t`, or -1.
pub open spec fn kslot(t: KeyTab, k: i64) -> int {
    if t.keys@.len() == 0 || t.used@.len() != t.keys@.len() {
        -1
    } else {
        kfind(t, k, ((khash(k) & t.mask) as usize) as int, 0)
    }
}

/// A found slot holds the key.
pub proof fn lemma_kfind(t: KeyTab, k: i64, s: int, c: int)
    ensures
        kfind(t, k, s, c) == -1 || {
            let r = kfind(t, k, s, c);
            &&& 0 <= r < t.keys@.len()
            &&& r < t.used@.len()
            &&& t.used@[r]
            &&& t.keys@[r] == k
        },
    decreases t.keys@.len() - c,
{
    if !(c >= t.keys@.len() || s < 0 || s >= t.keys@.len() || s >= t.used@.len() || !t.used@[s]) && t.keys@[s] != k {
        lemma_kfind(t, k, knext(t, s), c + 1);
    }
}

/// A key with a slot is stored there and passes the filter.
pub proof fn lemma_kslot(t: KeyTab, k: i64)
    requires kt_wf(t),
    ensures
        kslot(t, k) == -1 || {
            let r = kslot(t, k);
            &&& 0 <= r < t.keys@.len()
            &&& t.keys@[r] == k
            &&& fbit(t.filt@, t.fmask, khash(k))
        },
{
    if t.keys@.len() > 0 && t.used@.len() == t.keys@.len() {
        lemma_kfind(t, k, ((khash(k) & t.mask) as usize) as int, 0);
        let r = kslot(t, k);
        if r != -1 {
            assert(t.used@[r]);
        }
    }
}

/// `khash(k)`.
#[inline(always)]
pub fn key_hash(k: i64) -> (h: u64)
    ensures h == khash(k),
    no_unwind
{
    let x = (k as u64) as u128;
    assert(x * 0x9E37_79B9_7F4A_7C15 <= 0xFFFF_FFFF_FFFF_FFFFu128 * 0x9E37_79B9_7F4A_7C15) by (nonlinear_arith)
        requires x <= 0xFFFF_FFFF_FFFF_FFFFu128;
    let m = ((x * 0x9E37_79B9_7F4A_7C15u128) % 0x1_0000_0000_0000_0000u128) as u64;
    m ^ (m >> 29)
}

/// The number of partitions, `pn(pbits)`.
pub fn part_count(pbits: u64) -> (n: usize)
    requires pbits <= 16,
    ensures n as int == pn(pbits), 1 <= n <= 65536,
    no_unwind
{
    let x: u64 = 1u64 << pbits;
    assert(1 <= x <= 65536) by (bit_vector)
        requires x == 1u64 << pbits, pbits <= 16;
    x as usize
}

/// The partition of a hash, `kpart(h, pbits) < pn(pbits)`.
#[inline(always)]
pub fn part_of(h: u64, pbits: u64) -> (p: usize)
    requires pbits <= 16,
    ensures p as int == kpart(h, pbits), (p as int) < pn(pbits),
    no_unwind
{
    if pbits == 0 {
        assert(1u64 << 0u64 == 1) by (bit_vector);
        0
    } else {
        let sh: u64 = 64 - pbits;
        let x = h >> sh;
        assert(x < (1u64 << pbits)) by (bit_vector)
            requires x == h >> sh, sh == 64 - pbits, 1 <= pbits <= 16;
        assert((1u64 << pbits) <= 65536) by (bit_vector)
            requires 1 <= pbits <= 16;
        x as usize
    }
}

/// How the window keys are split into partitions: by the top `pbits` bits of `khash` (`hash`), or by the splitter
/// keys `spl` (the partition of a key is where a binary search over `spl` ends: on ascending splitters, the number of
/// splitters at most the key).
pub struct PMap {
    pub hash: bool,
    pub pbits: u64,
    pub spl: Arc<Vec<i64>>,
}

/// The branch-free binary search over the `n` splitters from `base` for `k` (on ascending splitters: the number of
/// splitters at most `k`).
pub open spec fn rbs(spl: Seq<i64>, k: i64, base: int, n: int) -> int
    decreases n,
{
    if n <= 1 {
        if n == 1 && spl[base] <= k { base + 1 } else { base }
    } else {
        let half = n / 2;
        rbs(spl, k, if spl[base + half] <= k { base + half } else { base }, n - half)
    }
}

/// The partition of key `k`.
pub open spec fn kp(pm: PMap, k: i64) -> int {
    if pm.hash { kpart(khash(k), pm.pbits) } else { rbs((*pm.spl)@, k, 0, (*pm.spl)@.len() as int) }
}

/// The number of partitions.
pub open spec fn pcount(pm: PMap) -> int {
    if pm.hash { pn(pm.pbits) } else { (*pm.spl)@.len() as int + 1 }
}

pub open spec fn pm_wf(pm: PMap) -> bool {
    &&& pm.pbits <= 16
    &&& (*pm.spl)@.len() < 65536
}

/// Two maps with the same parts split alike.
pub open spec fn pm_same(a: PMap, b: PMap) -> bool {
    &&& a.hash == b.hash
    &&& a.pbits == b.pbits
    &&& (*a.spl)@ == (*b.spl)@
}

proof fn lemma_rbs(spl: Seq<i64>, k: i64, base: int, n: int)
    requires 0 <= base, 0 <= n, base + n <= spl.len(),
    ensures base <= rbs(spl, k, base, n) <= base + n,
    decreases n,
{
    if n > 1 {
        let half = n / 2;
        lemma_rbs(spl, k, if spl[base + half] <= k { base + half } else { base }, n - half);
    }
}

/// A partition is below the number of partitions.
pub proof fn lemma_kp_bound(pm: PMap, k: i64)
    requires pm_wf(pm),
    ensures 0 <= kp(pm, k) < pcount(pm), 1 <= pcount(pm) <= 65536,
{
    lemma_kpart_bound(khash(k), pm.pbits);
    lemma_rbs((*pm.spl)@, k, 0, (*pm.spl)@.len() as int);
}

/// Maps with the same parts split alike.
pub proof fn lemma_pm_same(a: PMap, b: PMap)
    requires pm_same(a, b),
    ensures forall|k: i64| #[trigger] kp(a, k) == kp(b, k), pcount(a) == pcount(b), pm_wf(a) == pm_wf(b),
{
}

/// A copy of the map (the splitters shared).
pub fn pm_copy(pm: &PMap) -> (r: PMap)
    ensures pm_same(r, *pm),
{
    PMap { hash: pm.hash, pbits: pm.pbits, spl: pm.spl.clone() }
}

/// `pcount(pm)`.
pub fn pm_count(pm: &PMap) -> (n: usize)
    requires pm_wf(*pm),
    ensures n as int == pcount(*pm), 1 <= n <= 65536,
{
    if pm.hash { part_count(pm.pbits) } else { pm.spl.len() + 1 }
}

/// `kp(pm, k)`.
#[inline(always)]
pub fn part_key(pm: &PMap, k: i64) -> (q: usize)
    requires pm_wf(*pm),
    ensures q as int == kp(*pm, k), (q as int) < pcount(*pm),
{
    proof {
        lemma_kp_bound(*pm, k);
    }
    if pm.hash {
        part_of(key_hash(k), pm.pbits)
    } else {
        let spl = &*pm.spl;
        let ghost sv = spl@;
        let mut base: usize = 0;
        let n0: usize = spl.len();
        let mut n: usize = n0;
        while n > 1
            invariant
                sv == spl@,
                sv == (*pm.spl)@,
                n0 == sv.len(),
                base + n <= n0,
                rbs(sv, k, base as int, n as int) == rbs(sv, k, 0, sv.len() as int),
            decreases n,
        {
            let half = n / 2;
            assert(1 <= half < n);
            base = if spl[base + half] <= k { base + half } else { base };
            n = n - half;
        }
        if n == 1 && spl[base] <= k { base + 1 } else { base }
    }
}

/// The filter bit of `h` in `t`.
#[inline(always)]
pub fn kt_filter(t: &KeyTab, h: u64) -> (r: bool)
    ensures r == fbit(t.filt@, t.fmask, h),
    no_unwind
{
    let b = ((h >> 20) & t.fmask) as usize;
    let w = b / 64;
    if w < t.filt.len() {
        (t.filt[w] >> ((b % 64) as u64)) & 1 == 1
    } else {
        true
    }
}

/// The slot of key `k` (hash `h`) in `t` (`kslot`), or `NO_SLOT`.
#[inline(always)]
pub fn kt_find(t: &KeyTab, k: i64, h: u64) -> (s: usize)
    requires h == khash(k),
    ensures
        (s == NO_SLOT) == (kslot(*t, k) == -1),
        s != NO_SLOT ==> s as int == kslot(*t, k),
    no_unwind
{
    let n = t.keys.len();
    if n == 0 || t.used.len() != n {
        return NO_SLOT;
    }
    let mut s = (h & t.mask) as usize;
    let mut c: usize = 0;
    proof {
        lemma_kfind(*t, k, s as int, 0);
    }
    while c < n
        invariant
            n == t.keys@.len(),
            n == t.used@.len(),
            n > 0,
            kfind(*t, k, s as int, c as int) == kslot(*t, k),
        decreases n - c,
    {
        if s >= n {
            return NO_SLOT;
        }
        if !t.used[s] {
            return NO_SLOT;
        }
        if t.keys[s] == k {
            proof {
                lemma_kfind(*t, k, s as int, c as int);
            }
            return s;
        }
        s = ((s as u64 + 1) & t.mask) as usize;
        c = c + 1;
    }
    NO_SLOT
}

/// Bit `i` is set after or-ing it in; other set bits stay set.
proof fn lemma_or_bit(x: u64, i: u64, j: u64)
    requires i < 64, j < 64,
    ensures
        (((x | (1u64 << i)) >> i) & 1u64) == 1u64,
        ((x >> j) & 1u64) == 1u64 ==> (((x | (1u64 << i)) >> j) & 1u64) == 1u64,
{
    assert((((x | (1u64 << i)) >> i) & 1u64) == 1u64) by (bit_vector)
        requires i < 64;
    assert(((x >> j) & 1u64) == 1u64 ==> (((x | (1u64 << i)) >> j) & 1u64) == 1u64) by (bit_vector)
        requires i < 64, j < 64;
}

/// The keys of the window rows `rows` that lie in partition `p`, in order.
pub open spec fn psub(o: OCols, rows: Seq<usize>, pm: PMap, p: int) -> Seq<i64>
    decreases rows.len(),
{
    if rows.len() == 0 {
        Seq::empty()
    } else {
        let d = psub(o, rows.drop_last(), pm, p);
        let k = o.okey@[rows.last() as int];
        if kp(pm, k) == p { d.push(k) } else { d }
    }
}

/// Every key of `psub(p)` lies in partition `p`.
pub proof fn lemma_psub_part(o: OCols, rows: Seq<usize>, pm: PMap, p: int)
    ensures forall|j: int| 0 <= j < psub(o, rows, pm, p).len() ==> kp(pm, #[trigger] psub(o, rows, pm, p)[j]) == p,
    decreases rows.len(),
{
    if rows.len() > 0 {
        let d = psub(o, rows.drop_last(), pm, p);
        lemma_psub_part(o, rows.drop_last(), pm, p);
        let k = o.okey@[rows.last() as int];
        assert forall|j: int| 0 <= j < psub(o, rows, pm, p).len() implies kp(pm, #[trigger] psub(o, rows, pm, p)[j]) == p by {
            if kp(pm, k) == p {
                if j < d.len() {
                    assert(psub(o, rows, pm, p)[j] == d[j]);
                }
            } else {
                assert(psub(o, rows, pm, p)[j] == d[j]);
            }
        }
    }
}

/// Maps that split alike give the same lists.
pub proof fn lemma_psub_same(o: OCols, rows: Seq<usize>, a: PMap, b: PMap, p: int)
    requires pm_same(a, b),
    ensures psub(o, rows, a, p) == psub(o, rows, b, p),
    decreases rows.len(),
{
    if rows.len() > 0 {
        lemma_psub_same(o, rows.drop_last(), a, b, p);
        lemma_pm_same(a, b);
    }
}

/// `psub` is no longer than its rows.
pub proof fn lemma_psub_len(o: OCols, rows: Seq<usize>, pm: PMap, p: int)
    ensures psub(o, rows, pm, p).len() <= rows.len(),
    decreases rows.len(),
{
    if rows.len() > 0 {
        lemma_psub_len(o, rows.drop_last(), pm, p);
    }
}

/// `psub` of a prefix is a prefix of `psub`.
pub proof fn lemma_psub_prefix(o: OCols, rows: Seq<usize>, pm: PMap, p: int, m: int)
    requires 0 <= m <= rows.len(),
    ensures
        psub(o, rows.subrange(0, m), pm, p).len() <= psub(o, rows, pm, p).len(),
        forall|j: int| 0 <= j < psub(o, rows.subrange(0, m), pm, p).len() ==>
            #[trigger] psub(o, rows.subrange(0, m), pm, p)[j] == psub(o, rows, pm, p)[j],
    decreases rows.len() - m,
{
    if m < rows.len() {
        lemma_psub_prefix(o, rows, pm, p, m + 1);
        let a = rows.subrange(0, m);
        let b = rows.subrange(0, m + 1);
        assert(b.drop_last() =~= a);
        let pa = psub(o, a, pm, p);
        let pb = psub(o, b, pm, p);
        assert(pa.len() <= pb.len());
        assert forall|j: int| 0 <= j < pa.len() implies #[trigger] pa[j] == psub(o, rows, pm, p)[j] by {
            assert(pa[j] == pb[j]);
        }
    } else {
        assert(rows.subrange(0, m) =~= rows);
    }
}

/// One more row at the end of `rows`.
pub proof fn lemma_psub_push(o: OCols, rows: Seq<usize>, r: usize, pm: PMap, p: int)
    ensures psub(o, rows.push(r), pm, p) == if kp(pm, o.okey@[r as int]) == p {
        psub(o, rows, pm, p).push(o.okey@[r as int])
    } else {
        psub(o, rows, pm, p)
    },
{
    assert(rows.push(r).drop_last() =~= rows);
}

/// The partitions of the rows stay right after one more row in partition `q`.
proof fn lemma_part_rows(o: OCols, r0: Seq<usize>, p0: Seq<u32>, i: usize, q: usize, pm: PMap)
    requires
        p0.len() == r0.len(),
        forall|m: int| 0 <= m < r0.len() ==> (#[trigger] p0[m]) as int == kp(pm, o.okey@[r0[m] as int]),
        q as int == kp(pm, o.okey@[i as int]),
        (q as u32) as int == q as int,
    ensures
        forall|m: int| 0 <= m < r0.push(i).len() ==> (#[trigger] p0.push(q as u32)[m]) as int == kp(pm, o.okey@[r0.push(i)[m] as int]),
{
    assert forall|m: int| 0 <= m < r0.push(i).len() implies (#[trigger] p0.push(q as u32)[m]) as int == kp(pm, o.okey@[r0.push(i)[m] as int]) by {
        if m < r0.len() {
            assert(p0.push(q as u32)[m] == p0[m]);
            assert(r0.push(i)[m] == r0[m]);
        }
    }
}

/// The keys by partition stay `psub` after one more row in partition `q`.
proof fn lemma_part_keys(o: OCols, r0: Seq<usize>, k0: Seq<Vec<i64>>, k1: Seq<Vec<i64>>, i: usize, q: usize, pm: PMap, np: int)
    requires
        k0.len() == np,
        k1.len() == np,
        (q as int) < np,
        q as int == kp(pm, o.okey@[i as int]),
        k1[q as int]@ == k0[q as int]@.push(o.okey@[i as int]),
        forall|x: int| 0 <= x < np && x != q ==> k1[x] == k0[x],
        forall|x: int| 0 <= x < np ==> (#[trigger] k0[x])@ == psub(o, r0, pm, x),
    ensures
        forall|x: int| 0 <= x < np ==> (#[trigger] k1[x])@ == psub(o, r0.push(i), pm, x),
{
    assert forall|x: int| 0 <= x < np implies (#[trigger] k1[x])@ == psub(o, r0.push(i), pm, x) by {
        lemma_psub_push(o, r0, i, pm, x);
        assert(k0[x]@ == psub(o, r0, pm, x));
    }
}

/// A `PartTask`'s result: its window rows in row order, the partition of each, and the window keys by partition.
pub struct POut {
    pub rows: Vec<usize>,
    pub parts: Vec<u32>,
    pub keys: Vec<Vec<i64>>,
}

/// `out` is the `PartTask` result of `orders` rows `[olo, ohi)`.
pub open spec fn pout_ok(o: OCols, w: Win, olo: int, ohi: int, pm: PMap, out: POut) -> bool {
    &&& out.rows@ == win_list(o, w, olo, ohi)
    &&& out.parts@.len() == out.rows@.len()
    &&& forall|m: int| 0 <= m < out.rows@.len() ==> (#[trigger] out.parts@[m]) as int == kp(pm, o.okey@[out.rows@[m] as int])
    &&& out.keys@.len() == pcount(pm)
    &&& forall|p: int| 0 <= p < pcount(pm) ==> (#[trigger] out.keys@[p])@ == psub(o, out.rows@, pm, p)
}

/// Stage 1: the window rows of `orders` rows `[olo, ohi)`.
pub struct PartTask {
    pub o: OCols,
    pub w: Win,
    pub olo: usize,
    pub ohi: usize,
    pub pm: PMap,
}

impl WorkerTask for PartTask {
    type Output = POut;

    open spec fn pre(&self) -> bool {
        &&& ocols_wf(self.o)
        &&& self.olo <= self.ohi <= self.o.no
        &&& pm_wf(self.pm)
    }

    open spec fn post(&self, out: POut) -> bool {
        pout_ok(self.o, self.w, self.olo as int, self.ohi as int, self.pm, out)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.olo as u64, self.ohi as u64)
    }

    fn run(self) -> (out: POut) {
        let o = self.o;
        let w = self.w;
        let pm = self.pm;
        let olo = self.olo;
        let ohi = self.ohi;
        let np = pm_count(&pm);
        let mut keys: Vec<Vec<i64>> = Vec::new();
        let mut p: usize = 0;
        while p < np
            invariant
                p <= np,
                keys@.len() == p,
                forall|x: int| 0 <= x < p ==> (#[trigger] keys@[x])@ == Seq::<i64>::empty(),
            decreases np - p,
        {
            keys.push(Vec::new());
            p = p + 1;
        }
        let mut rows: Vec<usize> = Vec::new();
        let mut parts: Vec<u32> = Vec::new();
        // Batches: the window rows and their keys branch-free (`batch_window`: most lines of `o_orderkey` hold no
        // window row, so its keys are gathered with independent loads), then the partition of each key.
        let mut bi: Vec<usize> = vec![0usize; BATCH];
        let mut bk: Vec<i64> = vec![0i64; BATCH];
        let mut i0 = olo;
        proof {
            assert(win_list(o, w, olo as int, olo as int) == Seq::<usize>::empty());
            assert forall|x: int| 0 <= x < np implies (#[trigger] keys@[x])@ == psub(o, rows@, pm, x) by {
                assert(psub(o, rows@, pm, x) == Seq::<i64>::empty());
            }
        }
        while i0 < ohi
            invariant
                ocols_wf(o),
                olo <= i0 <= ohi <= o.no,
                pm_wf(pm),
                np as int == pcount(pm),
                1 <= np <= 65536,
                bi@.len() == BATCH,
                bk@.len() == BATCH,
                rows@ == win_list(o, w, olo as int, i0 as int),
                parts@.len() == rows@.len(),
                forall|m: int| 0 <= m < rows@.len() ==> (#[trigger] parts@[m]) as int == kp(pm, o.okey@[rows@[m] as int]),
                keys@.len() == np,
                forall|x: int| 0 <= x < np ==> (#[trigger] keys@[x])@ == psub(o, rows@, pm, x),
            decreases ohi - i0,
        {
            let i1 = if ohi - i0 > BATCH { i0 + BATCH } else { ohi };
            let nq = batch_window(&o, w, i0, i1, &mut bi, &mut bk);
            let ghost rs = rows@;
            let ghost blk = bi@.subrange(0, nq as int);
            proof {
                lemma_win_list(o, w, i0 as int, i1 as int);
                assert forall|x: int| 0 <= x < nq implies #[trigger] bi@[x] < o.no by {
                    assert(blk[x] == bi@[x]);
                }
            }
            let mut q: usize = 0;
            while q < nq
                invariant
                    ocols_wf(o),
                    pm_wf(pm),
                    np as int == pcount(pm),
                    1 <= np <= 65536,
                    nq <= bi@.len(),
                    nq <= bk@.len(),
                    blk == bi@.subrange(0, nq as int),
                    forall|x: int| 0 <= x < nq ==> #[trigger] bk@[x] == o.okey@[bi@[x] as int],
                    forall|x: int| 0 <= x < nq ==> #[trigger] bi@[x] < o.no,
                    q <= nq,
                    rows@ == rs + blk.subrange(0, q as int),
                    parts@.len() == rows@.len(),
                    forall|m: int| 0 <= m < rows@.len() ==> (#[trigger] parts@[m]) as int == kp(pm, o.okey@[rows@[m] as int]),
                    keys@.len() == np,
                    forall|x: int| 0 <= x < np ==> (#[trigger] keys@[x])@ == psub(o, rows@, pm, x),
                decreases nq - q,
            {
                let r = bi[q];
                let k = bk[q];
                let qq = part_key(&pm, k);
                let ghost (r0, k0, p0) = (rows@, keys@, parts@);
                keys[qq].push(k);
                rows.push(r);
                parts.push(qq as u32);
                proof {
                    assert((qq as u32) as int == qq as int);
                    assert(rows@ == r0.push(r));
                    assert(parts@ == p0.push(qq as u32));
                    assert(o.okey@[r as int] == k);
                    lemma_part_rows(o, r0, p0, r, qq, pm);
                    lemma_part_keys(o, r0, k0, keys@, r, qq, pm, np as int);
                    assert(blk[q as int] == r);
                    assert(rs + blk.subrange(0, q + 1) =~= (rs + blk.subrange(0, q as int)).push(r));
                }
                q = q + 1;
            }
            proof {
                assert(blk.subrange(0, nq as int) =~= blk);
                lemma_win_list_split(o, w, olo as int, i0 as int, i1 as int);
            }
            i0 = i1;
        }
        POut { rows, parts, keys }
    }
}

/// Stage 2: the table and filter of partition `p` from the keys of every `PartTask`.
pub struct BuildTask {
    pub parts: Arc<Vec<POut>>,
    pub p: usize,
}

impl WorkerTask for BuildTask {
    type Output = KeyTab;

    open spec fn pre(&self) -> bool {
        true
    }

    open spec fn post(&self, out: KeyTab) -> bool {
        kt_wf(out)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (0, 0)
    }

    fn run(self) -> (out: KeyTab) {
        let parts = &*self.parts;
        let p = self.p;
        let nt = parts.len();
        let mut n: usize = 0;
        let mut t: usize = 0;
        while t < nt
            invariant nt == parts@.len(), n <= 0x1000_0000,
            decreases nt - t,
        {
            if p < parts[t].keys.len() {
                let m = parts[t].keys[p].len();
                n = if m < 0x1000_0000 - n { n + m } else { 0x1000_0000 };
            }
            t = t + 1;
        }
        let mut cap: usize = 16;
        while cap < 2 * n && cap < 0x1000_0000
            invariant 16 <= cap <= 0x2000_0000, n <= 0x1000_0000,
            decreases 0x2000_0000 - cap,
        {
            cap = cap * 2;
        }
        // Filter: 4 bits per slot (at least 1024 bits).
        let fbits: usize = if cap >= 256 { cap * 4 } else { 1024 };
        let mut keys: Vec<i64> = vec![0i64; cap];
        let mut used: Vec<bool> = vec![false; cap];
        let mut filt: Vec<u64> = vec![0u64; fbits / 64];
        let mask = (cap - 1) as u64;
        let fmask = (fbits - 1) as u64;
        let ghost t0 = KeyTab { keys, used, mask, filt, fmask };
        let mut t: usize = 0;
        while t < nt
            invariant
                nt == parts@.len(),
                cap == keys@.len(),
                cap == used@.len(),
                forall|s: int| 0 <= s < cap && #[trigger] used@[s] ==> fbit(filt@, fmask, khash(keys@[s])),
            decreases nt - t,
        {
            if p < parts[t].keys.len() {
                let v = &parts[t].keys[p];
                let m = v.len();
                let mut j: usize = 0;
                while j < m
                    invariant
                        m == v@.len(),
                        cap == keys@.len(),
                        cap == used@.len(),
                        forall|s: int| 0 <= s < cap && #[trigger] used@[s] ==> fbit(filt@, fmask, khash(keys@[s])),
                    decreases m - j,
                {
                    let k = v[j];
                    let h = key_hash(k);
                    let b = ((h >> 20) & fmask) as usize;
                    let wi = b / 64;
                    if wi < filt.len() {
                        let x = filt[wi];
                        let bi = (b % 64) as u64;
                        let ghost f0 = filt@;
                        filt.set(wi, x | (1u64 << bi));
                        proof {
                            assert forall|s: int| 0 <= s < cap && #[trigger] used@[s] implies fbit(filt@, fmask, khash(keys@[s])) by {
                                assert(fbit(f0, fmask, khash(keys@[s])));
                                let b2 = ((khash(keys@[s]) >> 20u64) & fmask) as usize;
                                let w2 = (b2 / 64) as int;
                                if w2 == wi as int {
                                    lemma_or_bit(x, bi, (b2 % 64) as u64);
                                }
                            }
                            lemma_or_bit(x, bi, bi);
                        }
                    }
                    let ghost hk = h;
                    assert(fbit(filt@, fmask, hk));
                    let mut s = (h & mask) as usize;
                    let mut c: usize = 0;
                    while c < cap
                        invariant
                            cap == keys@.len(),
                            cap == used@.len(),
                            hk == khash(k),
                            fbit(filt@, fmask, hk),
                            forall|s: int| 0 <= s < cap && #[trigger] used@[s] ==> fbit(filt@, fmask, khash(keys@[s])),
                        decreases cap - c,
                    {
                        if s >= cap {
                            break;
                        }
                        if !used[s] {
                            let ghost (u0, k0) = (used@, keys@);
                            used.set(s, true);
                            keys.set(s, k);
                            proof {
                                assert forall|y: int| 0 <= y < cap && #[trigger] used@[y] implies fbit(filt@, fmask, khash(keys@[y])) by {
                                    if y != s {
                                        assert(u0[y] && keys@[y] == k0[y]);
                                    }
                                }
                            }
                            break;
                        }
                        if keys[s] == k {
                            break;
                        }
                        s = ((s as u64 + 1) & mask) as usize;
                        c = c + 1;
                    }
                    j = j + 1;
                }
            }
            t = t + 1;
        }
        KeyTab { keys, used, mask, filt, fmask }
    }
}

/// `out` is the `ScatTask` result of `lineitem` rows `[lo, hi)`: only keys with a late row; every late row of the range
/// whose key passes its partition's filter has its key in that partition's list.
pub open spec fn scat_ok(l: LCols, tabs: Seq<KeyTab>, pbits: u64, lo: int, hi: int, out: Seq<Vec<i64>>) -> bool {
    &&& out.len() == tabs.len()
    &&& forall|p: int, j: int| 0 <= p < out.len() && 0 <= j < out[p]@.len() ==> has(l, (#[trigger] out[p]@[j]) as int)
    &&& forall|x: int| lo <= x < hi && #[trigger] late(l, x)
            && fbit(tabs[kpart(khash(l.lk@[x]), pbits)].filt@, tabs[kpart(khash(l.lk@[x]), pbits)].fmask, khash(l.lk@[x]))
            ==> out[kpart(khash(l.lk@[x]), pbits)]@.contains(l.lk@[x])
}

/// Stage 3: the keys of the late rows of `lineitem` rows `[lo, hi)` that pass their partition's filter.
pub struct ScatTask {
    pub l: LCols,
    pub tabs: Arc<Vec<KeyTab>>,
    pub pbits: u64,
    pub lo: usize,
    pub hi: usize,
}

/// Rows per block of a `ScatTask`.
pub const SBLK: usize = 1024;

/// Row `x` is late and its key passes the filter of its partition.
pub open spec fn sc_need(l: LCols, tabs: Seq<KeyTab>, pbits: u64, x: int) -> bool {
    &&& late(l, x)
    &&& fbit(tabs[kpart(khash(l.lk@[x]), pbits)].filt@, tabs[kpart(khash(l.lk@[x]), pbits)].fmask, khash(l.lk@[x]))
}

/// Key `k` is in the list of its partition or among the block entries `[a, b)`.
pub open spec fn sc_cov(out: Seq<Vec<i64>>, pbits: u64, bk: Seq<i64>, a: int, b: int, k: i64) -> bool {
    out[kpart(khash(k), pbits)]@.contains(k) || exists|m: int| a <= m < b && #[trigger] bk[m] == k
}

impl WorkerTask for ScatTask {
    type Output = Vec<Vec<i64>>;

    open spec fn pre(&self) -> bool {
        &&& lcols_wf(self.l)
        &&& self.lo <= self.hi <= self.l.nl
        &&& self.pbits <= 16
        &&& (*self.tabs)@.len() == pn(self.pbits)
    }

    open spec fn post(&self, out: Vec<Vec<i64>>) -> bool {
        scat_ok(self.l, (*self.tabs)@, self.pbits, self.lo as int, self.hi as int, out@)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    /// Block by block, without a branch on the data: the keys of the late rows (pass A), then the hash, partition and
    /// filter bit of each of them, the keys that pass appended to a block buffer (pass B), then the buffer distributed.
    fn run(self) -> (out: Vec<Vec<i64>>) {
        let l = self.l;
        let pbits = self.pbits;
        let lo = self.lo;
        let hi = self.hi;
        let tabs = &*self.tabs;
        let np = tabs.len();
        let ghost tv = tabs@;
        let mut out: Vec<Vec<i64>> = Vec::new();
        let mut p: usize = 0;
        while p < np
            invariant
                p <= np,
                out@.len() == p,
                forall|x: int| 0 <= x < p ==> (#[trigger] out@[x])@ == Seq::<i64>::empty(),
            decreases np - p,
        {
            out.push(Vec::new());
            p = p + 1;
        }
        let mut la: Vec<i64> = vec![0i64; SBLK];
        let mut bk: Vec<i64> = vec![0i64; SBLK];
        let mut bp: Vec<usize> = vec![0usize; SBLK];
        let mut j = lo;
        while j < hi
            invariant
                lcols_wf(l),
                lo <= j <= hi <= l.nl,
                pbits <= 16,
                np == tv.len(),
                tv == tabs@,
                np as int == pn(pbits),
                out@.len() == np,
                la@.len() == SBLK,
                bk@.len() == SBLK,
                bp@.len() == SBLK,
                forall|p: int, y: int| 0 <= p < out@.len() && 0 <= y < out@[p]@.len() ==> has(l, (#[trigger] out@[p]@[y]) as int),
                forall|x: int| lo <= x < j && #[trigger] sc_need(l, tv, pbits, x) ==> out@[kpart(khash(l.lk@[x]), pbits)]@.contains(l.lk@[x]),
            decreases hi - j,
        {
            let j1 = if hi - j > SBLK { j + SBLK } else { hi };
            let ghost o0 = out@;
            // The block's columns as slices: their indexes need no bounds checks.
            let lks = &l.lk[j..j1];
            let cms = &l.cm[j..j1];
            let rcs = &l.rc[j..j1];
            let nb = j1 - j;
            // Pass A: the keys of the late rows, without a branch.
            let mut na: usize = 0;
            let mut ii: usize = 0;
            while ii < nb
                invariant
                    lcols_wf(l),
                    lo <= j <= j1 <= hi <= l.nl,
                    nb == j1 - j,
                    nb <= SBLK,
                    lks@ == l.lk@.subrange(j as int, j1 as int),
                    cms@ == l.cm@.subrange(j as int, j1 as int),
                    rcs@ == l.rc@.subrange(j as int, j1 as int),
                    la@.len() == SBLK,
                    ii <= nb,
                    na <= ii,
                    forall|m: int| 0 <= m < na ==> has(l, (#[trigger] la@[m]) as int),
                    forall|x: int| j <= x < j + ii && #[trigger] late(l, x) ==> exists|m: int| 0 <= m < na && #[trigger] la@[m] == l.lk@[x],
                decreases nb - ii,
            {
                let k = lks[ii];
                let lt = cms[ii] < rcs[ii];
                let ghost a0 = la@;
                la.set(na, k);
                let ghost na0 = na;
                na = na + if lt { 1usize } else { 0usize };
                proof {
                    let x0 = j + ii;
                    assert(k == l.lk@[x0]);
                    assert(lt == late(l, x0));
                    if lt {
                        assert(hit_at(l, k as int, x0));
                        assert(has(l, k as int));
                    }
                    assert forall|m: int| 0 <= m < na implies has(l, (#[trigger] la@[m]) as int) by {
                        if m < na0 {
                            assert(la@[m] == a0[m]);
                        }
                    }
                    assert forall|x: int| j <= x < j + ii + 1 && #[trigger] late(l, x) implies exists|m: int| 0 <= m < na && #[trigger] la@[m] == l.lk@[x] by {
                        if x < j + ii {
                            let m = choose|m: int| 0 <= m < na0 && #[trigger] a0[m] == l.lk@[x];
                            assert(la@[m] == a0[m]);
                        } else {
                            assert(la@[na0 as int] == l.lk@[x]);
                        }
                    }
                }
                ii = ii + 1;
            }
            // Pass B: hash, partition and filter bit of each late key.
            let mut n: usize = 0;
            let mut m: usize = 0;
            while m < na
                invariant
                    lcols_wf(l),
                    pbits <= 16,
                    np == tv.len(),
                    tv == tabs@,
                    np as int == pn(pbits),
                    la@.len() == SBLK,
                    bk@.len() == SBLK,
                    bp@.len() == SBLK,
                    na <= SBLK,
                    m <= na,
                    n <= m,
                    forall|m2: int| 0 <= m2 < na ==> has(l, (#[trigger] la@[m2]) as int),
                    forall|m2: int| 0 <= m2 < n ==> (#[trigger] bp@[m2]) as int == kpart(khash(bk@[m2]), pbits) && has(l, bk@[m2] as int),
                    forall|m3: int| 0 <= m3 < m && #[trigger] fbit(tv[kpart(khash(la@[m3]), pbits)].filt@, tv[kpart(khash(la@[m3]), pbits)].fmask, khash(la@[m3]))
                        ==> exists|m2: int| 0 <= m2 < n && #[trigger] bk@[m2] == la@[m3],
                decreases na - m,
            {
                let k = la[m];
                let h = key_hash(k);
                let q = part_of(h, pbits);
                proof {
                    lemma_kpart_bound(h, pbits);
                }
                let f = kt_filter(&tabs[q], h);
                let ghost (b0, q0, n0) = (bk@, bp@, n);
                bk.set(n, k);
                bp.set(n, q);
                n = n + if f { 1usize } else { 0usize };
                proof {
                    assert forall|m2: int| 0 <= m2 < n implies (#[trigger] bp@[m2]) as int == kpart(khash(bk@[m2]), pbits) && has(l, bk@[m2] as int) by {
                        if m2 < n0 {
                            assert(b0[m2] == bk@[m2] && q0[m2] == bp@[m2]);
                        } else {
                            assert(m2 == n0);
                            assert(has(l, la@[m as int] as int));
                        }
                    }
                    assert forall|m3: int| 0 <= m3 < m + 1 && #[trigger] fbit(tv[kpart(khash(la@[m3]), pbits)].filt@, tv[kpart(khash(la@[m3]), pbits)].fmask, khash(la@[m3]))
                        implies exists|m2: int| 0 <= m2 < n && #[trigger] bk@[m2] == la@[m3] by {
                        if m3 < m {
                            let m2 = choose|m2: int| 0 <= m2 < n0 && #[trigger] b0[m2] == la@[m3];
                            assert(bk@[m2] == b0[m2]);
                        } else {
                            assert(f);
                            assert(bk@[n0 as int] == la@[m3]);
                        }
                    }
                }
                m = m + 1;
            }
            proof {
                assert forall|x: int| lo <= x < j1 && #[trigger] sc_need(l, tv, pbits, x) implies sc_cov(out@, pbits, bk@, 0, n as int, l.lk@[x]) by {
                    if x >= j {
                        assert(late(l, x));
                        let m3 = choose|m3: int| 0 <= m3 < na && #[trigger] la@[m3] == l.lk@[x];
                        assert(fbit(tv[kpart(khash(la@[m3]), pbits)].filt@, tv[kpart(khash(la@[m3]), pbits)].fmask, khash(la@[m3])));
                        let m2 = choose|m2: int| 0 <= m2 < n && #[trigger] bk@[m2] == la@[m3];
                        assert(bk@[m2] == l.lk@[x]);
                    }
                }
            }
            // Distribute the block's keys to their partitions.
            let mut m: usize = 0;
            while m < n
                invariant
                    n <= SBLK,
                    m <= n,
                    pbits <= 16,
                    np as int == pn(pbits),
                    out@.len() == np,
                    la@.len() == SBLK,
                    bk@.len() == SBLK,
                    bp@.len() == SBLK,
                    lo <= j1 <= l.nl,
                    lcols_wf(l),
                    forall|m2: int| 0 <= m2 < n ==> (#[trigger] bp@[m2]) as int == kpart(khash(bk@[m2]), pbits) && has(l, bk@[m2] as int),
                    forall|p: int, y: int| 0 <= p < out@.len() && 0 <= y < out@[p]@.len() ==> has(l, (#[trigger] out@[p]@[y]) as int),
                    forall|x: int| lo <= x < j1 && #[trigger] sc_need(l, tv, pbits, x) ==> sc_cov(out@, pbits, bk@, m as int, n as int, l.lk@[x]),
                decreases n - m,
            {
                let q = bp[m];
                let k = bk[m];
                proof {
                    lemma_kpart_bound(khash(k), pbits);
                }
                let ghost o1 = out@;
                out[q].push(k);
                proof {
                    assert(out@[q as int]@ == o1[q as int]@.push(k));
                    assert forall|p: int| 0 <= p < np && p != q implies out@[p] == o1[p] by {}
                    assert(out@[q as int]@[o1[q as int]@.len() as int] == k);
                    assert forall|p: int, y: int| 0 <= p < out@.len() && 0 <= y < out@[p]@.len() implies has(l, (#[trigger] out@[p]@[y]) as int) by {
                        if p != q {
                            assert(out@[p] == o1[p]);
                        } else if y < o1[p]@.len() {
                            assert(out@[p]@[y] == o1[p]@[y]);
                        }
                    }
                    assert forall|k2: i64| 0 <= kpart(khash(k2), pbits) < np && #[trigger] sc_cov(o1, pbits, bk@, m as int, n as int, k2)
                        implies sc_cov(out@, pbits, bk@, m + 1, n as int, k2) by {
                        let p2 = kpart(khash(k2), pbits);
                        if o1[p2]@.contains(k2) {
                            let y = choose|y: int| 0 <= y < o1[p2]@.len() && o1[p2]@[y] == k2;
                            if p2 == q {
                                assert(out@[p2]@[y] == k2);
                            } else {
                                assert(out@[p2] == o1[p2]);
                            }
                        } else {
                            let m2 = choose|m2: int| m <= m2 < n && #[trigger] bk@[m2] == k2;
                            if m2 == m {
                                assert(p2 == q);
                                assert(out@[p2]@[o1[q as int]@.len() as int] == k2);
                            } else {
                                assert(m + 1 <= m2 < n && bk@[m2] == k2);
                            }
                        }
                    }
                    assert forall|x: int| lo <= x < j1 && #[trigger] sc_need(l, tv, pbits, x) implies sc_cov(out@, pbits, bk@, m + 1, n as int, l.lk@[x]) by {
                        lemma_kpart_bound(khash(l.lk@[x]), pbits);
                        assert(sc_cov(o1, pbits, bk@, m as int, n as int, l.lk@[x]));
                    }
                }
                m = m + 1;
            }
            proof {
                assert forall|x: int| lo <= x < j1 && #[trigger] sc_need(l, tv, pbits, x) implies out@[kpart(khash(l.lk@[x]), pbits)]@.contains(l.lk@[x]) by {
                    assert(sc_cov(out@, pbits, bk@, n as int, n as int, l.lk@[x]));
                }
            }
            j = j1;
        }
        proof {
            assert forall|x: int| lo <= x < hi && #[trigger] late(l, x)
                && fbit(tv[kpart(khash(l.lk@[x]), pbits)].filt@, tv[kpart(khash(l.lk@[x]), pbits)].fmask, khash(l.lk@[x]))
                implies out@[kpart(khash(l.lk@[x]), pbits)]@.contains(l.lk@[x]) by {
                assert(sc_need(l, tv, pbits, x));
            }
        }
        out
    }
}

/// The `MarkTask` result of partition `p`: when `ok`, the found bit of entry `m` of `PartTask` `t`'s keys of `p` is
/// whether that key has a late row.
pub open spec fn mark_ok(l: LCols, parts: Seq<POut>, p: int, out: KMark) -> bool {
    out.ok ==> {
        &&& out.found@.len() == parts.len()
        &&& forall|t: int| 0 <= t < parts.len() ==> #[trigger] found_ok(l, out.found@[t]@, parts[t].keys@[p]@)
    }
}

/// Every late row whose key passes its partition's filter has its key in some `ScatTask` list of that partition.
pub open spec fn scat_all(l: LCols, tabs: Seq<KeyTab>, pbits: u64, scat: Seq<Vec<Vec<i64>>>) -> bool {
    &&& forall|t: int| 0 <= t < scat.len() ==> (#[trigger] scat[t])@.len() == tabs.len()
    &&& forall|t: int, p: int, j: int| 0 <= t < scat.len() && 0 <= p < tabs.len() && 0 <= j < scat[t]@[p]@.len()
            ==> has(l, (#[trigger] scat[t]@[p]@[j]) as int)
    &&& forall|x: int| 0 <= x < l.nl && #[trigger] late(l, x)
            && fbit(tabs[kpart(khash(l.lk@[x]), pbits)].filt@, tabs[kpart(khash(l.lk@[x]), pbits)].fmask, khash(l.lk@[x]))
            ==> exists|t: int| 0 <= t < scat.len() && (#[trigger] scat[t]@[kpart(khash(l.lk@[x]), pbits)]@).contains(l.lk@[x])
}

/// Stage 4: the found bits of the window keys of partition `p`, per `PartTask` and entry.
pub struct MarkTask {
    pub l: LCols,
    pub parts: Arc<Vec<POut>>,
    pub scat: Arc<Vec<Vec<Vec<i64>>>>,
    pub tabs: Arc<Vec<KeyTab>>,
    pub pbits: u64,
    pub p: usize,
}

pub struct KMark {
    pub found: Vec<Vec<bool>>,
    pub ok: bool,
}

impl WorkerTask for MarkTask {
    type Output = KMark;

    open spec fn pre(&self) -> bool {
        &&& lcols_wf(self.l)
        &&& self.pbits <= 16
        &&& (*self.tabs)@.len() == pn(self.pbits)
        &&& self.p < pn(self.pbits)
        &&& kt_wf((*self.tabs)@[self.p as int])
        &&& scat_all(self.l, (*self.tabs)@, self.pbits, (*self.scat)@)
        &&& forall|t: int| 0 <= t < (*self.parts)@.len() ==> (#[trigger] (*self.parts)@[t]).keys@.len() == pn(self.pbits)
        &&& forall|t: int, j: int| 0 <= t < (*self.parts)@.len() && 0 <= j < (*self.parts)@[t].keys@[self.p as int]@.len()
                ==> kpart(khash(#[trigger] (*self.parts)@[t].keys@[self.p as int]@[j]), self.pbits) == self.p
    }

    open spec fn post(&self, out: KMark) -> bool {
        mark_ok(self.l, (*self.parts)@, self.p as int, out)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (0, 0)
    }

    fn run(self) -> (out: KMark) {
        let l = self.l;
        let pbits = self.pbits;
        let parts = &*self.parts;
        let scat = &*self.scat;
        let tabs = &*self.tabs;
        let p = self.p;
        let ghost (pv, sv, tv) = (parts@, scat@, tabs@);
        let tab = &tabs[p];
        let ns = tab.keys.len();
        let mut flags: Vec<bool> = vec![false; ns];
        let nt = scat.len();
        let mut t: usize = 0;
        while t < nt
            invariant
                nt == sv.len(),
                sv == scat@,
                tv == tabs@,
                (p as int) < tv.len(),
                *tab == tv[p as int],
                kt_wf(*tab),
                scat_all(l, tv, pbits, sv),
                flags_sound(l, *tab, flags@),
                forall|t2: int| 0 <= t2 < t ==> #[trigger] marked(*tab, flags@, sv[t2]@[p as int]@),
            decreases nt - t,
        {
            let ghost f0 = flags@;
            mark_list(Ghost(l), tab, &mut flags, &scat[t][p]);
            proof {
                assert forall|t2: int| 0 <= t2 < t + 1 implies #[trigger] marked(*tab, flags@, sv[t2]@[p as int]@) by {
                    if t2 < t {
                        lemma_marked_mono(*tab, f0, flags@, sv[t2]@[p as int]@);
                    }
                }
            }
            t = t + 1;
        }
        proof {
            lemma_flags_complete(l, tv, pbits, sv, p as int, flags@);
        }
        let mut found: Vec<Vec<bool>> = Vec::new();
        let mut ok = true;
        let np = parts.len();
        let mut t: usize = 0;
        while t < np
            invariant
                np == pv.len(),
                pv == parts@,
                t <= np,
                kt_wf(*tab),
                flags_sound(l, *tab, flags@),
                flags_complete(l, *tab, flags@, pbits, p as int),
                forall|t2: int| 0 <= t2 < pv.len() ==> (#[trigger] pv[t2]).keys@.len() == pn(pbits),
                forall|t2: int, j: int| 0 <= t2 < pv.len() && 0 <= j < pv[t2].keys@[p as int]@.len()
                    ==> kpart(khash(#[trigger] pv[t2].keys@[p as int]@[j]), pbits) == p,
                (p as int) < pn(pbits),
                found@.len() == t,
                ok ==> forall|t2: int| 0 <= t2 < t ==> #[trigger] found_ok(l, found@[t2]@, pv[t2].keys@[p as int]@),
            decreases np - t,
        {
            let v = &parts[t].keys[p];
            proof {
                assert forall|j: int| 0 <= j < v@.len() implies kpart(khash(#[trigger] v@[j]), pbits) == p by {
                    assert(v@[j] == pv[t as int].keys@[p as int]@[j]);
                }
            }
            let (f, fok) = found_list(Ghost(l), tab, &flags, v, Ghost(pbits), Ghost(p as int));
            if !fok {
                ok = false;
            }
            let ghost g0 = found@;
            found.push(f);
            proof {
                if ok {
                    assert forall|t2: int| 0 <= t2 < t + 1 implies #[trigger] found_ok(l, found@[t2]@, pv[t2].keys@[p as int]@) by {
                        if t2 < t {
                            assert(found@[t2] == g0[t2]);
                        }
                    }
                }
            }
            t = t + 1;
        }
        KMark { found, ok }
    }
}

/// Every flagged slot holds a key with a late row.
pub open spec fn flags_sound(l: LCols, tab: KeyTab, flags: Seq<bool>) -> bool {
    &&& flags.len() == tab.keys@.len()
    &&& forall|s: int| 0 <= s < flags.len() && #[trigger] flags[s] ==> has(l, tab.keys@[s] as int)
}

/// The slot of every key of `v` that has a slot is flagged.
pub open spec fn marked(tab: KeyTab, flags: Seq<bool>, v: Seq<i64>) -> bool {
    forall|j: int| 0 <= j < v.len() && kslot(tab, #[trigger] v[j]) != -1 ==> flags[kslot(tab, v[j])]
}

/// The slot of every key of partition `p` with a late row and a slot is flagged.
pub open spec fn flags_complete(l: LCols, tab: KeyTab, flags: Seq<bool>, pbits: u64, p: int) -> bool {
    forall|k: i64| has(l, k as int) && kslot(tab, k) != -1 && kpart(khash(k), pbits) == p ==> #[trigger] flags[kslot(tab, k)]
}

/// The found bits of a list of keys.
pub open spec fn found_ok(l: LCols, f: Seq<bool>, v: Seq<i64>) -> bool {
    &&& f.len() == v.len()
    &&& forall|m: int| 0 <= m < f.len() ==> (#[trigger] f[m]) == has(l, v[m] as int)
}

proof fn lemma_marked_mono(tab: KeyTab, f0: Seq<bool>, f1: Seq<bool>, v: Seq<i64>)
    requires
        marked(tab, f0, v),
        f0.len() == f1.len(),
        forall|s: int| 0 <= s < f0.len() && #[trigger] f0[s] ==> f1[s],
        kt_wf(tab),
        f0.len() == tab.keys@.len(),
    ensures marked(tab, f1, v),
{
    assert forall|j: int| 0 <= j < v.len() && kslot(tab, #[trigger] v[j]) != -1 implies f1[kslot(tab, v[j])] by {
        lemma_kslot(tab, v[j]);
        assert(f0[kslot(tab, v[j])]);
    }
}

/// After every list is marked, every key of partition `p` with a late row that passes the filter is flagged.
proof fn lemma_flags_complete(l: LCols, tv: Seq<KeyTab>, pbits: u64, sv: Seq<Vec<Vec<i64>>>, p: int, flags: Seq<bool>)
    requires
        0 <= p < tv.len(),
        kt_wf(tv[p]),
        scat_all(l, tv, pbits, sv),
        flags_sound(l, tv[p], flags),
        forall|t2: int| 0 <= t2 < sv.len() ==> #[trigger] marked(tv[p], flags, sv[t2]@[p]@),
    ensures flags_complete(l, tv[p], flags, pbits, p),
{
    let tab = tv[p];
    assert forall|k: i64| has(l, k as int) && kslot(tab, k) != -1 && kpart(khash(k), pbits) == p implies #[trigger] flags[kslot(tab, k)] by {
        lemma_kslot(tab, k);
        let x = choose|x: int| 0 <= x < l.nl && #[trigger] hit_at(l, k as int, x);
        assert(late(l, x));
        assert(l.lk@[x] == k);
        let t2 = choose|t2: int| 0 <= t2 < sv.len() && (#[trigger] sv[t2]@[kpart(khash(l.lk@[x]), pbits)]@).contains(l.lk@[x]);
        let j2 = choose|j2: int| 0 <= j2 < sv[t2]@[p]@.len() && sv[t2]@[p]@[j2] == k;
        assert(marked(tab, flags, sv[t2]@[p]@));
    }
}

/// Flags the slots of the keys of `v` (keys with late rows).
fn mark_list(Ghost(l): Ghost<LCols>, tab: &KeyTab, flags: &mut Vec<bool>, v: &Vec<i64>)
    requires
        kt_wf(*tab),
        flags_sound(l, *tab, old(flags)@),
        forall|j: int| 0 <= j < v@.len() ==> has(l, (#[trigger] v@[j]) as int),
    ensures
        flags_sound(l, *tab, final(flags)@),
        marked(*tab, final(flags)@, v@),
        forall|s: int| 0 <= s < old(flags)@.len() && #[trigger] old(flags)@[s] ==> final(flags)@[s],
{
    let m = v.len();
    let mut j: usize = 0;
    while j < m
        invariant
            m == v@.len(),
            j <= m,
            kt_wf(*tab),
            flags_sound(l, *tab, flags@),
            flags@.len() == old(flags)@.len(),
            forall|j2: int| 0 <= j2 < m ==> has(l, (#[trigger] v@[j2]) as int),
            forall|s: int| 0 <= s < old(flags)@.len() && #[trigger] old(flags)@[s] ==> flags@[s],
            forall|j2: int| 0 <= j2 < j && kslot(*tab, #[trigger] v@[j2]) != -1 ==> flags@[kslot(*tab, v@[j2])],
        decreases m - j,
    {
        let k = v[j];
        let s = kt_find(tab, k, key_hash(k));
        proof {
            lemma_kslot(*tab, k);
        }
        if s < flags.len() {
            let ghost g0 = flags@;
            flags.set(s, true);
            proof {
                assert(has(l, k as int));
                assert forall|y: int| 0 <= y < flags@.len() && #[trigger] flags@[y] implies has(l, tab.keys@[y] as int) by {
                    if y != s {
                        assert(g0[y]);
                    }
                }
                assert forall|y: int| 0 <= y < old(flags)@.len() && #[trigger] old(flags)@[y] implies flags@[y] by {
                    assert(g0[y]);
                }
                assert forall|j2: int| 0 <= j2 < j + 1 && kslot(*tab, #[trigger] v@[j2]) != -1 implies flags@[kslot(*tab, v@[j2])] by {
                    if j2 < j {
                        assert(g0[kslot(*tab, v@[j2])]);
                    }
                }
            }
        }
        j = j + 1;
    }
}

/// The found bit of each key of `v` (all of partition `p`); `ok == false` when a key has no slot.
fn found_list(Ghost(l): Ghost<LCols>, tab: &KeyTab, flags: &Vec<bool>, v: &Vec<i64>, Ghost(pbits): Ghost<u64>,
    Ghost(p): Ghost<int>) -> (r: (Vec<bool>, bool))
    requires
        kt_wf(*tab),
        flags_sound(l, *tab, flags@),
        flags_complete(l, *tab, flags@, pbits, p),
        forall|j: int| 0 <= j < v@.len() ==> kpart(khash(#[trigger] v@[j]), pbits) == p,
    ensures r.1 ==> found_ok(l, r.0@, v@),
{
    let m = v.len();
    let mut f: Vec<bool> = Vec::new();
    let mut ok = true;
    let mut j: usize = 0;
    while j < m
        invariant
            m == v@.len(),
            j <= m,
            kt_wf(*tab),
            flags_sound(l, *tab, flags@),
            flags_complete(l, *tab, flags@, pbits, p),
            forall|j2: int| 0 <= j2 < m ==> kpart(khash(#[trigger] v@[j2]), pbits) == p,
            f@.len() == j,
            ok ==> forall|j2: int| 0 <= j2 < j ==> (#[trigger] f@[j2]) == has(l, v@[j2] as int),
        decreases m - j,
    {
        let k = v[j];
        let s = kt_find(tab, k, key_hash(k));
        proof {
            lemma_kslot(*tab, k);
        }
        if s < flags.len() {
            let b = flags[s];
            proof {
                assert(tab.keys@[s as int] == k);
                assert(kpart(khash(k), pbits) == p);
                assert(b == has(l, k as int));
            }
            f.push(b);
        } else {
            f.push(false);
            ok = false;
        }
        j = j + 1;
    }
    (f, ok)
}

} // verus!
