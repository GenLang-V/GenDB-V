//! A read-only index from `i64` keys to the positions of a key list, for lookups whose cost must not depend on
//! how the keys are laid out (order, gaps, range).
//!
//! `KeyIndex` is a chained hash table over positions: `head[s]` is one more than the last position whose key has
//! slot `s` (0: none), `next[j]` one more than the previous position with the slot of position `j` (0: none).
//! A key's slot is its offset from the least key when the key range fits in a table of at most 4 entries per key
//! (identity mode: one probe per lookup, any row order, gaps allowed), otherwise a multiplicative hash of the
//! offset masked to a table of the next power of two at least twice the list length. The multiplier is drawn
//! from the keys themselves (a sum of a fixed hash of every key): keys chosen against one fixed multiplier
//! (every key in one chain, lookups linear in the list) do not collide under the multiplier they produce. `find` returns the LAST
//! position holding the key, so it is a function of the key (used to group equal keys).
//!
//! `KeyMap` picks the cheapest exact lookup of a key column: arithmetic when the keys are `base + row`, else a
//! `KeyIndex`, else (lists too long for `u32` positions) a linear scan.
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS, WorkerTask};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::agent::common::key_lookup::find_key;
use crate::agent::common::rounds::run_rounds;

verus! {

/// Longest list the index takes (positions are stored plus one in a `u32`).
pub const MAX_LEN: usize = 0xFFFF_FFFE;

pub const MIX: u64 = 0x9E37_79B9_7F4A_7C15;

/// The hash of an offset: high and low halves of its 128-bit product with an odd constant, xored.
pub closed spec fn mix(o: u64) -> u64 {
    let p: int = o as int * MIX as int;
    ((p / 0x1_0000_0000_0000_0000int) as u64) ^ ((p % 0x1_0000_0000_0000_0000int) as u64)
}

/// The hash of an offset under the multiplier `m`: high and low halves of the 128-bit product, xored.
pub closed spec fn mixm(m: u64, o: u64) -> u64 {
    let p: int = o as int * m as int;
    ((p / 0x1_0000_0000_0000_0000int) as u64) ^ ((p % 0x1_0000_0000_0000_0000int) as u64)
}

/// The slot of offset `o`.
pub open spec fn slot_of(ident: bool, mask: u64, mul: u64, o: u64) -> u64 {
    if ident { o } else { mixm(mul, o) & mask }
}

#[inline(always)]
pub fn mixm_exec(m: u64, o: u64) -> (r: u64)
    ensures r == mixm(m, o),
    no_unwind
{
    assert(o as int * m as int <= 0xFFFF_FFFF_FFFF_FFFFint * 0xFFFF_FFFF_FFFF_FFFFint) by (nonlinear_arith)
        requires o <= 0xFFFF_FFFF_FFFF_FFFFu64, m <= 0xFFFF_FFFF_FFFF_FFFFu64;
    let p: u128 = o as u128 * m as u128;
    let hi = (p / 0x1_0000_0000_0000_0000u128) as u64;
    let lo = (p % 0x1_0000_0000_0000_0000u128) as u64;
    hi ^ lo
}

#[inline(always)]
pub fn mix_exec(o: u64) -> (r: u64)
    ensures r == mix(o),
    no_unwind
{
    assert(o as int * MIX as int <= 0xFFFF_FFFF_FFFF_FFFFint * 0xFFFF_FFFF_FFFF_FFFFint) by (nonlinear_arith)
        requires o <= 0xFFFF_FFFF_FFFF_FFFFu64, MIX <= 0xFFFF_FFFF_FFFF_FFFFu64;
    let p: u128 = o as u128 * MIX as u128;
    let hi = (p / 0x1_0000_0000_0000_0000u128) as u64;
    let lo = (p % 0x1_0000_0000_0000_0000u128) as u64;
    hi ^ lo
}

pub proof fn lemma_and_le(x: u64, m: u64)
    ensures x & m <= m,
{
    assert(x & m <= m) by (bit_vector);
}

pub struct KeyIndex {
    head: Vec<u32>,
    next: Vec<u32>,
    kmin: i64,
    kmax: i64,
    mask: u64,
    mul: u64,
    ident: bool,
}

impl KeyIndex {
    /// The slot of position `x` of `keys`.
    pub closed spec fn sl(&self, keys: Seq<i64>, x: int) -> u64 {
        slot_of(self.ident, self.mask, self.mul, (keys[x] - self.kmin) as u64)
    }

    /// `head[s]` names the last position below `end` with slot `s` (or none has it).
    pub closed spec fn head_ok(&self, keys: Seq<i64>, s: int, end: int) -> bool {
        let h = self.head@[s] as int;
        &&& h == 0 ==> forall|x: int| 0 <= x < end ==> self.sl(keys, x) != s
        &&& h != 0 ==> h - 1 < end && self.sl(keys, h - 1) == s
            && forall|x: int| h - 1 < x < end ==> self.sl(keys, x) != s
    }

    /// `next[j]` names the last position below `j` with the slot of `j` (or none has it).
    pub closed spec fn next_ok(&self, keys: Seq<i64>, j: int) -> bool {
        let p = self.next@[j] as int;
        &&& p == 0 ==> forall|x: int| 0 <= x < j ==> self.sl(keys, x) != self.sl(keys, j)
        &&& p != 0 ==> p - 1 < j && self.sl(keys, p - 1) == self.sl(keys, j)
            && forall|x: int| p - 1 < x < j ==> self.sl(keys, x) != self.sl(keys, j)
    }

    /// Every key lies in `[kmin, kmax]` and has a slot of the table.
    pub closed spec fn range_ok(&self, keys: Seq<i64>) -> bool {
        &&& self.kmin <= self.kmax
        &&& self.head@.len() >= 1
        &&& self.ident ==> self.kmax - self.kmin < self.head@.len()
        &&& !self.ident ==> self.mask < self.head@.len()
        &&& forall|x: int| 0 <= x < keys.len() ==> self.kmin <= #[trigger] keys[x] <= self.kmax
    }

    /// The index describes `keys`.
    pub closed spec fn wf(&self, keys: Seq<i64>) -> bool {
        &&& keys.len() <= MAX_LEN
        &&& self.next@.len() == keys.len()
        &&& self.range_ok(keys)
        &&& forall|s: int| 0 <= s < self.head@.len() ==> #[trigger] self.head_ok(keys, s, keys.len() as int)
        &&& forall|j: int| 0 <= j < keys.len() ==> #[trigger] self.next_ok(keys, j)
    }

    /// The slot of key `k` in `[kmin, kmax]`.
    #[inline(always)]
    fn slot(&self, k: i64) -> (s: usize)
        requires
            self.kmin <= k <= self.kmax,
            self.kmin <= self.kmax,
            self.ident ==> self.kmax - self.kmin < self.head@.len(),
            !self.ident ==> self.mask < self.head@.len(),
        ensures
            s < self.head@.len(),
            s as int == slot_of(self.ident, self.mask, self.mul, (k - self.kmin) as u64) as int,
        no_unwind
    {
        let hl = self.head.len();
        let o = (k as i128 - self.kmin as i128) as u64;
        assert(o == (k - self.kmin) as u64);
        if self.ident {
            assert(o < hl);
            let r = o as usize;
            assert(r as int == o as int);
            r
        } else {
            let x = mixm_exec(self.mul, o);
            proof { lemma_and_le(x, self.mask); }
            let m = x & self.mask;
            assert(m < hl);
            assert(m == slot_of(self.ident, self.mask, self.mul, o));
            let r = m as usize;
            assert(r as int == m as int);
            r
        }
    }

    /// An index of the empty list.
    pub fn empty() -> (r: KeyIndex)
        ensures r.wf(Seq::<i64>::empty()),
    {
        let r = KeyIndex { head: vec![0u32; 1], next: Vec::new(), kmin: 0, kmax: 0, mask: 0, mul: MIX, ident: true };
        proof {
            assert forall|s: int| 0 <= s < r.head@.len() implies #[trigger] r.head_ok(Seq::<i64>::empty(), s, 0) by {
                assert(r.head@[s] == 0u32);
            }
        }
        r
    }

    /// The index of `keys` (`n` its length), or `None` when the list is too long.
    pub fn new(keys: &[i64], n: usize) -> (r: Option<KeyIndex>)
        requires n == keys@.len(),
        ensures
            r matches Some(ix) ==> ix.wf(keys@),
    {
        if n > MAX_LEN {
            return None;
        }
        if n == 0 {
            let e = KeyIndex::empty();
            assert(keys@ =~= Seq::<i64>::empty());
            return Some(e);
        }
        let mut kmin = keys[0];
        let mut kmax = keys[0];
        // A digest of the keys (equal keys do not cancel) that picks the multiplier.
        let mut acc: u64 = mix_exec(keys[0] as u64);
        let mut i: usize = 1;
        while i < n
            invariant
                n == keys@.len(),
                1 <= i <= n,
                kmin <= kmax,
                forall|j: int| 0 <= j < i ==> kmin <= #[trigger] keys@[j] <= kmax,
            decreases n - i,
        {
            let k = keys[i];
            if k < kmin {
                kmin = k;
            }
            if k > kmax {
                kmax = k;
            }
            acc = acc.wrapping_add(mix_exec(k as u64));
            i = i + 1;
        }
        let mul: u64 = mix_exec(acc ^ (n as u64)) | 0x8000_0000_0000_0001u64;
        // Table of the next power of two at least 2n.
        let mut t: usize = 1;
        while t < n || t - n < n
            invariant 1 <= t,
            decreases usize::MAX - t,
        {
            if t > usize::MAX / 2 {
                return None;
            }
            t = t * 2;
        }
        let span: i128 = kmax as i128 - kmin as i128 + 1;
        let ident = span <= t as i128;
        let len: usize = if ident { span as usize } else { t };
        let mask: u64 = (t - 1) as u64;
        assert(len >= 1);
        assert(ident ==> kmax - kmin < len);
        assert(!ident ==> mask < len);
        let mut head: Vec<u32> = vec![0u32; len];
        let mut next: Vec<u32> = vec![0u32; n];
        let ghost ks = keys@;
        let mut r = KeyIndex { head, next, kmin, kmax, mask, mul, ident };
        proof {
            assert forall|s: int| 0 <= s < r.head@.len() implies #[trigger] r.head@[s] == 0u32 by {
                assert(cloned(0u32, r.head@[s]));
            }
            assert forall|j: int| 0 <= j < n implies #[trigger] r.next@[j] == 0u32 by {
                assert(cloned(0u32, r.next@[j]));
            }
            assert forall|s: int| 0 <= s < r.head@.len() implies #[trigger] r.head_ok(ks, s, 0) by {}
        }
        let mut i: usize = 0;
        while i < n
            invariant
                n == keys@.len(), ks == keys@, n <= MAX_LEN,
                i <= n,
                r.next@.len() == n,
                r.head@.len() == len,
                r.kmin == kmin && r.kmax == kmax,
                r.range_ok(ks),
                forall|s: int| 0 <= s < len ==> #[trigger] r.head_ok(ks, s, i as int),
                forall|j: int| 0 <= j < i ==> #[trigger] r.next_ok(ks, j),
            decreases n - i,
        {
            let s = r.slot(keys[i]);
            assert(s as int == r.sl(ks, i as int));
            let ghost r0 = r;
            let h = r.head[s];
            r.next[i] = h;
            r.head[s] = (i + 1) as u32;
            proof {
                assert(r0.head_ok(ks, s as int, i as int));
                assert forall|x: int| 0 <= x < n implies #[trigger] r.sl(ks, x) == r0.sl(ks, x) by {}
                assert(r.next_ok(ks, i as int));
                assert forall|j: int| 0 <= j < i + 1 implies #[trigger] r.next_ok(ks, j) by {
                    if j < i {
                        assert(r0.next_ok(ks, j));
                        assert(r.next@[j] == r0.next@[j]);
                    }
                }
                assert forall|s2: int| 0 <= s2 < len implies #[trigger] r.head_ok(ks, s2, i + 1) by {
                    if s2 != s as int {
                        assert(r0.head_ok(ks, s2, i as int));
                        assert(r.head@[s2] == r0.head@[s2]);
                    }
                }
            }
            i = i + 1;
        }
        Some(r)
    }

    /// The last position of `keys` holding `k`, or `None` when no position holds it.
    pub fn find(&self, keys: &[i64], k: i64) -> (r: Option<usize>)
        requires self.wf(keys@),
        ensures
            r matches Some(j) ==> j < keys@.len() && keys@[j as int] == k
                && forall|x: int| j < x < keys@.len() ==> keys@[x] != k,
            r is None ==> forall|x: int| 0 <= x < keys@.len() ==> keys@[x] != k,
        no_unwind
    {
        let ghost n = keys@.len() as int;
        if k < self.kmin || k > self.kmax {
            return None;
        }
        let s = self.slot(k);
        let ghost sk = s as u64;
        proof {
            assert(self.head_ok(keys@, s as int, n));
            // Every position holding `k` has the slot `s`.
            assert forall|x: int| 0 <= x < n && keys@[x] == k implies self.sl(keys@, x) == sk by {}
        }
        let mut h = self.head[s];
        loop
            invariant
                self.wf(keys@),
                n == keys@.len(),
                s < self.head@.len(),
                forall|x: int| 0 <= x < n && keys@[x] == k ==> self.sl(keys@, x) == sk,
                h != 0 ==> h - 1 < n && self.sl(keys@, h - 1) == sk,
                forall|x: int| (if h == 0 { 0 } else { h as int }) <= x < n && self.sl(keys@, x) == sk ==> keys@[x] != k,
            decreases h,
        {
            if h == 0 {
                return None;
            }
            let j = (h - 1) as usize;
            if keys[j] == k {
                return Some(j);
            }
            proof { assert(self.next_ok(keys@, j as int)); }
            h = self.next[j];
        }
    }
    /// `find` over a key vector (`Vec::as_slice` may unwind, `find` must not).
    pub fn find_vec(&self, keys: &Vec<i64>, k: i64) -> (r: Option<usize>)
        requires self.wf(keys@),
        ensures
            r matches Some(j) ==> j < keys@.len() && keys@[j as int] == k
                && forall|x: int| j < x < keys@.len() ==> keys@[x] != k,
            r is None ==> forall|x: int| 0 <= x < keys@.len() ==> keys@[x] != k,
        no_unwind
    {
        let ghost n = keys@.len() as int;
        if k < self.kmin || k > self.kmax {
            return None;
        }
        let s = self.slot(k);
        let ghost sk = s as u64;
        proof {
            assert(self.head_ok(keys@, s as int, n));
            // Every position holding `k` has the slot `s`.
            assert forall|x: int| 0 <= x < n && keys@[x] == k implies self.sl(keys@, x) == sk by {}
        }
        let mut h = self.head[s];
        loop
            invariant
                self.wf(keys@),
                n == keys@.len(),
                s < self.head@.len(),
                forall|x: int| 0 <= x < n && keys@[x] == k ==> self.sl(keys@, x) == sk,
                h != 0 ==> h - 1 < n && self.sl(keys@, h - 1) == sk,
                forall|x: int| (if h == 0 { 0 } else { h as int }) <= x < n && self.sl(keys@, x) == sk ==> keys@[x] != k,
            decreases h,
        {
            if h == 0 {
                return None;
            }
            let j = (h - 1) as usize;
            if keys[j] == k {
                return Some(j);
            }
            proof { assert(self.next_ok(keys@, j as int)); }
            h = self.next[j];
        }
    }
}

/// An exact lookup of a key column: `keys[b] == base + b` (`dense`), else an index, else a linear scan.
pub struct KeyMap {
    dense: bool,
    base: i64,
    indexed: bool,
    idx: KeyIndex,
}

impl KeyMap {
    pub closed spec fn wf(&self, keys: Seq<i64>) -> bool {
        &&& self.dense ==> forall|b: int| 0 <= b < keys.len() ==> #[trigger] keys[b] == self.base + b
        &&& !self.dense && self.indexed ==> self.idx.wf(keys)
    }

    /// The map of keys that are `base + b`.
    pub fn new_dense(Ghost(keys): Ghost<Seq<i64>>, base: i64) -> (m: KeyMap)
        requires forall|b: int| 0 <= b < keys.len() ==> #[trigger] keys[b] == base + b,
        ensures m.wf(keys),
    {
        KeyMap { dense: true, base, indexed: false, idx: KeyIndex::empty() }
    }

    /// The map of any key column (`n` its length), indexed when it is long enough to matter.
    pub fn new_indexed(keys: &[i64], n: usize) -> (m: KeyMap)
        requires n == keys@.len(),
        ensures m.wf(keys@),
    {
        if n <= 8 {
            return KeyMap { dense: false, base: 0, indexed: false, idx: KeyIndex::empty() };
        }
        match KeyIndex::new(keys, n) {
            Some(ix) => KeyMap { dense: false, base: 0, indexed: true, idx: ix },
            None => KeyMap { dense: false, base: 0, indexed: false, idx: KeyIndex::empty() },
        }
    }

    /// The map of any key column: dense when its keys are `keys[0] + b`, else indexed.
    pub fn new(keys: &[i64], n: usize) -> (m: KeyMap)
        requires n == keys@.len(),
        ensures m.wf(keys@),
    {
        if n == 0 {
            return KeyMap::new_indexed(keys, n);
        }
        let base = keys[0];
        let mut b: usize = 0;
        while b < n
            invariant
                n == keys@.len(),
                b <= n,
                forall|x: int| 0 <= x < b ==> #[trigger] keys@[x] == base + x,
            decreases n - b,
        {
            if keys[b] as i128 != base as i128 + b as i128 {
                return KeyMap::new_indexed(keys, n);
            }
            b = b + 1;
        }
        KeyMap::new_dense(Ghost(keys@), base)
    }

    /// Some position holding `k`, or `None` when no position holds it (`n` is the length of `keys`).
    pub fn find(&self, keys: &[i64], n: usize, k: i64) -> (r: Option<usize>)
        requires self.wf(keys@), n == keys@.len(),
        ensures
            r matches Some(b) ==> b < keys@.len() && keys@[b as int] == k,
            r is None ==> forall|b: int| 0 <= b < keys@.len() ==> keys@[b] != k,
        no_unwind
    {
        if self.dense {
            let off: i128 = k as i128 - self.base as i128;
            if 0 <= off && off < n as i128 {
                proof { assert(keys@[off as int] == self.base + off); }
                Some(off as usize)
            } else {
                proof {
                    assert forall|b: int| 0 <= b < keys@.len() implies keys@[b] != k by {
                        assert(keys@[b] == self.base + b);
                    }
                }
                None
            }
        } else if self.indexed {
            self.idx.find(keys, k)
        } else {
            find_key(keys, n, k)
        }
    }
}

/// The partition of key `k` among `pmask + 1` partitions (bits 40.. of the fixed hash; the `KeyIndex` of a
/// partition hashes with its own multiplier).
pub open spec fn part_of(pmask: u64, k: i64) -> u64 {
    (mix(k as u64) >> 40u64) & pmask
}

fn part_of_exec(pmask: u64, k: i64) -> (r: u64)
    ensures r == part_of(pmask, k), r <= pmask,
    no_unwind
{
    proof { lemma_and_le(mix(k as u64) >> 40u64, pmask); }
    (mix_exec(k as u64) >> 40u64) & pmask
}

/// The flagged rows of one partition: their keys, their rows, and an index of their keys.
pub struct FlagPart {
    pub idx: KeyIndex,
    pub rkeys: Vec<i64>,
    pub rrows: Vec<usize>,
}

impl FlagPart {
    pub open spec fn wf(&self, keys: Seq<i64>) -> bool {
        &&& self.idx.wf(self.rkeys@)
        &&& self.rrows@.len() == self.rkeys@.len()
        &&& forall|j: int| 0 <= j < self.rrows@.len() ==> (#[trigger] self.rrows@[j]) < keys.len()
            && keys[self.rrows@[j] as int] == self.rkeys@[j]
    }
}

/// Row `b` is listed in `pt`.
pub open spec fn listed(pt: FlagPart, b: int) -> bool {
    exists|j: int| 0 <= j < pt.rrows@.len() && pt.rrows@[j] == b
}

/// An exact lookup of a key column restricted to the flagged rows: arithmetic when the keys are `base + b` (any
/// row), else one `KeyIndex` per partition of the flagged rows' keys (a miss means no flagged row holds the key;
/// the partitions are indexed in parallel), else a linear scan.
pub struct FlagMap {
    dense: bool,
    base: i64,
    indexed: bool,
    pmask: u64,
    parts: Vec<FlagPart>,
}

/// The keys and rows of the flagged rows of `[lo, hi)`, in row order.
fn flagged_range(keys: &[i64], n: usize, flags: &Vec<bool>, lo: usize, hi: usize, cap: usize) -> (r: (Vec<i64>, Vec<usize>))
    requires n == keys@.len(), flags@.len() == n, lo <= hi <= n,
    ensures
        r.1@.len() == r.0@.len(),
        forall|j: int| 0 <= j < r.1@.len() ==> lo <= (#[trigger] r.1@[j]) < hi && keys@[r.1@[j] as int] == r.0@[j],
        forall|x: int| lo <= x < hi && #[trigger] flags@[x] ==> exists|j: int| 0 <= j < r.1@.len() && r.1@[j] == x,
{
    let c = if cap < hi - lo { cap } else { hi - lo };
    let mut rkeys: Vec<i64> = Vec::with_capacity(c);
    let mut rrows: Vec<usize> = Vec::with_capacity(c);
    let mut b: usize = lo;
    while b < hi
        invariant
            n == keys@.len(), flags@.len() == n, lo <= b <= hi, hi <= n,
            rrows@.len() == rkeys@.len(),
            forall|j: int| 0 <= j < rrows@.len() ==> lo <= (#[trigger] rrows@[j]) < b && keys@[rrows@[j] as int] == rkeys@[j],
            forall|x: int| lo <= x < b && #[trigger] flags@[x] ==> exists|j: int| 0 <= j < rrows@.len() && rrows@[j] == x,
        decreases hi - b,
    {
        if flags[b] {
            let ghost r0 = rrows@;
            rkeys.push(keys[b]);
            rrows.push(b);
            proof {
                assert forall|x: int| lo <= x < b + 1 && #[trigger] flags@[x] implies exists|j: int| 0 <= j < rrows@.len() && rrows@[j] == x by {
                    if x < b {
                        let j = choose|j: int| 0 <= j < r0.len() && r0[j] == x;
                        assert(rrows@[j] == x);
                    } else {
                        assert(rrows@[r0.len() as int] == x);
                    }
                }
            }
        }
        b = b + 1;
    }
    (rkeys, rrows)
}

/// A task that lists the flagged rows of `[lo, hi)` (keys and rows, in row order).
pub struct RangeFlag {
    pub skeys: &'static [i64],
    pub flags: Arc<Vec<bool>>,
    pub n: usize,
    pub lo: usize,
    pub hi: usize,
}

impl WorkerTask for RangeFlag {
    type Output = (Vec<i64>, Vec<usize>);

    open spec fn pre(&self) -> bool {
        &&& self.skeys@.len() == self.n
        &&& self.flags@.len() == self.n
        &&& self.lo <= self.hi <= self.n
    }

    open spec fn post(&self, r: (Vec<i64>, Vec<usize>)) -> bool {
        &&& r.1@.len() == r.0@.len()
        &&& forall|j: int| 0 <= j < r.1@.len() ==> self.lo <= (#[trigger] r.1@[j]) < self.hi && self.skeys@[r.1@[j] as int] == r.0@[j]
        &&& forall|x: int| self.lo <= x < self.hi && #[trigger] self.flags@[x] ==> exists|j: int| 0 <= j < r.1@.len() && r.1@[j] == x
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (r: (Vec<i64>, Vec<usize>)) {
        let RangeFlag { skeys, flags, n, lo, hi } = self;
        let fl: &Vec<bool> = &*flags;
        // Room for every row of the range: pages that are never written are never touched.
        flagged_range(skeys, n, fl, lo, hi, hi - lo)
    }
}

/// A task that builds partition `p`: the flagged rows (of the lists `rkeys`, `rrows`) whose key falls in it, and
/// their index.
pub struct PartBuild {
    pub skeys: &'static [i64],
    pub rkeys: Arc<Vec<i64>>,
    pub rrows: Arc<Vec<usize>>,
    pub p: u64,
    pub pmask: u64,
}

impl WorkerTask for PartBuild {
    type Output = Option<FlagPart>;

    open spec fn pre(&self) -> bool {
        &&& self.rrows@.len() == self.rkeys@.len()
        &&& forall|j: int| 0 <= j < self.rrows@.len() ==> (#[trigger] self.rrows@[j]) < self.skeys@.len()
            && self.skeys@[self.rrows@[j] as int] == self.rkeys@[j]
        &&& self.pmask < 64
    }

    open spec fn post(&self, r: Option<FlagPart>) -> bool {
        r matches Some(pt) ==> {
            &&& pt.wf(self.skeys@)
            &&& forall|j: int| 0 <= j < self.rrows@.len() && part_of(self.pmask, #[trigger] self.rkeys@[j]) == self.p
                ==> listed(pt, self.rrows@[j] as int)
        }
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.p, self.p)
    }

    fn run(self) -> (r: Option<FlagPart>) {
        let PartBuild { skeys, rkeys, rrows, p, pmask } = self;
        let ks: &Vec<i64> = &*rkeys;
        let rs: &Vec<usize> = &*rrows;
        let n = ks.len();
        // A partition's share of the flagged rows, with a quarter more room (more grows the vectors).
        let share = n / ((pmask as usize) + 1);
        let cap = if share < 0x1000_0000 { share + share / 4 + 16 } else { share };
        let mut pk: Vec<i64> = Vec::with_capacity(cap);
        let mut pr: Vec<usize> = Vec::with_capacity(cap);
        let mut j: usize = 0;
        while j < n
            invariant
                n == ks@.len(), rs@.len() == n, j <= n,
                forall|i: int| 0 <= i < n ==> (#[trigger] rs@[i]) < skeys@.len() && skeys@[rs@[i] as int] == ks@[i],
                pr@.len() == pk@.len(),
                forall|i: int| 0 <= i < pr@.len() ==> (#[trigger] pr@[i]) < skeys@.len() && skeys@[pr@[i] as int] == pk@[i],
                forall|i: int| 0 <= i < j && part_of(pmask, #[trigger] ks@[i]) == p
                    ==> exists|y: int| 0 <= y < pr@.len() && pr@[y] == rs@[i],
            decreases n - j,
        {
            let k = ks[j];
            if part_of_exec(pmask, k) == p {
                let ghost r0 = pr@;
                pk.push(k);
                pr.push(rs[j]);
                proof {
                    assert forall|i: int| 0 <= i < j + 1 && part_of(pmask, #[trigger] ks@[i]) == p
                        implies exists|y: int| 0 <= y < pr@.len() && pr@[y] == rs@[i] by {
                        if i < j {
                            let y = choose|y: int| 0 <= y < r0.len() && r0[y] == rs@[i];
                            assert(pr@[y] == rs@[i]);
                        } else {
                            assert(pr@[r0.len() as int] == rs@[i]);
                        }
                    }
                }
            }
            j = j + 1;
        }
        let m = pk.len();
        match KeyIndex::new(pk.as_slice(), m) {
            Some(ix) => {
                let pt = FlagPart { idx: ix, rkeys: pk, rrows: pr };
                proof {
                    assert forall|i: int| 0 <= i < n && part_of(pmask, #[trigger] ks@[i]) == p implies listed(pt, rs@[i] as int) by {
                        let y = choose|y: int| 0 <= y < pr@.len() && pr@[y] == rs@[i];
                        assert(pt.rrows@[y] == rs@[i]);
                    }
                }
                Some(pt)
            },
            None => None,
        }
    }
}

/// Appending the flagged rows of `[lo, hi)` to those of `[0, lo)` gives those of `[0, hi)`.
proof fn lemma_append_flagged(keys: Seq<i64>, flags: Seq<bool>, n: int, q0: Seq<usize>, k0: Seq<i64>, ov: Seq<usize>,
    kv: Seq<i64>, lo: int, hi: int)
    requires
        q0.len() == k0.len(), ov.len() == kv.len(), hi <= n,
        forall|j: int| 0 <= j < q0.len() ==> (#[trigger] q0[j]) < n && keys[q0[j] as int] == k0[j],
        forall|j: int| 0 <= j < ov.len() ==> lo <= (#[trigger] ov[j]) < hi && keys[ov[j] as int] == kv[j],
        forall|x: int| 0 <= x < lo && #[trigger] flags[x] ==> exists|j: int| 0 <= j < q0.len() && q0[j] == x,
        forall|x: int| lo <= x < hi && #[trigger] flags[x] ==> exists|j: int| 0 <= j < ov.len() && ov[j] == x,
    ensures
        (q0 + ov).len() == (k0 + kv).len(),
        forall|j: int| 0 <= j < (q0 + ov).len() ==> (#[trigger] (q0 + ov)[j]) < n && keys[(q0 + ov)[j] as int] == (k0 + kv)[j],
        forall|x: int| 0 <= x < hi && #[trigger] flags[x] ==> exists|j: int| 0 <= j < (q0 + ov).len() && (q0 + ov)[j] == x,
{
    let rr = q0 + ov;
    let rk = k0 + kv;
    assert forall|j: int| 0 <= j < rr.len() implies (#[trigger] rr[j]) < n && keys[rr[j] as int] == rk[j] by {
        if j >= q0.len() {
            assert(rr[j] == ov[j - q0.len()]);
            assert(rk[j] == kv[j - q0.len()]);
        } else {
            assert(rr[j] == q0[j]);
            assert(rk[j] == k0[j]);
        }
    }
    assert forall|x: int| 0 <= x < hi && #[trigger] flags[x] implies exists|j: int| 0 <= j < rr.len() && rr[j] == x by {
        if x < lo {
            let j = choose|j: int| 0 <= j < q0.len() && q0[j] == x;
            assert(rr[j] == x);
        } else {
            let j = choose|j: int| 0 <= j < ov.len() && ov[j] == x;
            assert(rr[q0.len() + j] == x);
        }
    }
}

/// The flagged rows of `[0, n)` (keys and rows), listed by one task per range of rows.
#[verifier::rlimit(40)]
fn par_flagged(keys: &'static [i64], n: usize, flags: &Arc<Vec<bool>>, cap: usize, workers: usize, dispatch: &mut Dispatch)
    -> (r: Result<(Vec<i64>, Vec<usize>), WorkerFailure>)
    requires n == keys@.len(), flags@.len() == n, 1 <= workers <= MAX_WORKERS,
    ensures
        r matches Ok(o) ==> {
            &&& o.1@.len() == o.0@.len()
            &&& forall|j: int| 0 <= j < o.1@.len() ==> (#[trigger] o.1@[j]) < n && keys@[o.1@[j] as int] == o.0@[j]
            &&& forall|x: int| 0 <= x < n && #[trigger] flags@[x] ==> exists|j: int| 0 <= j < o.1@.len() && o.1@[j] == x
        },
{
    // One task per 32768 rows at least, at most one per worker.
    let nt = if n / 0x8000 < workers { if n / 0x8000 == 0 { 1 } else { n / 0x8000 } } else { workers };
    let chunk = if n / nt == 0 { 1 } else { n / nt };
    let mut tasks: Vec<RangeFlag> = Vec::new();
    let mut lo: usize = 0;
    let mut t: usize = 0;
    while t < nt
        invariant
            n == keys@.len(), flags@.len() == n,
            t <= nt, lo <= n, tasks@.len() == t,
            t == nt ==> lo == n,
            forall|i: int| 0 <= i < t ==> (#[trigger] tasks@[i]).pre() && tasks@[i].skeys == keys && tasks@[i].flags == *flags
                && tasks@[i].n == n,
            forall|i: int| 0 < i < t ==> (#[trigger] tasks@[i]).lo == tasks@[i - 1].hi,
            t > 0 ==> tasks@[0].lo == 0 && tasks@[t - 1].hi == lo,
            t == 0 ==> lo == 0,
        decreases nt - t,
    {
        let hi = if t + 1 == nt { n } else if n - lo > chunk { lo + chunk } else { n };
        let ghost t0 = tasks@;
        tasks.push(RangeFlag { skeys: keys, flags: flags.clone(), n, lo, hi });
        proof {
            assert forall|i: int| 0 <= i < t + 1 implies (#[trigger] tasks@[i]).pre() && tasks@[i].skeys == keys
                && tasks@[i].flags == *flags && tasks@[i].n == n by {
                if i < t { assert(tasks@[i] == t0[i]); }
            }
            assert forall|i: int| 0 < i < t + 1 implies (#[trigger] tasks@[i]).lo == tasks@[i - 1].hi by {
                if i < t { assert(tasks@[i] == t0[i]); assert(tasks@[i - 1] == t0[i - 1]); }
            }
        }
        lo = hi;
        t = t + 1;
    }
    let ghost tg = tasks@;
    let outs = match run_rounds(tasks, workers, dispatch) {
        Ok(o) => o,
        Err(e) => return Err(e),
    };
    let ghost og = outs@;
    let mut rest = outs;
    let mut rk: Vec<i64> = Vec::with_capacity(cap);
    let mut rr: Vec<usize> = Vec::with_capacity(cap);
    let mut i: usize = 0;
    while rest.len() > 0
        invariant
            n == keys@.len(), flags@.len() == n,
            og.len() == nt, tg.len() == nt, 1 <= nt,
            i + rest@.len() == nt,
            forall|x: int| 0 <= x < rest@.len() ==> #[trigger] rest@[x] == og[i + x],
            forall|x: int| 0 <= x < nt ==> (#[trigger] tg[x]).post(og[x]) && tg[x].pre() && tg[x].skeys == keys
                && tg[x].flags == *flags && tg[x].n == n,
            forall|x: int| 0 < x < nt ==> (#[trigger] tg[x]).lo == tg[x - 1].hi,
            tg[0].lo == 0, tg[nt - 1].hi == n,
            rr@.len() == rk@.len(),
            forall|j: int| 0 <= j < rr@.len() ==> (#[trigger] rr@[j]) < n && keys@[rr@[j] as int] == rk@[j],
            forall|x: int| 0 <= x < (if i == 0 { 0 } else { tg[i - 1].hi as int }) && #[trigger] flags@[x]
                ==> exists|j: int| 0 <= j < rr@.len() && rr@[j] == x,
        decreases rest@.len(),
    {
        let ghost r0 = rest@;
        let o = rest.remove(0);
        assert(o == og[i as int]);
        let ghost task = tg[i as int];
        let (mut ok, mut orow) = o;
        let ghost k0 = rk@;
        let ghost q0 = rr@;
        let ghost ov = orow@;
        let ghost kv = ok@;
        rk.append(&mut ok);
        rr.append(&mut orow);
        proof {
            assert(rr@ =~= q0 + ov);
            assert(rk@ =~= k0 + kv);
            assert forall|x: int| 0 <= x < rest@.len() implies #[trigger] rest@[x] == og[i + 1 + x] by {
                assert(rest@[x] == r0[x + 1]);
            }
            if i > 0 { assert(task.lo == tg[i - 1].hi); }
            lemma_append_flagged(keys@, flags@, n as int, q0, k0, ov, kv, task.lo as int, task.hi as int);
        }
        i = i + 1;
    }
    Ok((rk, rr))
}

proof fn lemma_and_zero(x: u64)
    ensures x & 0u64 == 0u64,
{
    assert(x & 0u64 == 0u64) by (bit_vector);
}

impl FlagMap {
    pub closed spec fn wf(&self, keys: Seq<i64>, flags: Seq<bool>) -> bool {
        &&& flags.len() == keys.len()
        &&& self.dense ==> forall|b: int| 0 <= b < keys.len() ==> #[trigger] keys[b] == self.base + b
        &&& !self.dense && self.indexed ==> {
            &&& self.parts@.len() == self.pmask + 1
            &&& forall|p: int| 0 <= p < self.parts@.len() ==> (#[trigger] self.parts@[p]).wf(keys)
            &&& forall|b: int| 0 <= b < keys.len() && #[trigger] flags[b] ==> listed(self.parts@[part_of(self.pmask, keys[b]) as int], b)
        }
    }

    /// The map of keys that are `base + b`.
    pub fn new_dense(Ghost(keys): Ghost<Seq<i64>>, Ghost(flags): Ghost<Seq<bool>>, base: i64) -> (m: FlagMap)
        requires
            forall|b: int| 0 <= b < keys.len() ==> #[trigger] keys[b] == base + b,
            flags.len() == keys.len(),
        ensures m.wf(keys, flags),
    {
        FlagMap { dense: true, base, indexed: false, pmask: 0, parts: Vec::new() }
    }

    /// The map of the flagged rows of any key column (`n` its length; `nflag` a guess of the flagged rows): with
    /// more than one worker and many flagged rows, the flagged rows are listed by row ranges in parallel, then
    /// split into one partition per worker (a power of two, at most 64), each collected and indexed by its own task.
    pub fn new_flagged(keys: &'static [i64], n: usize, flags: &Arc<Vec<bool>>, nflag: usize, workers: usize, dispatch: &mut Dispatch)
        -> (r: Result<FlagMap, WorkerFailure>)
        requires n == keys@.len(), flags@.len() == n, 1 <= workers <= MAX_WORKERS,
        ensures r matches Ok(m) ==> m.wf(keys@, flags@),
    {
        let par = workers > 1 && nflag >= 0x8000;
        let (rkeys, rrows) = if par {
            match par_flagged(keys, n, flags, nflag, workers, dispatch) {
                Ok(o) => o,
                Err(e) => return Err(e),
            }
        } else {
            let fl: &Vec<bool> = &*flags;
            flagged_range(keys, n, fl, 0, n, nflag)
        };
        let nk = rkeys.len();
        if nk > MAX_LEN {
            return Ok(FlagMap { dense: false, base: 0, indexed: false, pmask: 0, parts: Vec::new() });
        }
        if !par {
            // One partition (`part_of(0, k) == 0`).
            return match KeyIndex::new(rkeys.as_slice(), nk) {
                Some(ix) => {
                    let pt = FlagPart { idx: ix, rkeys, rrows };
                    let mut parts: Vec<FlagPart> = Vec::new();
                    parts.push(pt);
                    let m = FlagMap { dense: false, base: 0, indexed: true, pmask: 0, parts };
                    proof {
                        assert(m.parts@[0] == pt);
                        assert forall|b: int| 0 <= b < keys@.len() && #[trigger] flags@[b] implies listed(m.parts@[part_of(0u64, keys@[b]) as int], b) by {
                            lemma_and_zero(mix(keys@[b] as u64) >> 40u64);
                            let j = choose|j: int| 0 <= j < rrows@.len() && rrows@[j] == b;
                            assert(pt.rrows@[j] == b);
                        }
                    }
                    Ok(m)
                },
                None => Ok(FlagMap { dense: false, base: 0, indexed: false, pmask: 0, parts: Vec::new() }),
            };
        }
        // Every partition task reads all the flagged rows: about one partition per 16384 of them (a power of two,
        // at most the workers and 64).
        let want: u64 = if nk / 0x4000 < workers { (nk / 0x4000) as u64 } else { workers as u64 };
        let mut np: u64 = 1;
        while np <= 32 && np * 2 <= want
            invariant 1 <= np <= 64,
            decreases 64 - np,
        {
            np = np * 2;
        }
        let pmask = np - 1;
        let rk = Arc::new(rkeys);
        let rr = Arc::new(rrows);
        let mut tasks: Vec<PartBuild> = Vec::new();
        let mut p: u64 = 0;
        while p < np
            invariant
                n == keys@.len(),
                p <= np <= 64, pmask == np - 1,
                tasks@.len() == p,
                rr@.len() == rk@.len(),
                forall|j: int| 0 <= j < rr@.len() ==> (#[trigger] rr@[j]) < n && keys@[rr@[j] as int] == rk@[j],
                forall|i: int| 0 <= i < p ==> (#[trigger] tasks@[i]).pre() && tasks@[i].p == i && tasks@[i].pmask == pmask
                    && tasks@[i].skeys == keys && tasks@[i].rkeys == rk && tasks@[i].rrows == rr,
            decreases np - p,
        {
            let t = PartBuild { skeys: keys, rkeys: rk.clone(), rrows: rr.clone(), p, pmask };
            let ghost t0 = tasks@;
            tasks.push(t);
            proof {
                assert forall|i: int| 0 <= i < p + 1 implies (#[trigger] tasks@[i]).pre() && tasks@[i].p == i && tasks@[i].pmask == pmask
                    && tasks@[i].skeys == keys && tasks@[i].rkeys == rk && tasks@[i].rrows == rr by {
                    if i < p { assert(tasks@[i] == t0[i]); }
                }
            }
            p = p + 1;
        }
        let ghost tg = tasks@;
        let outs = match run_rounds(tasks, workers, dispatch) {
            Ok(o) => o,
            Err(e) => return Err(e),
        };
        let ghost og = outs@;
        let mut rest = outs;
        let mut parts: Vec<FlagPart> = Vec::new();
        while rest.len() > 0
            invariant
                n == keys@.len(), flags@.len() == n,
                og.len() == np, tg.len() == np, pmask == np - 1,
                parts@.len() + rest@.len() == np,
                forall|i: int| 0 <= i < rest@.len() ==> #[trigger] rest@[i] == og[parts@.len() + i],
                forall|i: int| 0 <= i < np ==> (#[trigger] tg[i]).post(og[i]) && tg[i].p == i && tg[i].pmask == pmask
                    && tg[i].skeys == keys && tg[i].rkeys == rk && tg[i].rrows == rr,
                forall|i: int| 0 <= i < parts@.len() ==> og[i] == Some(#[trigger] parts@[i]),
            decreases rest@.len(),
        {
            let ghost r0 = rest@;
            let ghost d0 = parts@.len();
            let o = rest.remove(0);
            assert(o == og[d0 as int]);
            match o {
                Some(pt) => {
                    parts.push(pt);
                    proof {
                        assert forall|i: int| 0 <= i < rest@.len() implies #[trigger] rest@[i] == og[parts@.len() + i] by {
                            assert(rest@[i] == r0[i + 1]);
                        }
                        assert forall|i: int| 0 <= i < parts@.len() implies og[i] == Some(#[trigger] parts@[i]) by {
                            if i == d0 { assert(parts@[i] == pt); }
                        }
                    }
                },
                None => {
                    return Ok(FlagMap { dense: false, base: 0, indexed: false, pmask: 0, parts: Vec::new() });
                },
            }
        }
        let m = FlagMap { dense: false, base: 0, indexed: true, pmask, parts };
        proof {
            assert forall|q: int| 0 <= q < m.parts@.len() implies (#[trigger] m.parts@[q]).wf(keys@) by {
                assert(tg[q].post(og[q]));
                assert(og[q] == Some(m.parts@[q]));
            }
            assert forall|b: int| 0 <= b < keys@.len() && #[trigger] flags@[b] implies listed(m.parts@[part_of(pmask, keys@[b]) as int], b) by {
                let j = choose|j: int| 0 <= j < rr@.len() && rr@[j] == b;
                let q = part_of(pmask, keys@[b]) as int;
                lemma_and_le(mix(keys@[b] as u64) >> 40u64, pmask);
                assert(rk@[j] == keys@[b]);
                assert(tg[q].post(og[q]));
                assert(og[q] == Some(m.parts@[q]));
                assert(part_of(tg[q].pmask, tg[q].rkeys@[j]) == tg[q].p);
            }
        }
        Ok(m)
    }

    /// A row holding `k`, or `None` when no flagged row holds it (`n` is the length of `keys`). The arithmetic
    /// case is inlined into the scan loops; the indexed case is a call.
    #[inline(always)]
    pub fn find(&self, keys: &[i64], n: usize, k: i64, Ghost(flags): Ghost<Seq<bool>>) -> (r: Option<usize>)
        requires self.wf(keys@, flags), n == keys@.len(),
        ensures
            r matches Some(b) ==> b < keys@.len() && keys@[b as int] == k,
            r is None ==> forall|b: int| 0 <= b < keys@.len() && keys@[b] == k ==> !flags[b],
        no_unwind
    {
        if self.dense {
            let off: i128 = k as i128 - self.base as i128;
            if 0 <= off && off < n as i128 {
                proof { assert(keys@[off as int] == self.base + off); }
                Some(off as usize)
            } else {
                proof {
                    assert forall|b: int| 0 <= b < keys@.len() && keys@[b] == k implies !flags[b] by {
                        assert(keys@[b] == self.base + b);
                    }
                }
                None
            }
        } else {
            self.find_sparse(keys, n, k, Ghost(flags))
        }
    }

    #[inline(never)]
    fn find_sparse(&self, keys: &[i64], n: usize, k: i64, Ghost(flags): Ghost<Seq<bool>>) -> (r: Option<usize>)
        requires self.wf(keys@, flags), n == keys@.len(), !self.dense,
        ensures
            r matches Some(b) ==> b < keys@.len() && keys@[b as int] == k,
            r is None ==> forall|b: int| 0 <= b < keys@.len() && keys@[b] == k ==> !flags[b],
        no_unwind
    {
        if self.indexed {
            let pv = part_of_exec(self.pmask, k);
            let np = self.parts.len();
            assert(np as int == self.pmask + 1);
            assert((pv as int) < (np as int));
            let p = pv as usize;
            assert(p as int == pv as int);
            let pt: &FlagPart = &self.parts[p];
            proof { assert(pt.wf(keys@)); }
            match pt.idx.find_vec(&pt.rkeys, k) {
                Some(j) => {
                    let b = pt.rrows[j];
                    Some(b)
                },
                None => {
                    proof {
                        assert forall|b: int| 0 <= b < keys@.len() && keys@[b] == k implies !flags[b] by {
                            if flags[b] {
                                assert(self.parts@[p as int] == *pt);
                                assert(part_of(self.pmask, keys@[b]) == pv);
                                assert(listed(self.parts@[part_of(self.pmask, keys@[b]) as int], b));
                                let j = choose|j: int| 0 <= j < pt.rrows@.len() && pt.rrows@[j] == b;
                                assert(pt.rkeys@[j] == k);
                            }
                        }
                    }
                    None
                },
            }
        } else {
            find_key(keys, n, k)
        }
    }
}

} // verus!
