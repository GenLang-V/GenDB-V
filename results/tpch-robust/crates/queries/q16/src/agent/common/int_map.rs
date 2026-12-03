//! A hash map from `i64` keys to `u32` values with complete lookups, for lookups from worker tasks (`find`,
//! `no_unwind`) after a build by one task (`insert`).
//!
//! Layout: slot `p` holds the key `keys[p]` and `vals[p]`, which is `0` (empty) or `value + 1`. A key's home slot is
//! `key_hash(dense, seed, k) & mask`: with `dense` the key's own low bits (so `mask + 1` consecutive keys take
//! distinct home slots), otherwise a mix of the key under the map's seed. Linear probing never wraps: the table has
//! `2 * (mask + 1)` slots, so a probe path runs from the home slot towards the end. Invariant (`wf`): the keys of
//! occupied slots are distinct, and every slot between a key's home and its slot is occupied, so a lookup that
//! meets an empty slot (or the end) has seen every slot the key could occupy. An insertion that finds no empty slot
//! before the end fails and leaves the map unchanged.
//!
//! Dense maps (`dense`) hold keys of one run `lo ..= lo + mask` of consecutive values and no key array: slot
//! `k - lo` holds `vals` of key `k` (`0`: absent), so a map costs 4 bytes per key of the run.
//!
//! Filter: a bit set `filt` with the bit `fpos(k)` of every key held (dense maps: one bit per home slot, exact;
//! mixed maps: about eight bits per entry), so a lookup of an absent key usually reads one bit of a small array
//! instead of the slots.
use vstd::prelude::*;
use crate::agent::common::bitset::*;

verus! {

/// `find`'s answer for an absent key.
pub const NONE: u32 = 0xFFFF_FFFF;

/// The multipliers of the mix (odd constants with well-spread bits).
pub const MIX: u64 = 0x9E37_79B9_7F4A_7C15;
pub const MIX2: u64 = 0xBF58_476D_1CE4_E5B9;

/// The mixed bits of a key under a seed: `k ^ seed`, multiplied, folded, multiplied again and folded, so every
/// bit of the key and of the seed reaches every bit of the result. The seed comes from the data of the call (a
/// digest of all keys), so no fixed key set collides under every seed.
pub open spec fn mix_spec(k: i64, seed: u64) -> u64 {
    let x = ((k as u64) ^ seed).wrapping_mul(MIX);
    let y = (x ^ (x >> 32u64)).wrapping_mul(MIX2);
    y ^ (y >> 29u64)
}

/// The hash of a key: its own bits (`dense`) or its mix.
pub open spec fn key_hash(dense: bool, seed: u64, k: i64) -> u64 {
    if dense { k as u64 } else { mix_spec(k, seed) }
}

/// The bits a key's filter position comes from: in a mixed map bits 16 and up of the mix, below the partition bits
/// (48 and up, `key_index`), which are the same for every key of one map.
pub open spec fn fhash(dense: bool, seed: u64, k: i64) -> u64 {
    if dense { k as u64 } else { mix_spec(k, seed) >> 16u64 }
}

pub fn mix_exec(k: i64, seed: u64) -> (r: u64)
    ensures r == mix_spec(k, seed),
    no_unwind
{
    let x = ((k as u64) ^ seed).wrapping_mul(MIX);
    let y = (x ^ (x >> 32u64)).wrapping_mul(MIX2);
    y ^ (y >> 29u64)
}

pub fn key_hash_exec(dense: bool, seed: u64, k: i64) -> (r: u64)
    ensures r == key_hash(dense, seed, k),
    no_unwind
{
    if dense { k as u64 } else { mix_exec(k, seed) }
}

/// A digest of keys for a seed: two sums of differently mixed keys (each partial digest combines with
/// `digest_add`), finished by `digest_seed`. Steering the seed would need one key to satisfy both sums at once.
pub fn digest_key(k: i64) -> (r: (u64, u64))
    no_unwind
{
    (mix_exec(k, 0x2545_F491_4F6C_DD1D), mix_exec(k, 0x9FB2_1C65_1E98_DF25))
}

pub fn digest_add(a: (u64, u64), b: (u64, u64)) -> (r: (u64, u64))
    no_unwind
{
    (a.0.wrapping_add(b.0), a.1.wrapping_add(b.1))
}

pub fn digest_seed(d: (u64, u64)) -> (r: u64)
    no_unwind
{
    mix_exec(d.0 as i64, 0x6A09_E667_F3BC_C909) ^ mix_exec(d.1 as i64, 0xBB67_AE85_84CA_A73B)
}

/// The map (see the module comment for the layout and invariant).
pub struct IntMap {
    pub keys: Vec<i64>,
    pub vals: Vec<u32>,
    pub mask: usize,
    pub dense: bool,
    pub filt: Vec<u64>,
    pub fmask: u64,
    pub lo: i64,
    pub seed: u64,
}

impl IntMap {
    /// Home slot of a key.
    pub open spec fn home(&self, k: i64) -> int {
        ((key_hash(self.dense, self.seed, k) as usize) & self.mask) as int
    }

    /// The filter bit of a key.
    pub open spec fn fpos(&self, k: i64) -> int {
        (fhash(self.dense, self.seed, k) & self.fmask) as int
    }

    /// Slot `p` is occupied.
    pub open spec fn occ(&self, p: int) -> bool {
        self.vals@[p] != 0
    }

    /// The slot of `k` in a dense map, when `k` lies in its run.
    pub open spec fn dslot(&self, k: i64) -> int {
        k as int - self.lo as int
    }

    pub open spec fn din(&self, k: i64) -> bool {
        0 <= self.dslot(k) <= self.mask
    }

    /// The probed table (not dense) holds key `k` with value `v`.
    pub open spec fn mhas(&self, k: i64, v: u32) -> bool {
        exists|p: int| 0 <= p < self.vals@.len() && #[trigger] self.occ(p) && self.keys@[p] == k && self.vals@[p] == v + 1
    }

    pub open spec fn mhas_key(&self, k: i64) -> bool {
        exists|p: int| 0 <= p < self.vals@.len() && #[trigger] self.occ(p) && self.keys@[p] == k
    }

    /// The map holds key `k` with value `v`.
    pub open spec fn has(&self, k: i64, v: u32) -> bool {
        if self.dense { self.din(k) && self.vals@[self.dslot(k)] == v + 1 } else { self.mhas(k, v) }
    }

    /// The map holds key `k`.
    pub open spec fn has_key(&self, k: i64) -> bool {
        if self.dense { self.din(k) && self.vals@[self.dslot(k)] != 0 } else { self.mhas_key(k) }
    }

    /// Slot `x` holds a key other than `k`.
    pub open spec fn other_at(&self, x: int, k: i64) -> bool {
        self.occ(x) && self.keys@[x] != k
    }

    /// The representation invariant of a probed table (module comment).
    pub open spec fn mwf(&self) -> bool {
        &&& self.vals@.len() == 2 * (self.mask + 1)
        &&& self.keys@.len() == self.vals@.len()
        &&& forall|p: int| 0 <= p < self.vals@.len() && #[trigger] self.occ(p) ==> bit_at(self.filt@, self.fpos(self.keys@[p]))
        &&& forall|p: int, q: int| 0 <= p < q < self.vals@.len() && self.occ(p) && self.occ(q)
            ==> self.keys@[p] != self.keys@[q]
        &&& forall|p: int| 0 <= p < self.vals@.len() && #[trigger] self.occ(p)
            ==> self.home(self.keys@[p]) <= p
                && forall|q: int| self.home(self.keys@[p]) <= q < p ==> #[trigger] self.occ(q)
    }

    /// The representation invariant of a dense map (module comment).
    pub open spec fn dwf(&self) -> bool {
        &&& self.vals@.len() == self.mask + 1
        &&& self.lo as int + self.mask as int <= i64::MAX
        &&& forall|p: int| 0 <= p < self.vals@.len() && #[trigger] self.occ(p) ==> bit_at(self.filt@, self.fpos((self.lo + p) as i64))
    }

    /// The representation invariant (module comment).
    pub open spec fn wf(&self) -> bool {
        &&& self.mask < 0x1000_0000
        &&& self.filt@.len() >= 1 && self.filt@.len() <= 0x100_0000 && self.fmask < 64 * self.filt@.len()
        &&& self.dense ==> self.dwf()
        &&& !self.dense ==> self.mwf()
    }

    /// A key has at most one value.
    pub proof fn lemma_one_value(&self, k: i64, v1: u32, v2: u32)
        requires self.wf(), self.has(k, v1), self.has(k, v2),
        ensures v1 == v2,
    {
        if self.dense {
            return;
        }
        let p1 = choose|p: int| 0 <= p < self.vals@.len() && #[trigger] self.occ(p) && self.keys@[p] == k && self.vals@[p] == v1 + 1;
        let p2 = choose|p: int| 0 <= p < self.vals@.len() && #[trigger] self.occ(p) && self.keys@[p] == k && self.vals@[p] == v2 + 1;
        if p1 < p2 {
            assert(self.keys@[p1] != self.keys@[p2]);
        } else if p2 < p1 {
            assert(self.keys@[p2] != self.keys@[p1]);
        }
    }

    /// An empty map with `mask + 1` home slots (`mask` of the form `2^k - 1`); a dense map for the run from `lo`.
    pub fn new(mask: usize, dense: bool, lo: i64, seed: u64) -> (m: Self)
        requires mask < 0x1000_0000, dense ==> lo as int + mask as int <= i64::MAX,
        ensures m.wf(), m.mask == mask, m.dense == dense, m.lo == lo, m.seed == seed, forall|k: i64| !(#[trigger] m.has_key(k)),
            forall|k: i64, v: u32| !(#[trigger] m.has(k, v)),
    {
        let size = if dense { mask + 1 } else { 2 * (mask + 1) };
        let vals = vec![0u32; size];
        let keys = if dense { Vec::new() } else { vec![0i64; size] };
        let nw: usize = if mask < 64 { 1 } else if dense { (mask + 1) / 64 } else { (mask + 1) / 16 };
        let filt = vec![0u64; nw];
        proof {
            assert forall|p: int| 0 <= p < vals@.len() implies vals@[p] == 0u32 by {
                assert(vstd::pervasive::cloned(0u32, vals@[p]));
            }
        }
        let fmask: u64 = (nw as u64) * 64 - 1;
        let m = IntMap { keys, vals, mask, dense, filt, fmask, lo, seed };
        proof {
            assert forall|k: i64| !(#[trigger] m.has_key(k)) by {
                if !dense && m.has_key(k) {
                    let p = choose|p: int| 0 <= p < m.vals@.len() && #[trigger] m.occ(p) && m.keys@[p] == k;
                }
            }
            assert forall|k: i64, v: u32| !(#[trigger] m.has(k, v)) by {
                if !dense && m.has(k, v) {
                    let p = choose|p: int| 0 <= p < m.vals@.len() && #[trigger] m.occ(p) && m.keys@[p] == k && m.vals@[p] == v + 1;
                }
            }
        }
        m
    }

    /// A held key has a value.
    pub proof fn lemma_has_value(&self, k: i64) -> (v: u32)
        requires self.wf(), self.has_key(k),
        ensures self.has(k, v),
    {
        if self.dense {
            (self.vals@[self.dslot(k)] - 1) as u32
        } else {
            let p = choose|p: int| 0 <= p < self.vals@.len() && #[trigger] self.occ(p) && self.keys@[p] == k;
            (self.vals@[p] - 1) as u32
        }
    }

    /// The home slot of `k`.
    pub fn home_exec(&self, k: i64) -> (h: usize)
        requires self.wf(),
        ensures h == self.home(k), h <= self.mask,
        no_unwind
    {
        let x = key_hash_exec(self.dense, self.seed, k) as usize;
        let m = self.mask;
        let h = x & m;
        assert(h <= m) by (bit_vector) requires h == x & m;
        h
    }

    /// No slot holds `k` when the slots from its home up to `q` (an empty slot or the end) hold other keys.
    proof fn lemma_absent_at_empty(&self, k: i64, q: int)
        requires
            self.wf(), !self.dense,
            self.home(k) <= q <= self.vals@.len(),
            q < self.vals@.len() ==> !self.occ(q),
            forall|x: int| self.home(k) <= x < q ==> #[trigger] self.other_at(x, k),
        ensures !self.has_key(k),
    {
        if self.has_key(k) {
            let p = choose|p: int| 0 <= p < self.vals@.len() && #[trigger] self.occ(p) && self.keys@[p] == k;
            assert(self.home(k) <= p);
            if p < q {
                assert(self.other_at(p, k));
            } else if p > q {
                assert(self.occ(q));
            }
        }
    }

    /// The value of `k`, or `NONE` when the map does not hold `k`.
    pub fn find(&self, k: i64) -> (r: u32)
        requires self.wf(),
        ensures
            r == NONE ==> !self.has_key(k),
            r != NONE ==> self.has(k, r),
        no_unwind
    {
        if self.dense {
            if k < self.lo {
                return NONE;
            }
            let off = (k as i128 - self.lo as i128) as u64;
            if off > self.mask as u64 {
                return NONE;
            }
            let fm = self.fmask;
            let fp = (k as u64) & fm;
            proof { assert(fp <= fm) by (bit_vector) requires fp == (k as u64) & fm; }
            if !test_bit(&self.filt, fp) {
                proof {
                    if self.has_key(k) {
                        assert(self.occ(off as int));
                        assert((self.lo + off) as i64 == k);
                    }
                }
                return NONE;
            }
            let v = self.vals[off as usize];
            if v == 0 {
                return NONE;
            }
            return v - 1;
        }
        self.find_mixed(k, mix_exec(k, self.seed))
    }

    /// `find` in a probed map, given the key's mix `x` under the map's seed (computed once by the caller).
    pub fn find_mixed(&self, k: i64, x: u64) -> (r: u32)
        requires self.wf(), !self.dense, x == mix_spec(k, self.seed),
        ensures
            r == NONE ==> !self.has_key(k),
            r != NONE ==> self.has(k, r),
        no_unwind
    {
        {
            let hx = x >> 16u64;
            let fm = self.fmask;
            let fp = hx & fm;
            proof { assert(fp <= fm) by (bit_vector) requires fp == hx & fm; }
            if !test_bit(&self.filt, fp) {
                proof {
                    if self.has_key(k) {
                        let p = choose|p: int| 0 <= p < self.vals@.len() && #[trigger] self.occ(p) && self.keys@[p] == k;
                    }
                }
                return NONE;
            }
        }
        let size = self.vals.len();
        let m = self.mask;
        let h = (x as usize) & m;
        proof { assert(h <= m) by (bit_vector) requires h == (x as usize) & m; }
        let mut q = h;
        while q < size
            invariant
                self.wf(), !self.dense, size == self.vals@.len(), h == self.home(k), h <= q <= size,
                forall|y: int| h <= y < q ==> #[trigger] self.other_at(y, k),
            decreases size - q,
        {
            let v = self.vals[q];
            if v == 0 {
                proof { self.lemma_absent_at_empty(k, q as int); }
                return NONE;
            }
            if self.keys[q] == k {
                proof { assert(self.occ(q as int)); }
                return v - 1;
            }
            proof { assert(self.other_at(q as int, k)); }
            q = q + 1;
        }
        proof { self.lemma_absent_at_empty(k, size as int); }
        NONE
    }

    /// The facts after writing key `k` with value `v` into the empty slot `q` on `k`'s probe path (`k` absent).
    proof fn lemma_put(old_m: IntMap, m: IntMap, q: int, k: i64, v: u32)
        requires
            old_m.wf(), !old_m.dense, !old_m.has_key(k), 0 <= q < old_m.vals@.len(), !old_m.occ(q),
            old_m.home(k) <= q, forall|x: int| old_m.home(k) <= x < q ==> #[trigger] old_m.occ(x),
            m.mask == old_m.mask, m.dense == old_m.dense, m.fmask == old_m.fmask, m.filt@.len() == old_m.filt@.len(),
            bit_at(m.filt@, m.fpos(k)),
            forall|x: int| #[trigger] bit_at(old_m.filt@, x) && in_bits(old_m.filt@, x) ==> bit_at(m.filt@, x),
            m.keys@ == old_m.keys@.update(q, k), m.vals@ == old_m.vals@.update(q, (v + 1) as u32), v < NONE,
            m.lo == old_m.lo, m.seed == old_m.seed,
        ensures
            m.wf(),
            forall|k2: i64, v2: u32| #[trigger] m.has(k2, v2) <==> old_m.has(k2, v2) || (k2 == k && v2 == v),
            forall|k2: i64| #[trigger] m.has_key(k2) <==> old_m.has_key(k2) || k2 == k,
    {
        assert forall|p: int| 0 <= p < m.vals@.len() && p != q implies
            (m.occ(p) == old_m.occ(p) && m.keys@[p] == old_m.keys@[p] && m.vals@[p] == old_m.vals@[p]) by {}
        assert(m.occ(q) && m.keys@[q] == k && m.vals@[q] == v + 1);
        assert forall|p: int| 0 <= p < m.vals@.len() && #[trigger] m.occ(p) implies bit_at(m.filt@, m.fpos(m.keys@[p])) by {
            if p != q {
                assert(old_m.occ(p));
                assert(bit_at(old_m.filt@, old_m.fpos(old_m.keys@[p])));
                let x = old_m.fpos(old_m.keys@[p]);
                let h = fhash(old_m.dense, old_m.seed, old_m.keys@[p]);
                let fm = old_m.fmask;
                assert((h & fm) <= fm) by (bit_vector);
                assert(in_bits(old_m.filt@, x));
            }
        }
        assert forall|p: int, r: int| 0 <= p < r < m.vals@.len() && m.occ(p) && m.occ(r)
            implies m.keys@[p] != m.keys@[r] by {
            if p == q {
                assert(old_m.occ(r));
            } else if r == q {
                assert(old_m.occ(p));
            } else {
                assert(old_m.occ(p) && old_m.occ(r));
            }
        }
        assert forall|p: int| 0 <= p < m.vals@.len() && #[trigger] m.occ(p) implies
            m.home(m.keys@[p]) <= p && forall|x: int| m.home(m.keys@[p]) <= x < p ==> #[trigger] m.occ(x) by {
            if p == q {
                assert forall|x: int| m.home(m.keys@[p]) <= x < p implies #[trigger] m.occ(x) by {
                    assert(old_m.occ(x));
                }
            } else {
                assert(old_m.occ(p));
                assert(m.home(m.keys@[p]) == old_m.home(old_m.keys@[p]));
                assert forall|x: int| m.home(m.keys@[p]) <= x < p implies #[trigger] m.occ(x) by {
                    if x != q { assert(old_m.occ(x)); }
                }
            }
        }
        assert forall|k2: i64, v2: u32| #[trigger] m.has(k2, v2) <==> old_m.has(k2, v2) || (k2 == k && v2 == v) by {
            if m.has(k2, v2) {
                let p = choose|p: int| 0 <= p < m.vals@.len() && #[trigger] m.occ(p) && m.keys@[p] == k2 && m.vals@[p] == v2 + 1;
                if p != q { assert(old_m.occ(p)); }
            }
            if old_m.has(k2, v2) {
                let p = choose|p: int| 0 <= p < old_m.vals@.len() && #[trigger] old_m.occ(p) && old_m.keys@[p] == k2 && old_m.vals@[p] == v2 + 1;
                assert(m.occ(p));
            }
        }
        assert forall|k2: i64| #[trigger] m.has_key(k2) <==> old_m.has_key(k2) || k2 == k by {
            if m.has_key(k2) {
                let p = choose|p: int| 0 <= p < m.vals@.len() && #[trigger] m.occ(p) && m.keys@[p] == k2;
                if p != q { assert(old_m.occ(p)); }
            }
            if old_m.has_key(k2) {
                let p = choose|p: int| 0 <= p < old_m.vals@.len() && #[trigger] old_m.occ(p) && old_m.keys@[p] == k2;
                assert(m.occ(p));
            }
        }
    }

    /// Insert `k` with value `v` (a no-op when `k` is present): `false` (and nothing changed) when the table has no
    /// empty slot on the key's probe path.
    pub fn insert(&mut self, k: i64, v: u32) -> (ok: bool)
        requires old(self).wf(), v < NONE,
        ensures
            final(self).wf(),
            final(self).mask == old(self).mask, final(self).dense == old(self).dense, final(self).seed == old(self).seed,
            !ok ==> *final(self) == *old(self),
            ok ==> final(self).has_key(k),
            ok ==> forall|k2: i64, v2: u32| #[trigger] final(self).has(k2, v2)
                <==> old(self).has(k2, v2) || (k2 == k && v2 == v && !old(self).has_key(k)),
            forall|k2: i64| #[trigger] final(self).has_key(k2) ==> old(self).has_key(k2) || k2 == k,
    {
        if self.dense {
            if k < self.lo {
                return false;
            }
            let off = (k as i128 - self.lo as i128) as u64;
            if off > self.mask as u64 {
                return false;
            }
            let o = off as usize;
            if self.vals[o] != 0 {
                return true;
            }
            let ghost old_self = *self;
            let fm = self.fmask;
            let fp = (k as u64) & fm;
            proof { assert(fp <= fm) by (bit_vector) requires fp == (k as u64) & fm; }
            let _ = test_set(&mut self.filt, fp);
            self.vals.set(o, v + 1);
            proof {
                assert((self.lo + o) as i64 == k);
                assert forall|p: int| 0 <= p < self.vals@.len() && #[trigger] self.occ(p)
                    implies bit_at(self.filt@, self.fpos((self.lo + p) as i64)) by {
                    if p != o as int {
                        assert(old_self.occ(p));
                        let x = old_self.fpos((old_self.lo + p) as i64);
                        let h = fhash(true, old_self.seed, (old_self.lo + p) as i64);
                        assert((h & fm) <= fm) by (bit_vector);
                        assert(bit_at(old_self.filt@, x) && in_bits(old_self.filt@, x));
                    }
                }
                assert forall|k2: i64, v2: u32| #[trigger] self.has(k2, v2)
                    <==> old_self.has(k2, v2) || (k2 == k && v2 == v && !old_self.has_key(k)) by {
                    if self.din(k2) && self.dslot(k2) != o as int {
                        assert(self.vals@[self.dslot(k2)] == old_self.vals@[self.dslot(k2)]);
                    }
                }
                assert forall|k2: i64| #[trigger] self.has_key(k2) implies old_self.has_key(k2) || k2 == k by {
                    if self.dslot(k2) != o as int {
                        assert(self.vals@[self.dslot(k2)] == old_self.vals@[self.dslot(k2)]);
                    }
                }
            }
            return true;
        }
        let f = self.find(k);
        if f != NONE {
            return true;
        }
        let size = self.vals.len();
        let h = self.home_exec(k);
        let mut q = h;
        while q < size && self.vals[q] != 0
            invariant
                self.wf(), !self.dense, size == self.vals@.len(), h == self.home(k), h <= q <= size,
                forall|x: int| h <= x < q ==> #[trigger] self.occ(x),
            decreases size - q,
        {
            q = q + 1;
        }
        if q == size {
            return false;
        }
        let ghost old_self = *self;
        {
            let hx = if self.dense { k as u64 } else { mix_exec(k, self.seed) >> 16u64 };
            let fp = hx & self.fmask;
            proof {
                let fm = self.fmask;
                assert((hx & fm) <= fm) by (bit_vector);
            }
            let _ = test_set(&mut self.filt, fp);
            proof {
                assert forall|x: int| #[trigger] bit_at(old_self.filt@, x) && in_bits(old_self.filt@, x) implies bit_at(self.filt@, x) by {
                    if x != fp as int {}
                }
            }
        }
        self.keys.set(q, k);
        self.vals.set(q, v + 1);
        proof { IntMap::lemma_put(old_self, *self, q as int, k, v); }
        true
    }
}

} // verus!
