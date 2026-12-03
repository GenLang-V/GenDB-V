//! A key directory over the first `n` entries of a key array: `lookup(k)` returns the last entry holding `k`, or
//! `n` when none does (`last_key`). Chained hashing over dense entries, no allocation after construction:
//! `head[b]` is 1 + the last entry whose key falls in bucket `b` of `0..nb` (0: none), `next[e]` is 1 + the last
//! entry before `e` in `e`'s bucket (0: none). Entries are added in position order (`add`), so a chain is walked
//! from the newest entry to older ones and every step goes to a smaller entry (termination).
//!
//! Hash robustness: the bucket of a key is `fold(k, mul, nb)` with a multiplier `mul` of the directory. `build`
//! indexes the entries, measures the chains (`chains_short`: the sum of the squared chain lengths, which is the
//! work of looking up every entry once, against a bound of about 2.7 times its expectation under random hashing)
//! and, when they are too long, builds again under the next of `DIR_TRIES` independent multipliers. A key set that
//! defeats one multiplier (for example keys `j * mul^-1 mod 2^64`, which all share one bucket) is spread by the
//! next; a set must be skewed under every multiplier at once to slow the lookups. `build` uses only the first
//! `bucket_count(n)` heads of the allocated ones, so rebuilding for a smaller key set costs `O(n)`, not `O(cap)`.
//! General: no query, table or column is named.
use vstd::prelude::*;
use crate::agent::common::hashing::*;

verus! {

/// The bucket of key `k` under multiplier `mul` among `nb`.
pub open spec fn slot_of(k: i64, mul: u64, nb: u64) -> int { fold(k, mul, nb) }

/// The last entry before `e` whose key falls in bucket `b` (-1: none).
pub open spec fn last_in(keys: Seq<i64>, mul: u64, nb: u64, b: int, e: int) -> int
    decreases e,
{
    if e <= 0 { -1 } else if slot_of(keys[e - 1], mul, nb) == b { e - 1 } else { last_in(keys, mul, nb, b, e - 1) }
}

/// The last entry before `e` holding key `k` (-1: none).
pub open spec fn last_key(keys: Seq<i64>, k: i64, e: int) -> int
    decreases e,
{
    if e <= 0 { -1 } else if keys[e - 1] == k { e - 1 } else { last_key(keys, k, e - 1) }
}

/// The chain arrays of a directory: `nb` of the allocated heads are in use, under multiplier `mul`.
pub struct KeyDir {
    pub head: Vec<usize>,
    pub next: Vec<usize>,
    pub nb: u64,
    pub mul: u64,
}

/// The directory's shape: room for `cap` entries and at least 16 heads (any content).
pub open spec fn dir_shape(d: KeyDir, cap: int) -> bool {
    &&& 16 <= d.head@.len() <= BUCKETS_MAX
    &&& d.next@.len() == cap
}

/// The directory indexes the entries `0..n` of `keys`.
pub open spec fn dir_ok(d: KeyDir, keys: Seq<i64>, n: int) -> bool {
    &&& 1 <= d.nb <= FOLD_MAX
    &&& d.nb <= d.head@.len()
    &&& 0 <= n <= d.next@.len()
    &&& n <= keys.len()
    &&& forall|b: int| 0 <= b < d.nb ==> #[trigger] d.head@[b] as int == last_in(keys, d.mul, d.nb, b, n) + 1
    &&& forall|e: int| 0 <= e < n ==> #[trigger] d.next@[e] as int == last_in(keys, d.mul, d.nb, slot_of(keys[e], d.mul, d.nb), e) + 1
}

/// `last_in` lies before `e` and, when it exists, is in bucket `b`.
pub proof fn lemma_last_in(keys: Seq<i64>, mul: u64, nb: u64, b: int, e: int)
    requires e <= keys.len(),
    ensures
        -1 <= last_in(keys, mul, nb, b, e) < (if e > 0 { e } else { 0 }),
        last_in(keys, mul, nb, b, e) >= 0 ==> slot_of(keys[last_in(keys, mul, nb, b, e)], mul, nb) == b,
        forall|x: int| last_in(keys, mul, nb, b, e) < x < e ==> slot_of(#[trigger] keys[x], mul, nb) != b,
    decreases e,
{
    if e > 0 {
        lemma_last_in(keys, mul, nb, b, e - 1);
    }
}

/// `last_key` lies before `e`, holds `k` when it exists, and no later entry before `e` holds `k`.
pub proof fn lemma_last_key(keys: Seq<i64>, k: i64, e: int)
    requires e <= keys.len(),
    ensures
        -1 <= last_key(keys, k, e) < (if e > 0 { e } else { 0 }),
        last_key(keys, k, e) >= 0 ==> keys[last_key(keys, k, e)] == k,
        forall|x: int| last_key(keys, k, e) < x < e ==> #[trigger] keys[x] != k,
    decreases e,
{
    if e > 0 {
        lemma_last_key(keys, k, e - 1);
    }
}

/// When no entry in `m..e` holds `k`, `last_key` at `e` is `last_key` at `m`.
pub proof fn lemma_last_key_gap(keys: Seq<i64>, k: i64, m: int, e: int)
    requires 0 <= m <= e <= keys.len(), forall|x: int| m <= x < e ==> #[trigger] keys[x] != k,
    ensures last_key(keys, k, e) == last_key(keys, k, m),
    decreases e - m,
{
    if e > m {
        lemma_last_key_gap(keys, k, m, e - 1);
    }
}

/// Unique keys: the entry holding `keys[f]` is `f`.
pub proof fn lemma_last_key_unique(keys: Seq<i64>, f: int, n: int)
    requires
        0 <= f < n <= keys.len(),
        forall|a: int, b: int| 0 <= a < n && 0 <= b < n && a != b ==> keys[a] != keys[b],
    ensures last_key(keys, keys[f], n) == f,
{
    assert forall|x: int| f + 1 <= x < n implies #[trigger] keys[x] != keys[f] by {}
    lemma_last_key_gap(keys, keys[f], f + 1, n);
}

/// Number of multipliers `build` tries.
pub const DIR_TRIES: usize = 4;

/// The `i`-th bucket multiplier (odd constants, pairwise unrelated).
pub fn dir_mul(i: usize) -> (m: u64)
    no_unwind
{
    if i == 0 { BUCKET_MUL } else if i == 1 { 0x9FB2_1C65_1E98_DF25 } else if i == 2 { 0xBF58_476D_1CE4_E5B9 } else { 0x94D0_49BB_1331_11EB }
}

/// Bucket count for `n` entries within `room` allocated heads: the smallest power of two at least `2 n` (at least
/// 16), at most `room` (`no_unwind`).
pub fn buckets_for(n: usize, room: usize) -> (nb: u64)
    requires 16 <= room <= BUCKETS_MAX,
    ensures 16 <= nb <= room,
    no_unwind
{
    let mut nb: u64 = 16;
    while nb <= (room as u64) / 2 && (nb / 2) < n as u64
        invariant 16 <= nb <= room, room <= BUCKETS_MAX,
        decreases room - nb,
    {
        nb = nb * 2;
    }
    nb
}

/// Bound of the chain cost (`chains_short`) of `n` entries in `nb` buckets: `4 n (n / nb + 1) + 64`, saturating at
/// 2^62. Under random hashing the expected cost is `n (1 + (n - 1) / nb)`.
fn chain_bound(n: usize, nb: u64) -> (c: u64)
    requires nb >= 1,
    ensures c <= 0x4000_0000_0000_0000,
    no_unwind
{
    let nn = n as u64;
    if nn > 0x10_0000_0000 {
        return 0x4000_0000_0000_0000;
    }
    let load = nn / nb + 1;
    if load > 0x10_0000 {
        return 0x4000_0000_0000_0000;
    }
    assert(nn * load <= 0x10_0000_0000 * 0x10_0000) by (nonlinear_arith) requires nn <= 0x10_0000_0000, load <= 0x10_0000, load >= 0;
    let p = nn * load;
    4 * p + 64
}

impl KeyDir {
    /// An empty directory with room for `cap` entries and `bucket_count(cap)` heads (calling thread; allocates).
    pub fn new(cap: usize) -> (d: KeyDir)
        ensures dir_shape(d, cap as int),
    {
        let nb = bucket_count(cap);
        let head = vec![0usize; nb as usize];
        let next = vec![0usize; cap];
        KeyDir { head, next, nb, mul: BUCKET_MUL }
    }

    /// A copy of the directory (calling thread; allocates).
    pub fn copy(&self) -> (d: KeyDir)
        ensures d.head@ == self.head@, d.next@ == self.next@, d.nb == self.nb, d.mul == self.mul,
    {
        KeyDir { head: copy_usizes(&self.head), next: copy_usizes(&self.next), nb: self.nb, mul: self.mul }
    }

    /// Use `nb` buckets under multiplier `mul`, all empty.
    fn reset(&mut self, nb: u64, mul: u64)
        requires 1 <= nb <= old(self).head@.len(), nb <= FOLD_MAX,
        ensures
            final(self).nb == nb, final(self).mul == mul, final(self).next@ == old(self).next@,
            final(self).head@.len() == old(self).head@.len(),
            forall|b: int| 0 <= b < nb ==> #[trigger] final(self).head@[b] == 0,
        no_unwind
    {
        self.nb = nb;
        self.mul = mul;
        let room = self.head.len();
        assert(nb as int <= room as int);
        let n: usize = if (room as u64) < nb { room } else { nb as usize };
        let mut b: usize = 0;
        while b < n
            invariant
                n as int == nb as int, n <= self.head@.len(), b <= n, self.nb == nb, self.mul == mul, self.next@ == old(self).next@,
                self.head@.len() == old(self).head@.len(),
                forall|c: int| 0 <= c < b ==> #[trigger] self.head@[c] == 0,
            decreases n - b,
        {
            self.head[b] = 0;
            b = b + 1;
        }
    }

    /// Add entry `e` (the next one) with key `keys[e]`.
    pub fn add(&mut self, keys: &Vec<i64>, e: usize)
        requires dir_ok(*old(self), keys@, e as int), e < old(self).next@.len(), e < keys@.len(),
        ensures dir_ok(*final(self), keys@, e + 1), final(self).nb == old(self).nb, final(self).mul == old(self).mul,
            final(self).head@.len() == old(self).head@.len(), final(self).next@.len() == old(self).next@.len(),
        no_unwind
    {
        let ghost ks = keys@;
        let ghost nb = self.nb;
        let ghost mul = self.mul;
        let cap = self.next.len();
        assert(e < cap);
        let b = fold_exec(keys[e], self.mul, self.nb);
        let h = self.head[b];
        self.next[e] = h;
        self.head[b] = e + 1;
        proof {
            assert forall|c: int| 0 <= c < nb implies #[trigger] self.head@[c] as int == last_in(ks, mul, nb, c, e + 1) + 1 by {
                if c != b as int {
                    assert(self.head@[c] == old(self).head@[c]);
                }
            }
            assert forall|x: int| 0 <= x < e + 1 implies #[trigger] self.next@[x] as int == last_in(ks, mul, nb, slot_of(ks[x], mul, nb), x) + 1 by {
                if x < e {
                    assert(self.next@[x] == old(self).next@[x]);
                }
            }
        }
    }

    /// Whether the chains of the `nb` buckets are short: the sum of their squared lengths is at most `limit`
    /// (each chain is walked until the sum exceeds `limit`, so the walk costs at most `nb + limit` steps).
    fn chains_short(&self, limit: u64) -> (r: bool)
        requires self.nb <= self.head@.len(), limit <= 0x4000_0000_0000_0000,
        no_unwind
    {
        let nb = self.nb as usize;
        let cap = self.next.len();
        let mut cost: u64 = 0;
        let mut b: usize = 0;
        while b < nb
            invariant nb <= self.head@.len(), cap == self.next@.len(), b <= nb, cost <= limit,
                limit <= 0x4000_0000_0000_0000,
            decreases nb - b,
        {
            let mut c = self.head[b];
            let mut len: u64 = 0;
            while c > 0 && c <= cap
                invariant cap == self.next@.len(), cost <= limit, len <= cost, limit <= 0x4000_0000_0000_0000,
                decreases limit - cost,
            {
                // the chain's (len + 1)-th entry adds (len + 1)^2 - len^2 = 2 len + 1 to the sum of squares
                let step = 2 * len + 1;
                if step > limit - cost {
                    return false;
                }
                cost = cost + step;
                len = len + 1;
                c = self.next[c - 1];
            }
            b = b + 1;
        }
        true
    }

    /// Index the entries `0..n` of `keys` (any earlier content is discarded): under the first multiplier whose
    /// chains are short, or the last one (`DIR_TRIES` tries).
    pub fn build(&mut self, keys: &Vec<i64>, n: usize)
        requires dir_shape(*old(self), old(self).next@.len() as int), n <= old(self).next@.len(), n <= keys@.len(),
        ensures
            dir_ok(*final(self), keys@, n as int),
            final(self).head@.len() == old(self).head@.len(), final(self).next@.len() == old(self).next@.len(),
        no_unwind
    {
        let room = self.head.len();
        let nb = buckets_for(n, room);
        let limit = chain_bound(n, nb);
        let mut attempt: usize = 0;
        loop
            invariant
                attempt < DIR_TRIES, 16 <= nb <= room, room == self.head@.len(), room == old(self).head@.len(), room <= BUCKETS_MAX,
                n <= self.next@.len(), n <= keys@.len(), self.next@.len() == old(self).next@.len(),
                limit <= 0x4000_0000_0000_0000,
            decreases DIR_TRIES - attempt,
        {
            self.reset(nb, dir_mul(attempt));
            proof { lemma_dir_empty(*self, keys@); }
            let mut e: usize = 0;
            while e < n
                invariant
                    e <= n, n <= keys@.len(), n <= self.next@.len(), dir_ok(*self, keys@, e as int),
                    self.head@.len() == room, self.next@.len() == old(self).next@.len(),
                decreases n - e,
            {
                self.add(keys, e);
                e = e + 1;
            }
            if attempt + 1 >= DIR_TRIES || self.chains_short(limit) {
                return;
            }
            attempt = attempt + 1;
        }
    }

    /// The last entry before `n` holding `k` (`last_key`), or `n` when none does.
    pub fn lookup(&self, keys: &Vec<i64>, n: usize, k: i64) -> (r: usize)
        requires dir_ok(*self, keys@, n as int),
        ensures
            r <= n,
            r < n ==> r as int == last_key(keys@, k, n as int) && keys@[r as int] == k,
            r == n ==> last_key(keys@, k, n as int) == -1,
        no_unwind
    {
        let ghost ks = keys@;
        let ghost nb = self.nb;
        let ghost mul = self.mul;
        let b = fold_exec(k, self.mul, self.nb);
        let mut c = self.head[b];
        let ghost mut m: int = n as int;
        proof {
            lemma_last_in(ks, mul, nb, b as int, n as int);
        }
        while c > 0
            invariant
                dir_ok(*self, ks, n as int), keys@ == ks, nb == self.nb, mul == self.mul, b as int == slot_of(k, mul, nb),
                0 <= m <= n,
                c as int == last_in(ks, mul, nb, b as int, m) + 1,
                last_key(ks, k, n as int) == last_key(ks, k, m),
            decreases c,
        {
            let e = c - 1;
            proof {
                lemma_last_in(ks, mul, nb, b as int, m);
                // no entry in e + 1 .. m is in bucket b, so none holds k
                assert forall|x: int| e + 1 <= x < m implies #[trigger] ks[x] != k by {
                    assert(slot_of(ks[x], mul, nb) != b as int);
                }
                lemma_last_key_gap(ks, k, e + 1, m);
            }
            if keys[e] == k {
                return e;
            }
            proof {
                lemma_last_key_gap(ks, k, e as int, e + 1);
                m = e as int;
                lemma_last_in(ks, mul, nb, b as int, m);
            }
            c = self.next[e];
        }
        proof {
            lemma_last_in(ks, mul, nb, b as int, m);
            assert forall|x: int| 0 <= x < m implies #[trigger] ks[x] != k by {
                assert(slot_of(ks[x], mul, nb) != b as int);
            }
            lemma_last_key_gap(ks, k, 0, m);
        }
        n
    }
}

/// The empty directory indexes no entry.
pub proof fn lemma_dir_empty(d: KeyDir, keys: Seq<i64>)
    requires 1 <= d.nb <= FOLD_MAX, d.nb <= d.head@.len(), forall|b: int| 0 <= b < d.nb ==> #[trigger] d.head@[b] == 0,
    ensures dir_ok(d, keys, 0),
{
}

/// Multiplier of the filter hash.
pub const FILTER_MUL: u64 = 0xC2B2_AE3D_27D4_EB4F;

/// A membership filter over the first `n` entries of a key array: bit `fold(k)` of the bit array (bit `s` is bit
/// `s % 64` of word `s / 64`) is set for every key `k` of the entries, so a key whose bit is clear is held by none
/// (no false negatives). With `nf` much larger than `n` almost every absent key is rejected by one load of a small
/// array (2 bytes per key at 16 slots per key), before any directory access.
pub struct KeyFilter {
    pub bits: Vec<u64>,
    pub nf: u64,
}

/// The filter's slot of key `k`.
pub open spec fn filter_slot(k: i64, nf: u64) -> int { fold(k, FILTER_MUL, nf) }

/// Bit `b` of word `w` is set.
pub open spec fn bit_at(w: u64, b: u64) -> bool { (w >> b) & 1u64 == 1u64 }

/// Bit `s` of the bit array `words` is set.
pub open spec fn slot_set(words: Seq<u64>, s: int) -> bool { bit_at(words[s / 64], (s % 64) as u64) }

/// Setting bit `b` of `w` sets bit `b` and keeps every other bit.
proof fn lemma_set_bit(w: u64, b: u64, c: u64)
    requires b < 64, c < 64,
    ensures bit_at(w | (1u64 << b), c) == (c == b || bit_at(w, c)),
{
    assert(((w | (1u64 << b)) >> c) & 1u64 == 1u64 <==> (c == b || (w >> c) & 1u64 == 1u64)) by (bit_vector)
        requires b < 64, c < 64;
}

/// The filter covers the entries `0..n` of `keys`.
pub open spec fn filter_ok(f: KeyFilter, keys: Seq<i64>, n: int) -> bool {
    &&& 1 <= f.nf <= FOLD_MAX
    &&& f.nf == f.bits@.len() * 64
    &&& 0 <= n <= keys.len()
    &&& forall|e: int| 0 <= e < n ==> #[trigger] slot_set(f.bits@, filter_slot(keys[e], f.nf))
}

/// Slots for a filter over `n` keys: the smallest power of two at least `16 n` (at least 1024), at most 2^24; a
/// multiple of 64.
pub fn filter_count(n: usize) -> (nf: u64)
    ensures 1024 <= nf <= 0x100_0000, nf % 64 == 0,
{
    let mut nf: u64 = 1024;
    while nf <= 0x80_0000 && (nf / 16) < n as u64
        invariant 1024 <= nf <= 0x100_0000, nf % 64 == 0,
        decreases 0x100_0000 - nf,
    {
        nf = nf * 2;
    }
    nf
}

/// Clear words for a filter of `nf` slots (calling thread; allocates).
pub fn filter_words(nf: u64) -> (w: Vec<u64>)
    requires nf % 64 == 0, nf <= 0x100_0000,
    ensures w@.len() * 64 == nf,
{
    vec![0u64; (nf / 64) as usize]
}

impl KeyFilter {
    /// The filter of the entries `0..n` of `keys`, with `nf` slots (calling thread; allocates).
    pub fn build(keys: &Vec<i64>, n: usize, nf: u64) -> (f: KeyFilter)
        requires n <= keys@.len(), 1 <= nf <= 0x100_0000, nf % 64 == 0,
        ensures filter_ok(f, keys@, n as int), f.nf == nf,
    {
        let mut bits = filter_words(nf);
        fill_filter(&mut bits, nf, keys, n);
        KeyFilter { bits, nf }
    }

    /// A copy of the filter (calling thread; allocates).
    pub fn copy(&self) -> (f: KeyFilter)
        ensures f.bits@ == self.bits@, f.nf == self.nf,
    {
        KeyFilter { bits: copy_u64s(&self.bits), nf: self.nf }
    }

    /// `false`: no entry `0..n` holds `k`.
    #[inline(always)]
    pub fn may_hold(&self, keys: Ghost<Seq<i64>>, n: Ghost<int>, k: i64) -> (b: bool)
        requires filter_ok(*self, keys@, n@),
        ensures !b ==> last_key(keys@, k, n@) == -1,
        no_unwind
    {
        let s = fold_exec(k, FILTER_MUL, self.nf);
        assert(s / 64 < self.bits@.len());
        let w = self.bits[s / 64];
        let b = (w >> ((s % 64) as u64)) & 1u64 == 1u64;
        proof {
            if !b {
                assert forall|x: int| 0 <= x < n@ implies #[trigger] keys@[x] != k by {
                    if keys@[x] == k {
                        assert(slot_set(self.bits@, filter_slot(keys@[x], self.nf)));
                    }
                }
                lemma_last_key_gap(keys@, k, 0, n@);
            }
        }
        b
    }
}

/// Set the filter bits of the entries `0..n` of `keys` in `bits` (no allocation).
pub fn fill_filter(bits: &mut Vec<u64>, nf: u64, keys: &Vec<i64>, n: usize)
    requires n <= keys@.len(), 1 <= nf <= 0x100_0000, old(bits)@.len() * 64 == nf,
    ensures filter_ok(KeyFilter { bits: *final(bits), nf }, keys@, n as int), final(bits)@.len() * 64 == nf,
    no_unwind
{
    let mut e: usize = 0;
    while e < n
        invariant
            e <= n, n <= keys@.len(), 1 <= nf <= 0x100_0000, bits@.len() * 64 == nf,
            forall|x: int| 0 <= x < e ==> #[trigger] slot_set(bits@, filter_slot(keys@[x], nf)),
        decreases n - e,
    {
        let s = fold_exec(keys[e], FILTER_MUL, nf);
        let wi = s / 64;
        let b = (s % 64) as u64;
        assert(wi < bits@.len());
        let ghost b0 = bits@;
        let old_w = bits[wi];
        bits[wi] = old_w | (1u64 << b);
        proof {
            assert forall|x: int| 0 <= x < e + 1 implies #[trigger] slot_set(bits@, filter_slot(keys@[x], nf)) by {
                let sx = filter_slot(keys@[x], nf);
                lemma_fold_range(keys@[x], FILTER_MUL, nf);
                if sx / 64 == wi as int {
                    lemma_set_bit(old_w, b, (sx % 64) as u64);
                    if x < e {
                        assert(slot_set(b0, sx));
                    } else {
                        assert(sx == s as int);
                    }
                } else {
                    assert(bits@[sx / 64] == b0[sx / 64]);
                    assert(slot_set(b0, sx));
                }
            }
        }
        e = e + 1;
    }
}

/// Copies of vectors of plain values (calling thread; allocates; one memory copy).
pub fn copy_usizes(v: &Vec<usize>) -> (c: Vec<usize>)
    ensures c@ == v@,
{
    let c = v.clone();
    proof { assert(c@ =~= v@); }
    c
}

pub fn copy_i64s(v: &Vec<i64>) -> (c: Vec<i64>)
    ensures c@ == v@,
{
    let c = v.clone();
    proof { assert(c@ =~= v@); }
    c
}

pub fn copy_i128s(v: &Vec<i128>) -> (c: Vec<i128>)
    ensures c@ == v@,
{
    let c = v.clone();
    proof { assert(c@ =~= v@); }
    c
}

pub fn copy_u64s(v: &Vec<u64>) -> (c: Vec<u64>)
    ensures c@ == v@,
{
    let c = v.clone();
    proof { assert(c@ =~= v@); }
    c
}

pub fn copy_bools(v: &Vec<bool>) -> (c: Vec<bool>)
    ensures c@ == v@,
{
    let c = v.clone();
    proof { assert(c@ =~= v@); }
    c
}

} // verus!
