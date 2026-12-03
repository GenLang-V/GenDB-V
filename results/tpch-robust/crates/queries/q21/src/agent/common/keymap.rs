//! A set of `u64` keys by open addressing with exact answers: a key lives in one slot at or after its hashed home
//! slot (`home`, a multiplicative hash in `[0, hmask]`), and every slot from its home up to it is occupied
//! (`chain_ok`), so `find` stops at the first free slot. Probing never wraps around: the slots past the home range
//! absorb the overflow, and `insert` reports a key it could not place (then the set is unchanged). Each key is in at
//! most one slot. Occupancy is a bitmap (`occ`); the keys are in `keys`. Callers keep values per slot in arrays of
//! their own: slots never move. A `KeyFilter` of a finished set (one bit per hashed key, about 16 bits per key) rejects
//! most absent keys with one cached bit test (`may_have`).
//!
//! A set can also be `sorted`: its keys strictly ascending in slots `[0, nslots)`, every slot occupied, one home slot
//! (0) for every key; then `probe` bisects. `key_set` builds a set by hashing and falls back to a sorted set when the
//! hashed keys cluster (a probe longer than `MAX_RUN` slots, more probe steps than `2n + 1024` in all, or a run of
//! occupied slots longer than `MAX_RUN`): a lookup then costs at most about `MAX_RUN` slots or `log2(n)` steps for any
//! keys, whatever the hash does with them. A directory over the key range (`dir`) narrows the bisection to the keys of
//! one bucket when the keys spread over their range.
use vstd::prelude::*;
use crate::agent::common::bits64::*;
use crate::agent::common::zeroed::*;

verus! {

/// The multiplier of the home hash (an odd constant; any odd value is correct, a well-mixing one is fast).
pub const MULT: u64 = 0x9E37_79B9_7F4A_7C15;

pub struct KeyMap {
    pub keys: Vec<u64>,
    pub used: Vec<u64>,
    pub shift: u64,
    pub hmask: u64,
    pub nslots: usize,
    pub sorted: bool,
    /// Sorted sets: `dir[b]` is the first slot whose key's offset from the first key, shifted right by `dsh`, is at
    /// least `b` (a guess that `probe` checks against its neighbours before it trusts it).
    pub dir: Vec<usize>,
    pub dsh: u64,
}

/// The home slot of key `k`.
pub open spec fn home_of(shift: u64, hmask: u64, k: u64) -> int { ((k.wrapping_mul(MULT) >> shift) & hmask) as int }

pub open spec fn home(m: KeyMap, k: u64) -> int { home_of(m.shift, m.hmask, k) }

/// Slot `s` holds a key.
pub open spec fn occ(m: KeyMap, s: int) -> bool { bit(m.used@[s / 64], (s % 64) as u64) }

/// Every slot from the home of slot `s`'s key up to `s` is occupied.
pub open spec fn chain_ok(m: KeyMap, s: int) -> bool {
    &&& home(m, m.keys@[s]) <= s
    &&& forall|j: int| home(m, m.keys@[s]) <= j < s ==> #[trigger] occ(m, j)
}

#[verifier::opaque]
pub open spec fn km_ok(m: KeyMap) -> bool {
    &&& m.keys@.len() == m.nslots
    &&& m.used@.len() == m.nslots / 64 + 1
    &&& (m.hmask as int) < m.nslots
    &&& m.shift < 64
    &&& forall|s: int| 0 <= s < m.nslots && #[trigger] occ(m, s) ==> chain_ok(m, s)
    &&& forall|s: int, t: int| 0 <= s < m.nslots && 0 <= t < m.nslots && s != t && occ(m, s) && occ(m, t)
            ==> #[trigger] m.keys@[s] != #[trigger] m.keys@[t]
    &&& m.sorted ==> sorted_ok(m)
}

/// A sorted set: one home slot, every slot occupied, the keys strictly ascending.
pub open spec fn sorted_ok(m: KeyMap) -> bool {
    &&& m.hmask == 0
    &&& forall|s: int| 0 <= s < m.nslots ==> #[trigger] occ(m, s)
    &&& forall|s: int, t: int| 0 <= s < t < m.nslots ==> #[trigger] m.keys@[s] < #[trigger] m.keys@[t]
}

/// The facts of a well-formed sorted set.
pub proof fn lemma_km_sorted(m: KeyMap)
    requires km_ok(m), m.sorted,
    ensures sorted_ok(m),
{
    reveal(km_ok);
}

/// The sizes of a well-formed set.
pub proof fn lemma_km_sizes(m: KeyMap)
    requires km_ok(m),
    ensures
        m.keys@.len() == m.nslots, m.used@.len() == m.nslots / 64 + 1, (m.hmask as int) < m.nslots, m.shift < 64,
{
    reveal(km_ok);
}

/// Two occupied slots with one key are one slot.
pub proof fn lemma_km_unique(m: KeyMap, s: int, t: int)
    requires km_ok(m), 0 <= s < m.nslots, 0 <= t < m.nslots, occ(m, s), occ(m, t), m.keys@[s] == m.keys@[t],
    ensures s == t,
{
    reveal(km_ok);
}

/// Key `k` is in the set.
pub open spec fn km_has(m: KeyMap, k: u64) -> bool { exists|s: int| 0 <= s < m.nslots && occ(m, s) && #[trigger] m.keys@[s] == k }

/// `m2` keeps every key of `m` in its slot.
pub open spec fn keeps(m: KeyMap, m2: KeyMap) -> bool {
    &&& m2.nslots == m.nslots && m2.shift == m.shift && m2.hmask == m.hmask
    &&& forall|s: int| 0 <= s < m.nslots && #[trigger] occ(m, s) ==> occ(m2, s) && m2.keys@[s] == m.keys@[s]
}

/// The home slot of `k`.
#[inline(always)]
pub fn home_slot(m: &KeyMap, k: u64) -> (h: usize)
    requires km_ok(*m),
    ensures h as int == home(*m, k), h < m.nslots,
    no_unwind
{
    proof { lemma_km_sizes(*m); }
    let x = k.wrapping_mul(MULT) >> m.shift;
    let hm = m.hmask;
    let y = x & hm;
    proof { assert(x & hm <= hm) by (bit_vector); }
    y as usize
}

/// Whether slot `s` is occupied.
#[inline(always)]
pub fn is_occ(m: &KeyMap, s: usize) -> (r: bool)
    requires km_ok(*m), s < m.nslots,
    ensures r == occ(*m, s as int),
    no_unwind
{
    proof {
        lemma_km_sizes(*m);
        assert(s / 64 < m.nslots / 64 + 1) by (nonlinear_arith) requires s < m.nslots;
    }
    (m.used[s / 64] >> ((s % 64) as u64)) & 1u64 == 1u64
}

/// The probe for `k` from its home: `(s, true)` when slot `s` holds `k`; otherwise `(e, false)` where `e` is the first
/// free slot at or after the home (or the end), every slot before it from the home is occupied, and `k` is absent.
#[inline(always)]
pub fn probe(m: &KeyMap, k: u64) -> (r: (usize, bool))
    requires km_ok(*m),
    ensures
        r.1 ==> r.0 < m.nslots && occ(*m, r.0 as int) && m.keys@[r.0 as int] == k,
        !r.1 ==> !km_has(*m, k) && home(*m, k) <= r.0 <= m.nslots && (r.0 < m.nslots ==> !occ(*m, r.0 as int))
            && forall|j: int| home(*m, k) <= j < r.0 ==> #[trigger] occ(*m, j),
    no_unwind
{
    if m.sorted {
        return probe_sorted(m, k);
    }
    let h = home_slot(m, k);
    proof { lemma_km_sizes(*m); }
    let mut s = h;
    while s < m.nslots
        invariant
            km_ok(*m), m.keys@.len() == m.nslots, h as int == home(*m, k), h <= s <= m.nslots,
            probed(*m, k, h as int, s as int),
        decreases m.nslots - s,
    {
        if !is_occ(m, s) {
            proof { lemma_absent(*m, k, s as int); }
            return (s, false);
        }
        if m.keys[s] == k {
            return (s, true);
        }
        proof { lemma_probed_step(*m, k, h as int, s as int); }
        s = s + 1;
    }
    proof { lemma_absent(*m, k, s as int); }
    (s, false)
}

/// `probe` in a sorted set: bisection; a miss answers the end (every slot is occupied).
#[inline(always)]
fn probe_sorted(m: &KeyMap, k: u64) -> (r: (usize, bool))
    requires km_ok(*m), m.sorted,
    ensures
        r.1 ==> r.0 < m.nslots && occ(*m, r.0 as int) && m.keys@[r.0 as int] == k,
        !r.1 ==> !km_has(*m, k) && home(*m, k) <= r.0 <= m.nslots && (r.0 < m.nslots ==> !occ(*m, r.0 as int))
            && forall|j: int| home(*m, k) <= j < r.0 ==> #[trigger] occ(*m, j),
    no_unwind
{
    proof { lemma_km_sizes(*m); lemma_km_sorted(*m); }
    let n = m.nslots;
    let k0 = m.keys[0];
    if k < k0 {
        proof {
            if km_has(*m, k) {
                let t = choose|t: int| 0 <= t < m.nslots && occ(*m, t) && #[trigger] m.keys@[t] == k;
                if t > 0 { assert(m.keys@[0] < m.keys@[t]); }
            }
            let y = k.wrapping_mul(MULT) >> m.shift;
            assert(y & 0u64 == 0u64) by (bit_vector);
        }
        return (n, false);
    }
    let mut lo: usize = 0;
    let mut hi: usize = n;
    // the directory's bucket of `k`, when its neighbours confirm it
    if m.dsh < 64 {
        let b = ((k - k0) >> m.dsh) as usize;
        if b < m.dir.len() && b + 1 < m.dir.len() {
            let l = m.dir[b];
            let h = m.dir[b + 1];
            if l <= h && h <= n && (l == 0 || m.keys[l - 1] < k) && (h == n || m.keys[h] > k) {
                proof {
                    assert forall|s: int| 0 <= s < l implies #[trigger] m.keys@[s] < k by {
                        if s < l - 1 { assert(m.keys@[s] < m.keys@[l - 1]); }
                    }
                    assert forall|s: int| h <= s < n implies #[trigger] m.keys@[s] > k by {
                        if s > h { assert(m.keys@[h as int] < m.keys@[s]); }
                    }
                }
                lo = l;
                hi = h;
            }
        }
    }
    while lo < hi
        invariant
            km_ok(*m), m.sorted, sorted_ok(*m), m.keys@.len() == n, n == m.nslots, lo <= hi <= n,
            forall|s: int| 0 <= s < lo ==> #[trigger] m.keys@[s] < k,
            forall|s: int| hi <= s < n ==> #[trigger] m.keys@[s] > k,
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        let x = m.keys[mid];
        if x == k {
            return (mid, true);
        }
        if x < k {
            proof {
                assert forall|s: int| 0 <= s < mid + 1 implies #[trigger] m.keys@[s] < k by {
                    if s < mid { assert(m.keys@[s] < m.keys@[mid as int]); }
                }
            }
            lo = mid + 1;
        } else {
            proof {
                assert forall|s: int| mid <= s < n implies #[trigger] m.keys@[s] > k by {
                    if s > mid { assert(m.keys@[mid as int] < m.keys@[s]); }
                }
            }
            hi = mid;
        }
    }
    proof {
        if km_has(*m, k) {
            let t = choose|t: int| 0 <= t < m.nslots && occ(*m, t) && #[trigger] m.keys@[t] == k;
            if t < lo { assert(m.keys@[t] < k); } else { assert(m.keys@[t] > k); }
        }
        let y = k.wrapping_mul(MULT) >> m.shift;
        assert(y & 0u64 == 0u64) by (bit_vector);
        assert(home(*m, k) == 0);
    }
    (n, false)
}

/// The slots `[h, s)` are occupied by other keys than `k`.
pub open spec fn probed(m: KeyMap, k: u64, h: int, s: int) -> bool {
    &&& forall|j: int| h <= j < s ==> #[trigger] occ(m, j)
    &&& forall|j: int| h <= j < s ==> #[trigger] m.keys@[j] != k
}

/// One more probed slot `s` (occupied, without `k`).
proof fn lemma_probed_step(m: KeyMap, k: u64, h: int, s: int)
    requires probed(m, k, h, s), occ(m, s), m.keys@[s] != k,
    ensures probed(m, k, h, s + 1),
{
    assert forall|j: int| h <= j < s + 1 implies #[trigger] occ(m, j) by {
        if j < s { assert(occ(m, j)); }
    }
    assert forall|j: int| h <= j < s + 1 implies #[trigger] m.keys@[j] != k by {
        if j < s { assert(m.keys@[j] != k); }
    }
}

/// The slot of `k`, if `k` is in the set.
#[inline(always)]
pub fn find(m: &KeyMap, k: u64) -> (r: Option<usize>)
    requires km_ok(*m),
    ensures
        r matches Some(s) ==> s < m.nslots && occ(*m, s as int) && m.keys@[s as int] == k,
        r is None ==> !km_has(*m, k),
    no_unwind
{
    let (s, hit) = probe(m, k);
    if hit { Some(s) } else { None }
}

/// A probe for `k` that passed occupied slots without `k` from its home to `e`, where `e` is free or the end: `k` is
/// not in the set (a slot `t` holding `k` would have its whole chain from `k`'s home occupied).
proof fn lemma_absent(m: KeyMap, k: u64, e: int)
    requires
        km_ok(m), home(m, k) <= e <= m.nslots,
        e < m.nslots ==> !occ(m, e),
        probed(m, k, home(m, k), e),
    ensures !km_has(m, k),
{
    reveal(km_ok);
    if km_has(m, k) {
        let t = choose|t: int| 0 <= t < m.nslots && occ(m, t) && #[trigger] m.keys@[t] == k;
        assert(chain_ok(m, t));
        if t < e {
            assert(m.keys@[t] != k);
        } else if t > e {
            assert(occ(m, e));
        }
    }
}

/// An empty set with room for about `n` keys: a home range of a power of two at least `2n` (at least 64, at most
/// 2^29), and an eighth of it (plus 64) overflow slots.
pub fn new_map(n: usize) -> (m: KeyMap)
    ensures km_ok(m), forall|k: u64| !#[trigger] km_has(m, k),
{
    let mut hr: usize = 64;
    let mut lg: u64 = 6;
    while hr / 2 < n && hr <= 0x1000_0000 && lg < 63
        invariant 64 <= hr <= 0x2000_0000, 6 <= lg <= 63,
        decreases 0x2000_0000 - hr,
    {
        hr = hr * 2;
        lg = lg + 1;
    }
    let nslots = hr + hr / 8 + 64;
    let keys = zeros_u64(nslots);
    let used = zeros_u64(nslots / 64 + 1);
    let m = KeyMap { keys, used, shift: 64 - lg, hmask: (hr - 1) as u64, nslots, sorted: false, dir: Vec::new(), dsh: 64 };
    proof {
        reveal(km_ok);
        assert forall|s: int| 0 <= s < nslots implies !occ(m, s) by {
            assert(s / 64 < nslots / 64 + 1) by (nonlinear_arith) requires 0 <= s < nslots;
            lemma_bit_zero((s % 64) as u64);
        }
    }
    m
}

/// Occupying slot `s`: the occupancy of every other slot is unchanged.
proof fn lemma_occ_set(m: KeyMap, m2: KeyMap, s: int, w: u64)
    requires
        m.used@.len() == m.nslots / 64 + 1, 0 <= s < m.nslots, m2.nslots == m.nslots, m2.used@.len() == m.used@.len(),
        w == m.used@[s / 64],
        m2.used@ == m.used@.update(s / 64, w | (1u64 << ((s % 64) as u64))),
    ensures forall|t: int| 0 <= t < m.nslots ==> #[trigger] occ(m2, t) == (occ(m, t) || t == s),
{
    assert forall|t: int| 0 <= t < m.nslots implies #[trigger] occ(m2, t) == (occ(m, t) || t == s) by {
        assert(t / 64 < m.nslots / 64 + 1) by (nonlinear_arith) requires 0 <= t < m.nslots;
        if t / 64 == s / 64 {
            lemma_bit_or(w, 1, (s % 64) as u64, (t % 64) as u64);
            if t != s { assert(t % 64 != s % 64); }
        } else {
            assert(m2.used@[t / 64] == m.used@[t / 64]);
            if t == s { assert(false); }
        }
    }
}

/// Placing an absent key `k` in the free slot `s` that ends its probe keeps the set well formed and adds just `k`.
proof fn lemma_insert_at(m0: KeyMap, m: KeyMap, k: u64, s: int, w: u64)
    requires
        km_ok(m0), 0 <= s < m0.nslots, !occ(m0, s), !km_has(m0, k), home(m0, k) <= s,
        forall|j: int| home(m0, k) <= j < s ==> #[trigger] occ(m0, j),
        m.nslots == m0.nslots, m.shift == m0.shift, m.hmask == m0.hmask, m.sorted == m0.sorted,
        m.keys@ == m0.keys@.update(s, k),
        w == m0.used@[s / 64],
        m.used@ == m0.used@.update(s / 64, w | (1u64 << ((s % 64) as u64))),
    ensures
        km_ok(m), keeps(m0, m), occ(m, s), m.keys@[s] == k,
        forall|x: u64| #[trigger] km_has(m, x) == (km_has(m0, x) || x == k),
        forall|x: int| 0 <= x < m.nslots && x != s ==> #[trigger] occ(m, x) == occ(m0, x),
{
    reveal(km_ok);
    if m0.sorted { assert(occ(m0, s)); }
    assert(s / 64 < m0.nslots / 64 + 1) by (nonlinear_arith) requires 0 <= s < m0.nslots;
    lemma_occ_set(m0, m, s, w);
    assert forall|t: int| 0 <= t < m.nslots && #[trigger] occ(m, t) implies chain_ok(m, t) by {
        if t != s {
            assert(chain_ok(m0, t));
            assert forall|j: int| home(m, m.keys@[t]) <= j < t implies #[trigger] occ(m, j) by {
                assert(occ(m0, j));
            }
        } else {
            assert forall|j: int| home(m, m.keys@[t]) <= j < t implies #[trigger] occ(m, j) by {
                assert(occ(m0, j));
            }
        }
    }
    assert forall|a: int, b: int| 0 <= a < m.nslots && 0 <= b < m.nslots && a != b && occ(m, a) && occ(m, b)
        implies #[trigger] m.keys@[a] != #[trigger] m.keys@[b] by {
        if a != s && b != s {
            assert(m0.keys@[a] != m0.keys@[b]);
        } else if a == s {
            assert(occ(m0, b));
            if m0.keys@[b] == k { assert(km_has(m0, k)); }
        } else {
            assert(occ(m0, a));
            if m0.keys@[a] == k { assert(km_has(m0, k)); }
        }
    }
    assert forall|x: u64| #[trigger] km_has(m, x) == (km_has(m0, x) || x == k) by {
        if km_has(m0, x) {
            let t = choose|t: int| 0 <= t < m0.nslots && occ(m0, t) && #[trigger] m0.keys@[t] == x;
            assert(t != s);
            assert(occ(m, t) && m.keys@[t] == x);
        }
        if x == k {
            assert(occ(m, s) && m.keys@[s] == x);
        }
        if km_has(m, x) {
            let t = choose|t: int| 0 <= t < m.nslots && occ(m, t) && #[trigger] m.keys@[t] == x;
            if t != s { assert(occ(m0, t) && m0.keys@[t] == x); }
        }
    }
}

/// Adds `k` and returns its slot, or `None` when no free slot follows its home (then `m` is unchanged).
pub fn insert(m: &mut KeyMap, k: u64) -> (r: Option<usize>)
    requires km_ok(*old(m)),
    ensures
        km_ok(*final(m)), keeps(*old(m), *final(m)),
        r matches Some(s) ==> s < final(m).nslots && occ(*final(m), s as int) && final(m).keys@[s as int] == k,
        r is None ==> *final(m) == *old(m),
        forall|x: u64| #[trigger] km_has(*final(m), x) == (km_has(*old(m), x) || (r is Some && x == k)),
        r matches Some(s) ==> forall|x: int| 0 <= x < final(m).nslots && x != s
            ==> #[trigger] occ(*final(m), x) == occ(*old(m), x) && final(m).keys@[x] == old(m).keys@[x],
{
    let ghost m0 = *m;
    let (s, hit) = probe(m, k);
    if hit {
        proof {
            assert(km_has(m0, k));
            assert forall|x: u64| #[trigger] km_has(*m, x) == (km_has(m0, x) || x == k) by {}
        }
        return Some(s);
    }
    proof { lemma_km_sizes(*m); }
    if s >= m.nslots {
        return None;
    }
    proof { assert(s / 64 < m.nslots / 64 + 1) by (nonlinear_arith) requires s < m.nslots; }
    m.keys.set(s, k);
    let w = m.used[s / 64];
    m.used.set(s / 64, w | (1u64 << ((s % 64) as u64)));
    proof { lemma_insert_at(m0, *m, k, s as int, w); }
    Some(s)
}

// ------------------------------------------------------------------------------------------------ robust sets

/// The longest probe and the longest run of occupied slots that `key_set` keeps hashed (at load 1/2 the longest run
/// of a well-spread set of 2^28 keys is about 100 slots).
pub const MAX_RUN: usize = 256;

/// A set of the keys `ks` (each key of `ks` is in it unless a set of the size cannot hold it, which leaves it for the
/// caller's slow path): hashed when the keys spread, else sorted.
pub fn key_set(ks: &Vec<u64>) -> (m: KeyMap)
    ensures km_ok(m),
{
    let n = ks.len();
    let mut m = new_map(n);
    let budget: usize = if n < 0x1000_0000 { 2 * n + 1024 } else { usize::MAX };
    let mut steps: usize = 0;
    let mut ok = true;
    let mut i: usize = 0;
    while i < n && ok
        invariant km_ok(m), i <= n, n == ks@.len(), steps <= budget,
        decreases n - i,
    {
        let k = ks[i];
        let h = home_slot(&m, k);
        match insert(&mut m, k) {
            Some(s) => {
                let d: usize = if s >= h { s - h } else { 0 };
                if d > MAX_RUN || d > budget - steps {
                    ok = false;
                } else {
                    steps = steps + d;
                }
            },
            None => {
                ok = false;
            },
        }
        i = i + 1;
    }
    if ok && longest_run(&m) <= MAX_RUN {
        return m;
    }
    let mut v: Vec<u64> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant i <= n, n == ks@.len(),
        decreases n - i,
    {
        v.push(ks[i]);
        i = i + 1;
    }
    sorted_map(v)
}

/// A set of the keys `ks` with, per occupied slot, the position `kv[slot]` of its key in `ks`; with `r.2` (checked)
/// every slot's position holds the slot's key and every key of `ks` is in the set.
pub fn key_index(ks: &Vec<u64>) -> (r: (KeyMap, Vec<usize>, bool))
    ensures
        km_ok(r.0), r.1@.len() == r.0.nslots,
        r.2 ==> forall|s: int| 0 <= s < r.0.nslots && #[trigger] occ(r.0, s) ==> r.1@[s] < ks@.len() && ks@[r.1@[s] as int] == r.0.keys@[s],
        r.2 ==> forall|i: int| 0 <= i < ks@.len() ==> km_has(r.0, #[trigger] ks@[i]),
{
    let n = ks.len();
    let km = key_set(ks);
    proof { lemma_km_sizes(km); }
    let mut kv = zeros_usize(km.nslots);
    let mut all = true;
    let mut i: usize = 0;
    while i < n
        invariant
            n == ks@.len(), i <= n, km_ok(km), kv@.len() == km.nslots,
            all ==> forall|j: int| 0 <= j < i ==> km_has(km, #[trigger] ks@[j]),
        decreases n - i,
    {
        match find(&km, ks[i]) {
            Some(s) => {
                kv.set(s, i);
                proof {
                    if all {
                        assert forall|j: int| 0 <= j < i + 1 implies km_has(km, #[trigger] ks@[j]) by {
                            if j == i as int { assert(occ(km, s as int) && km.keys@[s as int] == ks@[j]); }
                        }
                    }
                }
            },
            None => {
                all = false;
            },
        }
        i = i + 1;
    }
    let ns = km.nslots;
    let mut s: usize = 0;
    while s < ns && all
        invariant
            n == ks@.len(), s <= ns, ns == km.nslots, km_ok(km), kv@.len() == ns, km.keys@.len() == ns,
            all ==> forall|j: int| 0 <= j < n ==> km_has(km, #[trigger] ks@[j]),
            all ==> forall|x: int| 0 <= x < s && #[trigger] occ(km, x) ==> kv@[x] < n && ks@[kv@[x] as int] == km.keys@[x],
        decreases ns - s,
    {
        if is_occ(&km, s) {
            let j = kv[s];
            if !(j < n && ks[j] == km.keys[s]) {
                all = false;
            }
        }
        s = s + 1;
    }
    (km, kv, all)
}

/// The longest run of occupied slots of `m` (capped near 2^30).
fn longest_run(m: &KeyMap) -> (r: usize)
    requires km_ok(*m),
{
    let nw = m.used.len();
    let mut best: usize = 0;
    let mut run: usize = 0;
    let mut w: usize = 0;
    while w < nw
        invariant w <= nw, nw == m.used@.len(), run <= 0x4000_0040, best <= 0x4000_0040,
        decreases nw - w,
    {
        let x = m.used[w];
        if x == 0xFFFF_FFFF_FFFF_FFFFu64 {
            if run < 0x4000_0000 { run = run + 64; }
        } else if x == 0 {
            run = 0;
        } else {
            let mut b: u64 = 0;
            while b < 64
                invariant b <= 64, run <= 0x4000_0040, best <= 0x4000_0040,
                decreases 64 - b,
            {
                if (x >> b) & 1u64 == 1u64 {
                    if run < 0x4000_0000 { run = run + 1; }
                } else {
                    if run > best { best = run; }
                    run = 0;
                }
                b = b + 1;
            }
        }
        if run > best { best = run; }
        w = w + 1;
    }
    best
}

/// One pass of a radix sort on the byte at bit `sh`: `src` stably by that byte into `dst`; `false` (and `dst` not
/// written) when every key has the same byte. Only the length of `dst` is proved: a wrong order costs speed only.
fn radix_pass(src: &Vec<u64>, dst: &mut Vec<u64>, sh: u64) -> (moved: bool)
    requires sh < 64, old(dst)@.len() == src@.len(),
    ensures final(dst)@.len() == src@.len(),
{
    let n = src.len();
    let mut cnt = zeros_usize(256);
    let mut i: usize = 0;
    while i < n
        invariant cnt@.len() == 256, i <= n, n == src@.len(), sh < 64, dst@.len() == n,
        decreases n - i,
    {
        let y = src[i] >> sh;
        let d = (y & 255u64) as usize;
        proof { assert(y & 255u64 <= 255u64) by (bit_vector); }
        if cnt[d] < n { cnt[d] = cnt[d] + 1; }
        i = i + 1;
    }
    let mut d: usize = 0;
    while d < 256
        invariant cnt@.len() == 256, d <= 256, dst@.len() == n, n == src@.len(),
        decreases 256 - d,
    {
        if cnt[d] == n {
            return false;
        }
        d = d + 1;
    }
    let mut pos = zeros_usize(256);
    let mut acc: usize = 0;
    let mut d: usize = 0;
    while d < 256
        invariant cnt@.len() == 256, pos@.len() == 256, d <= 256, dst@.len() == n, n == src@.len(),
        decreases 256 - d,
    {
        pos[d] = acc;
        acc = if cnt[d] <= usize::MAX - acc { acc + cnt[d] } else { usize::MAX };
        d = d + 1;
    }
    let mut i: usize = 0;
    while i < n
        invariant pos@.len() == 256, i <= n, n == src@.len(), dst@.len() == n, sh < 64,
        decreases n - i,
    {
        let x = src[i];
        let y = x >> sh;
        let d = (y & 255u64) as usize;
        proof { assert(y & 255u64 <= 255u64) by (bit_vector); }
        let p = pos[d];
        if p < n {
            dst[p] = x;
            pos[d] = p + 1;
        }
        i = i + 1;
    }
    true
}

/// The keys `v` in ascending order (a radix sort by bytes; a byte that every key shares costs one counting pass).
pub fn radix_sort(v: Vec<u64>) -> (r: Vec<u64>)
{
    let n = v.len();
    let mut a = v;
    let mut b = zeros_u64(n);
    let mut pass: u64 = 0;
    while pass < 8
        invariant a@.len() == n, b@.len() == n, pass <= 8,
        decreases 8 - pass,
    {
        if radix_pass(&a, &mut b, pass * 8) {
            let t = a;
            a = b;
            b = t;
        }
        pass = pass + 1;
    }
    a
}

/// The directory of the ascending keys `ks` (nonempty): a power of two of buckets, at least the key count (at most
/// 2^26), over the range from the first key to the last; `dir[b]` the first slot of bucket `b` or later. Only its
/// shape is proved: `probe` checks each answer.
fn directory(ks: &Vec<u64>) -> (r: (Vec<usize>, u64))
    requires ks@.len() >= 1,
{
    let n = ks.len();
    let k0 = ks[0];
    let span = ks[n - 1].wrapping_sub(k0);
    let mut nb: usize = 1;
    while nb < n && nb < 0x200_0000
        invariant 1 <= nb <= 0x400_0000,
        decreases 0x400_0000 - nb,
    {
        nb = nb * 2;
    }
    let mut dsh: u64 = 0;
    while dsh < 63 && (span >> dsh) >= nb as u64
        invariant dsh <= 63,
        decreases 63 - dsh,
    {
        dsh = dsh + 1;
    }
    let mut dir: Vec<usize> = Vec::new();
    let mut s: usize = 0;
    let mut b: usize = 0;
    while b <= nb
        invariant s <= n, n == ks@.len(), b <= nb + 1, nb <= 0x400_0000, dsh <= 63,
        decreases nb + 1 - b,
    {
        while s < n && ((ks[s].wrapping_sub(k0) >> dsh) as usize) < b
            invariant s <= n, n == ks@.len(), dsh <= 63,
            decreases n - s,
        {
            s = s + 1;
        }
        dir.push(s);
        b = b + 1;
    }
    (dir, dsh)
}

/// A sorted set of the keys `v` (each once; a key that the sort misplaces is left out).
pub fn sorted_map(v: Vec<u64>) -> (m: KeyMap)
    ensures km_ok(m),
{
    let a = radix_sort(v);
    let mut out: Vec<u64> = Vec::new();
    let mut i: usize = 0;
    while i < a.len()
        invariant
            i <= a@.len(),
            forall|s: int, t: int| 0 <= s < t < out@.len() ==> #[trigger] out@[s] < #[trigger] out@[t],
        decreases a@.len() - i,
    {
        let x = a[i];
        let n = out.len();
        if n == 0 || out[n - 1] < x {
            let ghost o0 = out@;
            out.push(x);
            proof {
                assert forall|s: int, t: int| 0 <= s < t < out@.len() implies #[trigger] out@[s] < #[trigger] out@[t] by {
                    if t == n as int {
                        if s < n - 1 { assert(o0[s] < o0[n - 1]); }
                    } else {
                        assert(o0[s] < o0[t]);
                    }
                }
            }
        }
        i = i + 1;
    }
    let n = out.len();
    if n == 0 {
        return new_map(0);
    }
    let nw = n / 64 + 1;
    let mut used: Vec<u64> = Vec::new();
    let mut w: usize = 0;
    while w < nw
        invariant w <= nw, used@.len() == w, forall|j: int| 0 <= j < w ==> #[trigger] used@[j] == 0xFFFF_FFFF_FFFF_FFFFu64,
        decreases nw - w,
    {
        used.push(0xFFFF_FFFF_FFFF_FFFFu64);
        w = w + 1;
    }
    let (dir, dsh) = directory(&out);
    let m = KeyMap { keys: out, used, shift: 0, hmask: 0, nslots: n, sorted: true, dir, dsh };
    proof {
        reveal(km_ok);
        assert forall|s: int| 0 <= s < n implies #[trigger] occ(m, s) by {
            assert(s / 64 < nw) by (nonlinear_arith) requires 0 <= s < n, nw == n / 64 + 1;
            let u = (s % 64) as u64;
            assert(u < 64);
            assert((0xFFFF_FFFF_FFFF_FFFFu64 >> u) & 1u64 == 1u64) by (bit_vector) requires u < 64;
        }
        assert forall|k: u64| home(m, k) == 0 by {
            let y = k.wrapping_mul(MULT) >> 0u64;
            assert(y & 0u64 == 0u64) by (bit_vector);
        }
        assert forall|s: int| 0 <= s < n && #[trigger] occ(m, s) implies chain_ok(m, s) by {
            assert(home(m, m.keys@[s]) == 0);
        }
        assert forall|s: int, t: int| 0 <= s < n && 0 <= t < n && s != t && occ(m, s) && occ(m, t)
            implies #[trigger] m.keys@[s] != #[trigger] m.keys@[t] by {
            if s < t { assert(m.keys@[s] < m.keys@[t]); } else { assert(m.keys@[t] < m.keys@[s]); }
        }
    }
    m
}

// ------------------------------------------------------------------------------------------------ the filter

/// The multipliers of the filter hashes (odd; independent of `MULT`): one picks the word, one the three bits.
pub const FMULT: u64 = 0xC2B2_AE3D_27D4_EB4F;
pub const BMULT: u64 = 0x1656_67B1_9E37_79F9;

/// A blocked filter: key `k` sets three bits (`fmk`) of one word (`fidx`), so a test is one word read.
pub struct KeyFilter {
    pub bits: Vec<u64>,
    pub fmask: u64,
}

/// The word of key `k`.
pub open spec fn fidx(f: KeyFilter, k: u64) -> int { ((k.wrapping_mul(FMULT) >> 32u64) & f.fmask) as int }

/// The three bits of key `k` (from the top 18 bits of a second hash; they may coincide).
pub open spec fn fmk(k: u64) -> u64 {
    let g = k.wrapping_mul(BMULT);
    (1u64 << (g >> 58u64)) | (1u64 << ((g >> 52u64) & 63u64)) | (1u64 << ((g >> 46u64) & 63u64))
}

/// Key `k` passes the filter: its word has its bits.
pub open spec fn fhas(f: KeyFilter, k: u64) -> bool { f.bits@[fidx(f, k)] & fmk(k) == fmk(k) }

/// Every key of `m` passes the filter.
pub open spec fn filt_ok(f: KeyFilter, m: KeyMap) -> bool {
    &&& f.bits@.len() == f.fmask + 1
    &&& f.fmask < 0x200_0000
    &&& forall|s: int| 0 <= s < m.nslots && #[trigger] occ(m, s) ==> fhas(f, m.keys@[s])
}

#[inline(always)]
pub fn filter_bits(k: u64) -> (b: u64)
    ensures b == fmk(k),
    no_unwind
{
    let g = k.wrapping_mul(BMULT);
    let a = g >> 58u64;
    let b = (g >> 52u64) & 63u64;
    let c = (g >> 46u64) & 63u64;
    proof {
        assert(g >> 58u64 < 64) by (bit_vector);
        assert((g >> 52u64) & 63u64 < 64) by (bit_vector);
        assert((g >> 46u64) & 63u64 < 64) by (bit_vector);
    }
    (1u64 << a) | (1u64 << b) | (1u64 << c)
}

#[inline(always)]
pub fn filter_index(f: &KeyFilter, k: u64) -> (i: usize)
    requires f.fmask < 0x200_0000,
    ensures i as int == fidx(*f, k), i <= f.fmask,
    no_unwind
{
    let x = k.wrapping_mul(FMULT) >> 32u64;
    let fm = f.fmask;
    proof { assert(x & fm <= fm) by (bit_vector); }
    (x & fm) as usize
}

/// Whether `k` passes the filter.
#[inline(always)]
pub fn filter_test(f: &KeyFilter, k: u64) -> (r: bool)
    requires f.bits@.len() == f.fmask + 1, f.fmask < 0x200_0000,
    ensures r == fhas(*f, k),
    no_unwind
{
    let i = filter_index(f, k);
    let b = filter_bits(k);
    f.bits[i] & b == b
}

/// A key of `m` passes the filter.
pub proof fn lemma_filter_sound(f: KeyFilter, m: KeyMap, k: u64)
    requires filt_ok(f, m), km_has(m, k),
    ensures fhas(f, k),
{
    let s = choose|s: int| 0 <= s < m.nslots && occ(m, s) && #[trigger] m.keys@[s] == k;
}

/// Whether `k` may be in `m`: `false` only when it is not.
#[inline(always)]
pub fn may_have(f: &KeyFilter, k: u64, Ghost(m): Ghost<KeyMap>) -> (r: bool)
    requires filt_ok(*f, m),
    ensures !r ==> !km_has(m, k),
    no_unwind
{
    let r = filter_test(f, k);
    proof { if !r && km_has(m, k) { lemma_filter_sound(*f, m, k); } }
    r
}

/// The filter of `m`, with a power of two of words at least `n / 8` for about `n` keys (8 to 16 bits per key; at
/// least 1 word, at most 2^24): three bits per key in one word give about 3% false positives at 8 bits per key (a
/// larger filter leaves the core's cache, which costs the per-row test more than the false positives).
pub fn filter_of(m: &KeyMap, n: usize) -> (f: KeyFilter)
    requires km_ok(*m),
    ensures filt_ok(f, *m),
{
    proof { lemma_km_sizes(*m); }
    let want: usize = if n < 0x1000_0000 { n / 8 } else { 0x200_0000 };
    let mut nw: usize = 1;
    while nw < want && nw < 0x80_0000
        invariant 1 <= nw <= 0x100_0000,
        decreases 0x100_0000 - nw,
    {
        nw = nw * 2;
    }
    let fmask = (nw - 1) as u64;
    let mut f = KeyFilter { bits: zeros_u64(nw), fmask };
    let mut s: usize = 0;
    while s < m.nslots
        invariant
            km_ok(*m), m.keys@.len() == m.nslots, m.used@.len() == m.nslots / 64 + 1,
            f.bits@.len() == f.fmask + 1, f.fmask < 0x200_0000,
            forall|t: int| 0 <= t < s && #[trigger] occ(*m, t) ==> fhas(f, m.keys@[t]),
            s <= m.nslots,
        decreases m.nslots - s,
    {
        if is_occ(m, s) {
            let k = m.keys[s];
            let i = filter_index(&f, k);
            let b = filter_bits(k);
            let ghost f0 = f;
            let w = f.bits[i];
            f.bits.set(i, w | b);
            proof {
                assert((w | b) & b == b) by (bit_vector);
                assert forall|t: int| 0 <= t < s + 1 && #[trigger] occ(*m, t) implies fhas(f, m.keys@[t]) by {
                    if t < s {
                        let kt = m.keys@[t];
                        assert(fhas(f0, kt));
                        if fidx(f, kt) == i as int {
                            let mt = fmk(kt);
                            assert(w & mt == mt ==> (w | b) & mt == mt) by (bit_vector);
                        }
                    }
                }
            }
        }
        s = s + 1;
    }
    f
}

} // verus!
