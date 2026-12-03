//! Hash map from the keys of the selected rows of an `i64` key column to their rows: `np = 2^pb` partitions of
//! `len` slots, each with a filter of `64 fw` bits, built in parallel (one task per partition, from the rows that
//! partition tasks listed for it: `PartOut`, `km_build_lists`) and probed from any thread (`km_find`).
//!
//! A slot is `(key, row + 1)`; `row + 1 == 0` marks a free slot, so every `i64` key can be stored. From one 64-bit
//! mix of the key: the partition is the top 6 bits (mod `np`), the home slot the low 32 bits scaled to `len`, the
//! filter bit bits 32..58 scaled to the filter size. A probe first tests the filter bit (a clear bit proves the key
//! absent), then probes linearly from the home slot, wrapping inside the partition. Invariant (`table_ok`): every used slot holds the key of a selected row of its
//! partition, and every slot between a used slot's home and the slot itself is used, so a probe that meets a free
//! slot proves the key absent. A probe or an insertion that finds no free slot in `len` steps reports `Unknown` /
//! failure instead of an answer; the caller then sizes the map again or takes another path. Each task allocates the
//! buffers it fills (its partitioned lists; its partition's table and filter).
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::agent::common::bits::*;
use crate::agent::common::tz::{tz64, tz_table_array};
use crate::agent::plan::{split_at, lemma_split};
use crate::agent::common::fresh::*;

verus! {

/// `x * c` modulo `2^64`.
pub open spec fn mul64(x: u64, c: u64) -> u64 {
    ((x as nat * c as nat) % 0x1_0000_0000_0000_0000nat) as u64
}

/// The 64-bit finalizer of MurmurHash3 applied to the key's bits xor the map's seed.
#[verifier::opaque]
pub open spec fn mix(k: i64, sd: u64) -> u64 {
    let x0 = (k as u64) ^ sd;
    let x1 = mul64(x0 ^ (x0 >> 33u64), 0xff51_afd7_ed55_8ccdu64);
    let x2 = mul64(x1 ^ (x1 >> 33u64), 0xc4ce_b9fe_1a85_ec53u64);
    x2 ^ (x2 >> 33u64)
}

#[inline(always)]
pub fn mix_exec(k: i64, sd: u64) -> (h: u64)
    ensures h == mix(k, sd),
    no_unwind
{
    proof { reveal(mix); }
    let x0 = (k as u64) ^ sd;
    let x1 = (x0 ^ (x0 >> 33u64)).wrapping_mul(0xff51_afd7_ed55_8ccdu64);
    let x2 = (x1 ^ (x1 >> 33u64)).wrapping_mul(0xc4ce_b9fe_1a85_ec53u64);
    x2 ^ (x2 >> 33u64)
}

/// The partition of a hash among `np` partitions.
#[verifier::opaque]
pub open spec fn part_of(h: u64, np: int) -> int {
    ((h >> 58u64) as int) % np
}

/// The home slot of a hash in a partition of `len` slots: the low 32 bits scaled to `len`.
#[verifier::opaque]
pub open spec fn home_of(h: u64, len: int) -> int {
    (((h as int) % 0x1_0000_0000) * len) / 0x1_0000_0000
}

/// The filter word of a hash in a filter of `fw` words: bits 32..58 scaled to `fw`.
#[verifier::opaque]
pub open spec fn fword(h: u64, fw: int) -> int {
    ((((h >> 32u64) as int) % 0x400_0000) * fw) / 0x400_0000
}

/// The two filter bits of a hash inside its word: bits 0..6 and 6..12 of the hash.
pub open spec fn fmask(h: u64) -> u64 {
    (1u64 << (h & 63u64)) | (1u64 << ((h >> 6u64) & 63u64))
}

/// Filter `f` of `fw` words has both bits of hash `h` set.
pub open spec fn fhas(f: Seq<u64>, h: u64, fw: int) -> bool {
    f[fword(h, fw)] & fmask(h) == fmask(h)
}

/// Every partition is in `0..np`.
pub proof fn lemma_part_range(np: int)
    requires np > 0,
    ensures forall|h: u64| 0 <= #[trigger] part_of(h, np) < np,
{
    reveal(part_of);
}

/// `x * n / 2^b < n` for `x < 2^b`.
proof fn lemma_scale(x: int, n: int, b: int)
    requires 0 <= x < b, n > 0, b > 0,
    ensures 0 <= (x * n) / b < n,
{
    assert(0 <= x * n) by (nonlinear_arith) requires 0 <= x, n > 0;
    assert(x * n < b * n) by (nonlinear_arith) requires 0 <= x < b, n > 0;
    assert((x * n) / b < n) by (nonlinear_arith) requires 0 <= x * n < b * n, b > 0;
    assert(0 <= (x * n) / b) by (nonlinear_arith) requires 0 <= x * n, b > 0;
}

/// `x & (2^b - 1) == x mod 2^b`.
pub proof fn lemma_mask_mod(x: u64, b: u64)
    requires b < 64,
    ensures
        x & sub(1u64 << b, 1u64) == x % (1u64 << b),
        (1u64 << b) >= 1,
{
    assert(x & sub(1u64 << b, 1u64) == x % (1u64 << b)) by (bit_vector) requires b < 64;
    assert((1u64 << b) >= 1) by (bit_vector) requires b < 64;
}

/// The slot `d` steps after `h`, wrapping at `len`.
pub open spec fn slot_at(h: int, d: int, len: int) -> int {
    if h + d < len { h + d } else { h + d - len }
}

/// The number of steps from `h` to `s`, wrapping at `len`.
pub open spec fn dist(h: int, s: int, len: int) -> int {
    if s >= h { s - h } else { s + len - h }
}

pub proof fn lemma_dist(h: int, s: int, len: int)
    requires 0 <= h < len, 0 <= s < len,
    ensures 0 <= dist(h, s, len) < len, slot_at(h, dist(h, s, len), len) == s,
{
}

pub open spec fn used(t: Seq<(i64, usize)>, s: int) -> bool {
    t[s].1 != 0
}

/// The row of a used slot.
pub open spec fn row_of(t: Seq<(i64, usize)>, s: int) -> int {
    t[s].1 as int - 1
}

/// Partition `p` of `np`, `len` slots: every used slot holds the key of a selected row of the partition, and the
/// slots from its home up to it are used.
pub open spec fn table_ok(t: Seq<(i64, usize)>, p: int, np: int, len: int, keys: Seq<i64>, sel: spec_fn(int) -> bool, sd: u64) -> bool {
    &&& t.len() == len && len > 0 && np > 0
    &&& forall|s: int| 0 <= s < len && #[trigger] used(t, s) ==> {
            &&& 0 <= row_of(t, s) < keys.len()
            &&& keys[row_of(t, s)] == t[s].0
            &&& sel(row_of(t, s))
            &&& part_of(mix(t[s].0, sd), np) == p
        }
    &&& forall|s: int, d: int| 0 <= s < len && used(t, s) && 0 <= d < dist(home_of(mix(t[s].0, sd), len), s, len) ==>
            #[trigger] used(t, slot_at(home_of(mix(t[s].0, sd), len), d, len))
    &&& forall|s1: int, s2: int| 0 <= s1 < len && 0 <= s2 < len && s1 != s2 && #[trigger] used(t, s1) && #[trigger] used(t, s2) ==>
            t[s1].0 != t[s2].0
}

/// Some used slot holds `k`.
pub open spec fn table_has(t: Seq<(i64, usize)>, k: i64) -> bool {
    exists|s: int| 0 <= s < t.len() && #[trigger] used(t, s) && t[s].0 == k
}

/// Every selected row `r < m` of partition `p` has its key in the table.
pub open spec fn table_complete(t: Seq<(i64, usize)>, p: int, np: int, keys: Seq<i64>, sel: spec_fn(int) -> bool, m: int, sd: u64) -> bool {
    forall|r: int| 0 <= r < m && r < keys.len() && sel(r) && part_of(mix(keys[r], sd), np) == p ==> #[trigger] table_has(t, keys[r])
}

/// The result of a probe: the slot of the key, the key's absence, or no answer (the probe found no free slot).
pub enum Probe {
    Found(usize),
    Absent,
    Unknown,
}

/// A probe from `k`'s home that met used slots without `k` for `d` steps and then a free slot: `k` is absent.
proof fn lemma_absent(t: Seq<(i64, usize)>, p: int, np: int, len: int, keys: Seq<i64>, sel: spec_fn(int) -> bool, h: int, k: i64, d: int, sd: u64)
    requires
        table_ok(t, p, np, len, keys, sel, sd), h == home_of(mix(k, sd), len), 0 <= h < len, 0 <= d < len,
        !used(t, slot_at(h, d, len)),
        forall|e: int| 0 <= e < d ==> (#[trigger] t[slot_at(h, e, len)]).1 != 0 && t[slot_at(h, e, len)].0 != k,
    ensures !table_has(t, k),
{
    if table_has(t, k) {
        let s2 = choose|s2: int| 0 <= s2 < t.len() && #[trigger] used(t, s2) && t[s2].0 == k;
        lemma_dist(h, s2, len);
        let d2 = dist(h, s2, len);
        if d2 < d {
            assert(t[slot_at(h, d2, len)].1 != 0);
        } else if d2 > d {
            assert(used(t, slot_at(home_of(mix(t[s2].0, sd), len), d, len)));
        }
    }
}

/// Writing `(k, r + 1)` into the free slot `d` steps after `k`'s home, all slots before it used, keeps the table
/// consistent and adds `k`.
proof fn lemma_insert_ok(t0: Seq<(i64, usize)>, t1: Seq<(i64, usize)>, p: int, np: int, len: int, keys: Seq<i64>, sel: spec_fn(int) -> bool,
    h: int, k: i64, r: int, d: int, sd: u64)
    requires
        table_ok(t0, p, np, len, keys, sel, sd), h == home_of(mix(k, sd), len), 0 <= h < len, 0 <= d < len,
        !used(t0, slot_at(h, d, len)),
        forall|e: int| 0 <= e < d ==> (#[trigger] t0[slot_at(h, e, len)]).1 != 0,
        0 <= r < keys.len(), keys[r] == k, sel(r), part_of(mix(k, sd), np) == p, r + 1 <= usize::MAX,
        !table_has(t0, k),
        t1 == t0.update(slot_at(h, d, len), (k, (r + 1) as usize)),
    ensures
        table_ok(t1, p, np, len, keys, sel, sd),
        table_has(t1, k),
        forall|k2: i64| table_has(t0, k2) ==> table_has(t1, k2),
{
    let s = slot_at(h, d, len);
    lemma_dist(h, s, len);
    assert(dist(h, s, len) == d);
    assert forall|s2: int| 0 <= s2 < len && #[trigger] used(t1, s2) implies {
        &&& 0 <= row_of(t1, s2) < keys.len()
        &&& keys[row_of(t1, s2)] == t1[s2].0
        &&& sel(row_of(t1, s2))
        &&& part_of(mix(t1[s2].0, sd), np) == p
    } by {
        if s2 != s {
            assert(used(t0, s2));
        }
    }
    assert forall|s2: int, d2: int| 0 <= s2 < len && used(t1, s2)
        && 0 <= d2 < dist(home_of(mix(t1[s2].0, sd), len), s2, len) implies
        #[trigger] used(t1, slot_at(home_of(mix(t1[s2].0, sd), len), d2, len)) by {
        if s2 == s {
            assert(t0[slot_at(h, d2, len)].1 != 0);
        } else {
            assert(used(t0, s2));
            assert(used(t0, slot_at(home_of(mix(t0[s2].0, sd), len), d2, len)));
        }
    }
    assert forall|s1: int, s2: int| 0 <= s1 < len && 0 <= s2 < len && s1 != s2 && #[trigger] used(t1, s1) && #[trigger] used(t1, s2) implies
        t1[s1].0 != t1[s2].0 by {
        if s1 == s {
            assert(used(t0, s2));
        } else if s2 == s {
            assert(used(t0, s1));
        } else {
            assert(used(t0, s1) && used(t0, s2));
        }
    }
    assert(used(t1, s) && t1[s].0 == k);
    assert forall|k2: i64| table_has(t0, k2) implies table_has(t1, k2) by {
        let s2 = choose|s2: int| 0 <= s2 < t0.len() && #[trigger] used(t0, s2) && t0[s2].0 == k2;
        assert(used(t1, s2));
    }
}

/// Probe one partition table for `k` from its home slot `h`.
#[inline(always)]
pub fn table_find(t: &Vec<(i64, usize)>, len: usize, h: usize, k: i64, Ghost(p): Ghost<int>, Ghost(np): Ghost<int>,
    Ghost(keys): Ghost<Seq<i64>>, Ghost(sel): Ghost<spec_fn(int) -> bool>, Ghost(sd): Ghost<u64>) -> (r: Probe)
    requires
        table_ok(t@, p, np, len as int, keys, sel, sd),
        h as int == home_of(mix(k, sd), len as int), h < len,
    ensures
        r matches Probe::Found(s) ==> s < len && used(t@, s as int) && t@[s as int].0 == k,
        r is Absent ==> !table_has(t@, k),
    no_unwind
{
    let mut s = h;
    let mut d: usize = 0;
    while d < len
        invariant
            table_ok(t@, p, np, len as int, keys, sel, sd),
            h as int == home_of(mix(k, sd), len as int), 0 <= h < len,
            d <= len, d < len ==> s as int == slot_at(h as int, d as int, len as int),
            forall|e: int| 0 <= e < d ==> (#[trigger] t@[slot_at(h as int, e, len as int)]).1 != 0
                && t@[slot_at(h as int, e, len as int)].0 != k,
        decreases len - d,
    {
        let e = t[s];
        assert(e == t@[s as int]);
        if e.1 == 0 {
            proof {
                lemma_absent(t@, p, np, len as int, keys, sel, h as int, k, d as int, sd);
            }
            return Probe::Absent;
        }
        if e.0 == k {
            return Probe::Found(s);
        }
        let ghost d0 = d as int;
        proof {
            assert(t@[slot_at(h as int, d0, len as int)].1 != 0);
            assert(t@[slot_at(h as int, d0, len as int)].0 != k);
        }
        s = if s + 1 == len { 0 } else { s + 1 };
        d = d + 1;
    }
    Probe::Unknown
}

/// Insert selected row `r` (key `k`) into partition table `p`: `false` when no free slot was found.
fn table_insert(t: &mut Vec<(i64, usize)>, len: usize, h: usize, k: i64, r: usize, lim: usize, Ghost(p): Ghost<int>, Ghost(np): Ghost<int>,
    Ghost(keys): Ghost<Seq<i64>>, Ghost(sel): Ghost<spec_fn(int) -> bool>, Ghost(sd): Ghost<u64>) -> (res: (bool, usize))
    requires
        table_ok(old(t)@, p, np, len as int, keys, sel, sd),
        h as int == home_of(mix(k, sd), len as int), h < len,
        r < keys.len(), keys[r as int] == k, sel(r as int), part_of(mix(k, sd), np) == p, r < usize::MAX,
    ensures
        table_ok(final(t)@, p, np, len as int, keys, sel, sd),
        res.0 ==> table_has(final(t)@, k),
        res.1 <= lim,
        forall|k2: i64| table_has(old(t)@, k2) ==> table_has(final(t)@, k2),
        final(t)@.len() == old(t)@.len(),
        forall|s2: int| 0 <= s2 < len && #[trigger] used(final(t)@, s2) ==>
            (used(old(t)@, s2) && final(t)@[s2] == old(t)@[s2]) || final(t)@[s2].0 == k,
    no_unwind
{
    let mut s = h;
    let mut d: usize = 0;
    while d < len
        invariant
            table_ok(t@, p, np, len as int, keys, sel, sd), t@ == old(t)@,
            h as int == home_of(mix(k, sd), len as int), 0 <= h < len,
            r < keys.len(), keys[r as int] == k, sel(r as int), part_of(mix(k, sd), np) == p, r < usize::MAX,
            d <= len, d <= lim, d < len ==> s as int == slot_at(h as int, d as int, len as int),
            forall|e: int| 0 <= e < d ==> (#[trigger] t@[slot_at(h as int, e, len as int)]).1 != 0
                && t@[slot_at(h as int, e, len as int)].0 != k,
        decreases len - d,
    {
        if d >= lim {
            return (false, d);
        }
        let e = t[s];
        assert(e == t@[s as int]);
        if e.1 == 0 {
            let ghost t0 = t@;
            proof {
                lemma_absent(t0, p, np, len as int, keys, sel, h as int, k, d as int, sd);
            }
            t[s] = (k, r + 1);
            proof {
                lemma_insert_ok(t0, t@, p, np, len as int, keys, sel, h as int, k, r as int, d as int, sd);
                assert forall|s2: int| 0 <= s2 < len && #[trigger] used(t@, s2) implies
                    (used(t0, s2) && t@[s2] == t0[s2]) || t@[s2].0 == k by {
                    if s2 != s as int { assert(t@[s2] == t0[s2]); }
                }
            }
            return (true, d);
        }
        if e.0 == k {
            proof {
                assert(used(t@, s as int));
            }
            return (true, d);
        }
        proof {
            assert(t@[slot_at(h as int, d as int, len as int)].1 != 0);
            assert(t@[slot_at(h as int, d as int, len as int)].0 != k);
        }
        s = if s + 1 == len { 0 } else { s + 1 };
        d = d + 1;
    }
    (false, 0)
}

/// The map's shape: `np = 2^pb` partitions of `len` slots and `fw` filter words.
#[derive(Clone, Copy)]
pub struct KmShape {
    pub pb: u64,
    pub np: usize,
    pub len: usize,
    pub fw: usize,
    /// The seed of the hash (`mix`).
    pub seed: u64,
}

pub open spec fn shape_ok(sh: KmShape) -> bool {
    &&& sh.pb <= 6
    &&& sh.np as u64 == 1u64 << sh.pb
    &&& sh.np >= 1 && sh.np <= 64
    &&& 1 <= sh.len <= 0x1_0000_0000
    &&& 1 <= sh.fw <= 0x8000_0000
}

/// The partition, home slot, filter word and filter bits of key `k`.
#[inline(always)]
pub fn km_slot(sh: KmShape, k: i64) -> (r: (usize, usize, usize, u64))
    requires shape_ok(sh),
    ensures
        r.0 as int == part_of(mix(k, sh.seed), sh.np as int), r.0 < sh.np,
        r.1 as int == home_of(mix(k, sh.seed), sh.len as int), r.1 < sh.len,
        r.2 as int == fword(mix(k, sh.seed), sh.fw as int), r.2 < sh.fw,
        r.3 == fmask(mix(k, sh.seed)),
    no_unwind
{
    let h = mix_exec(k, sh.seed);
    proof {
        reveal(part_of);
        reveal(home_of);
        reveal(fword);
        lemma_mask_mod(h >> 58u64, sh.pb);
        assert(h & 0xFFFF_FFFFu64 == h % 0x1_0000_0000) by (bit_vector);
        assert((h >> 32u64) & 0x3FF_FFFFu64 == (h >> 32u64) % 0x400_0000) by (bit_vector);
    }
    let p = ((h >> 58u64) & (sh.np as u64 - 1)) as usize;
    let lo32 = h & 0xFFFF_FFFFu64;
    proof {
        assert(lo32 as int * sh.len as int <= 0xFFFF_FFFF * 0x1_0000_0000) by (nonlinear_arith)
            requires lo32 <= 0xFFFF_FFFF, sh.len <= 0x1_0000_0000;
    }
    let prod = lo32 * (sh.len as u64);
    let s64 = prod >> 32u64;
    proof {
        assert(prod >> 32u64 == prod / 0x1_0000_0000) by (bit_vector);
        lemma_scale(lo32 as int, sh.len as int, 0x1_0000_0000);
        assert(s64 < sh.len);
    }
    let s = s64 as usize;
    let mid = (h >> 32u64) & 0x3FF_FFFFu64;
    let fw = sh.fw as u64;
    proof {
        assert(mid as int * fw as int <= 0x3FF_FFFF * 0x8000_0000) by (nonlinear_arith)
            requires mid <= 0x3FF_FFFF, fw <= 0x8000_0000;
    }
    let fprod = mid * fw;
    let w64 = fprod >> 26u64;
    proof {
        assert(fprod >> 26u64 == fprod / 0x400_0000) by (bit_vector);
        lemma_scale(mid as int, fw as int, 0x400_0000);
    }
    let w = w64 as usize;
    let b1 = h & 63u64;
    let b2 = (h >> 6u64) & 63u64;
    proof {
        assert(h & 63u64 < 64) by (bit_vector);
        assert((h >> 6u64) & 63u64 < 64) by (bit_vector);
    }
    let m = (1u64 << b1) | (1u64 << b2);
    (p, s, w, m)
}

/// A shape of `np = 2^pb` partitions for at most `most` keys per partition: `len = 3 most / 2 + 64` slots (load at
/// most 2/3) and about 16 filter bits per key (two bits per key in one word: about 1% false positives).
pub fn km_shape_np(pb: u64, np: usize, most: usize, seed: u64) -> (sh: KmShape)
    requires pb <= 6, np as u64 == 1u64 << pb, np >= 1, np <= 64,
    ensures shape_ok(sh), sh.np == np, sh.pb == pb, sh.seed == seed,
{
    let m: usize = if most > 0x8000_0000 { 0x8000_0000 } else { most };
    let len = m + m / 2 + 64;
    let fw = m / 4 + 1;
    KmShape { pb, np, len, fw, seed }
}

/// The keys per partition that size the partition count (a table of about 1 MB).
pub const KM_PART_KEYS: usize = 32768;
/// Partition tasks per worker.
pub const KM_TASKS_PER_WORKER: usize = 4;

/// The largest power of two `<= parts` (at most 64) as `(pb, np)`.
pub fn km_parts(parts: usize) -> (r: (u64, usize))
    requires parts >= 1,
    ensures r.0 <= 6, r.1 as u64 == 1u64 << r.0, r.1 >= 1, r.1 <= 64, r.1 <= parts,
{
    let mut pb: u64 = 0;
    let mut np: usize = 1;
    proof {
        assert((1u64 << 0u64) == 1) by (bit_vector);
    }
    while pb < 6 && np <= parts / 2
        invariant pb <= 6, np as u64 == 1u64 << pb, np >= 1, np <= parts, np <= 64, pb < 6 ==> np <= 32,
        decreases 6 - pb,
    {
        proof {
            assert((1u64 << (pb + 1) as u64) == 2 * (1u64 << pb)) by (bit_vector) requires pb < 6;
            assert(pb + 1 < 6 ==> (1u64 << (pb + 1) as u64) <= 32) by (bit_vector) requires pb < 6;
        }
        np = np * 2;
        pb = pb + 1;
    }
    (pb, np)
}

/// Filter `f` (`fw` words) has the bits of every key of table `t` set.
pub open spec fn filter_ok(f: Seq<u64>, t: Seq<(i64, usize)>, len: int, fw: int, sd: u64) -> bool {
    &&& f.len() == fw
    &&& forall|s: int| 0 <= s < len && #[trigger] used(t, s) ==> fhas(f, mix(t[s].0, sd), fw)
}

/// The whole map over key column `keys` with selection `sel`: one table and one filter per partition, each table
/// consistent and complete for every row.
pub open spec fn km_ok(tabs: Seq<Vec<(i64, usize)>>, filts: Seq<Vec<u64>>, sh: KmShape, keys: Seq<i64>, sel: spec_fn(int) -> bool) -> bool {
    &&& shape_ok(sh)
    &&& tabs.len() == sh.np && filts.len() == sh.np
    &&& forall|p: int| 0 <= p < sh.np ==> table_ok(#[trigger] tabs[p]@, p, sh.np as int, sh.len as int, keys, sel, sh.seed)
    &&& forall|p: int| 0 <= p < sh.np ==> table_complete(#[trigger] tabs[p]@, p, sh.np as int, keys, sel, keys.len() as int, sh.seed)
    &&& forall|p: int| 0 <= p < sh.np ==> filter_ok(#[trigger] filts[p]@, tabs[p]@, sh.len as int, sh.fw as int, sh.seed)
}

/// The result of a map lookup: the row of the key with its partition and slot, the key's absence among the
/// selected rows, or no answer.
pub enum Lookup {
    Found(usize, usize, usize),
    Absent,
    Unknown,
}

/// Look `k` up: `Found(row, p, s)` with `keys[row] == k` and `sel(row)`; `Absent` when no selected row has key `k`.
#[inline(always)]
pub fn km_find(tabs: &Vec<Vec<(i64, usize)>>, filts: &Vec<Vec<u64>>, sh: KmShape, k: i64, Ghost(keys): Ghost<Seq<i64>>,
    Ghost(sel): Ghost<spec_fn(int) -> bool>) -> (r: Lookup)
    requires km_ok(tabs@, filts@, sh, keys, sel),
    ensures
        r matches Lookup::Found(row, p, s) ==> row < keys.len() && keys[row as int] == k && sel(row as int)
            && p < sh.np && s < sh.len && used(tabs@[p as int]@, s as int) && row_of(tabs@[p as int]@, s as int) == row,
        r is Absent ==> forall|row: int| 0 <= row < keys.len() && keys[row] == k ==> !sel(row),
    no_unwind
{
    let (p, h, fwi, fm) = km_slot(sh, k);
    let t = &tabs[p];
    let f = &filts[p];
    assert(table_ok(tabs@[p as int]@, p as int, sh.np as int, sh.len as int, keys, sel, sh.seed));
    assert(table_complete(tabs@[p as int]@, p as int, sh.np as int, keys, sel, keys.len() as int, sh.seed));
    assert(filter_ok(filts@[p as int]@, tabs@[p as int]@, sh.len as int, sh.fw as int, sh.seed));
    let w = f[fwi];
    if w & fm != fm {
        proof {
            assert(!fhas(f@, mix(k, sh.seed), sh.fw as int));
            assert forall|row: int| 0 <= row < keys.len() && keys[row] == k implies !sel(row) by {
                if sel(row) {
                    assert(table_has(t@, keys[row]));
                    let s = choose|s: int| 0 <= s < t@.len() && #[trigger] used(t@, s) && t@[s].0 == keys[row];
                    assert(fhas(f@, mix(t@[s].0, sh.seed), sh.fw as int));
                }
            }
        }
        return Lookup::Absent;
    }
    match table_find(t, sh.len, h, k, Ghost(p as int), Ghost(sh.np as int), Ghost(keys), Ghost(sel), Ghost(sh.seed)) {
        Probe::Found(s) => {
            let row = t[s].1 - 1;
            proof {
                assert(used(t@, s as int));
            }
            Lookup::Found(row, p, s)
        },
        Probe::Absent => {
            proof {
                assert forall|row: int| 0 <= row < keys.len() && keys[row] == k implies !sel(row) by {
                    if sel(row) {
                        assert(table_has(t@, keys[row]));
                    }
                }
            }
            Lookup::Absent
        },
        Probe::Unknown => Lookup::Unknown,
    }
}

/// The filter test of key `k`: its partition, its home slot, and whether its filter bits are set (`false` proves
/// that no selected row has key `k`). With `km_find_at`, `km_find` in two steps that a caller can batch.
#[inline(always)]
pub fn km_test(tabs: &Vec<Vec<(i64, usize)>>, filts: &Vec<Vec<u64>>, sh: KmShape, k: i64, Ghost(keys): Ghost<Seq<i64>>,
    Ghost(sel): Ghost<spec_fn(int) -> bool>) -> (r: (usize, usize, bool))
    requires km_ok(tabs@, filts@, sh, keys, sel),
    ensures
        r.0 as int == part_of(mix(k, sh.seed), sh.np as int), r.0 < sh.np,
        r.1 as int == home_of(mix(k, sh.seed), sh.len as int), r.1 < sh.len,
        !r.2 ==> forall|row: int| 0 <= row < keys.len() && keys[row] == k ==> !sel(row),
    no_unwind
{
    let (p, h, fwi, fm) = km_slot(sh, k);
    let f = &filts[p];
    assert(table_ok(tabs@[p as int]@, p as int, sh.np as int, sh.len as int, keys, sel, sh.seed));
    assert(table_complete(tabs@[p as int]@, p as int, sh.np as int, keys, sel, keys.len() as int, sh.seed));
    assert(filter_ok(filts@[p as int]@, tabs@[p as int]@, sh.len as int, sh.fw as int, sh.seed));
    let w = f[fwi];
    let maybe = w & fm == fm;
    proof {
        if !maybe {
            let t = tabs@[p as int];
            assert(!fhas(f@, mix(k, sh.seed), sh.fw as int));
            assert forall|row: int| 0 <= row < keys.len() && keys[row] == k implies !sel(row) by {
                if sel(row) {
                    assert(table_has(t@, keys[row]));
                    let s = choose|s: int| 0 <= s < t@.len() && #[trigger] used(t@, s) && t@[s].0 == keys[row];
                    assert(fhas(f@, mix(t@[s].0, sh.seed), sh.fw as int));
                }
            }
        }
    }
    (p, h, maybe)
}

/// Look `k` up in its partition `p` from its home slot `h` (as `km_test` gave them): the results of `km_find`.
#[inline(always)]
pub fn km_find_at(tabs: &Vec<Vec<(i64, usize)>>, Ghost(filts): Ghost<Seq<Vec<u64>>>, sh: KmShape, p: usize, h: usize, k: i64,
    Ghost(keys): Ghost<Seq<i64>>, Ghost(sel): Ghost<spec_fn(int) -> bool>) -> (r: Lookup)
    requires
        km_ok(tabs@, filts, sh, keys, sel),
        p as int == part_of(mix(k, sh.seed), sh.np as int), p < sh.np,
        h as int == home_of(mix(k, sh.seed), sh.len as int), h < sh.len,
    ensures
        r matches Lookup::Found(row, p2, s) ==> row < keys.len() && keys[row as int] == k && sel(row as int)
            && p2 < sh.np && s < sh.len && used(tabs@[p2 as int]@, s as int) && row_of(tabs@[p2 as int]@, s as int) == row,
        r is Absent ==> forall|row: int| 0 <= row < keys.len() && keys[row] == k ==> !sel(row),
    no_unwind
{
    let t = &tabs[p];
    assert(table_ok(tabs@[p as int]@, p as int, sh.np as int, sh.len as int, keys, sel, sh.seed));
    assert(table_complete(tabs@[p as int]@, p as int, sh.np as int, keys, sel, keys.len() as int, sh.seed));
    match table_find(t, sh.len, h, k, Ghost(p as int), Ghost(sh.np as int), Ghost(keys), Ghost(sel), Ghost(sh.seed)) {
        Probe::Found(s) => {
            let row = t[s].1 - 1;
            proof {
                assert(used(t@, s as int));
            }
            Lookup::Found(row, p, s)
        },
        Probe::Absent => {
            proof {
                assert forall|row: int| 0 <= row < keys.len() && keys[row] == k implies !sel(row) by {
                    if sel(row) {
                        assert(table_has(t@, keys[row]));
                    }
                }
            }
            Lookup::Absent
        },
        Probe::Unknown => Lookup::Unknown,
    }
}

/// `km_find_at` with the entry `e` of the home slot `h` read before: a batch reads the home entries of many keys with
/// independent loads first, and the home slot answers most lookups (the key, or a free slot).
#[inline(always)]
pub fn km_find_peek(tabs: &Vec<Vec<(i64, usize)>>, Ghost(filts): Ghost<Seq<Vec<u64>>>, sh: KmShape, p: usize, h: usize, k: i64,
    e: (i64, usize), Ghost(keys): Ghost<Seq<i64>>, Ghost(sel): Ghost<spec_fn(int) -> bool>) -> (r: Lookup)
    requires
        km_ok(tabs@, filts, sh, keys, sel),
        p as int == part_of(mix(k, sh.seed), sh.np as int), p < sh.np,
        h as int == home_of(mix(k, sh.seed), sh.len as int), h < sh.len,
        e == tabs@[p as int]@[h as int],
    ensures
        r matches Lookup::Found(row, p2, s) ==> row < keys.len() && keys[row as int] == k && sel(row as int)
            && p2 < sh.np && s < sh.len && used(tabs@[p2 as int]@, s as int) && row_of(tabs@[p2 as int]@, s as int) == row,
        r is Absent ==> forall|row: int| 0 <= row < keys.len() && keys[row] == k ==> !sel(row),
    no_unwind
{
    let ghost t = tabs@[p as int];
    assert(table_ok(t@, p as int, sh.np as int, sh.len as int, keys, sel, sh.seed));
    assert(table_complete(t@, p as int, sh.np as int, keys, sel, keys.len() as int, sh.seed));
    if e.1 == 0 {
        proof {
            assert(slot_at(h as int, 0, sh.len as int) == h as int);
            lemma_absent(t@, p as int, sh.np as int, sh.len as int, keys, sel, h as int, k, 0, sh.seed);
            assert forall|row: int| 0 <= row < keys.len() && keys[row] == k implies !sel(row) by {
                if sel(row) {
                    assert(table_has(t@, keys[row]));
                }
            }
        }
        return Lookup::Absent;
    }
    if e.0 == k {
        proof {
            assert(used(t@, h as int));
        }
        return Lookup::Found(e.1 - 1, p, h);
    }
    km_find_at(tabs, Ghost(filts), sh, p, h, k, Ghost(keys), Ghost(sel))
}

/// Set the filter bits `m` of hash `h` in word `w` of `f`: every hash present before stays present.
fn filter_set(f: &mut Vec<u64>, w: usize, m: u64, Ghost(h): Ghost<u64>, fw: usize)
    requires old(f)@.len() == fw, w as int == fword(h, fw as int), w < fw, m == fmask(h),
    ensures final(f)@.len() == fw, fhas(final(f)@, h, fw as int),
        forall|h2: u64| #[trigger] fhas(old(f)@, h2, fw as int) ==> fhas(final(f)@, h2, fw as int),
    no_unwind
{
    let x = f[w];
    let ghost f0 = f@;
    crate::gendb_entry::work::put(f, w, x | m);
    proof {
        assert((x | m) & m == m) by (bit_vector);
        assert forall|h2: u64| #[trigger] fhas(f0, h2, fw as int) implies fhas(f@, h2, fw as int) by {
            let w2 = fword(h2, fw as int);
            let m2 = fmask(h2);
            if w2 == w as int {
                let a = f0[w2];
                assert(a & m2 == m2);
                assert((a & m2 == m2) ==> ((a | m) & m2 == m2)) by (bit_vector);
                assert(f@[w2] == a | m);
            } else {
                assert(f@[w2] == f0[w2]);
            }
        }
    }
}

/// The selection bits: bit `r` of the words is `sel(r)` for every row `r < n`.
pub open spec fn sel_bits_ok(bits: Seq<u64>, nw: int, n: int, sel: spec_fn(int) -> bool) -> bool {
    &&& bits.len() == nw && n <= 64 * nw && 64 * nw <= usize::MAX
    &&& forall|r: int| 0 <= r < n ==> #[trigger] word_bit(bits, r) == sel(r)
}

/// A table of `len` free slots.
pub open spec fn all_free(t: Seq<(i64, usize)>, len: int) -> bool {
    t.len() == len && forall|s: int| 0 <= s < len ==> !#[trigger] used(t, s)
}

proof fn lemma_free_ok(t: Seq<(i64, usize)>, p: int, np: int, len: int, keys: Seq<i64>, sel: spec_fn(int) -> bool, sd: u64)
    requires all_free(t, len), len > 0, np > 0,
    ensures table_ok(t, p, np, len, keys, sel, sd), table_complete(t, p, np, keys, sel, 0, sd),
{
}

/// The selected rows of `lo..hi` whose key falls in partition `p` of `np`, in row order.
pub open spec fn prows(keys: Seq<i64>, sel: spec_fn(int) -> bool, np: int, lo: int, hi: int, p: int, sd: u64) -> Seq<int>
    decreases hi - lo,
{
    if hi <= lo {
        Seq::empty()
    } else {
        let s = prows(keys, sel, np, lo, hi - 1, p, sd);
        if sel(hi - 1) && part_of(mix(keys[hi - 1], sd), np) == p { s.push(hi - 1) } else { s }
    }
}

/// `prows(lo, mid)` is a prefix of `prows(lo, hi)`.
pub proof fn lemma_prows_prefix(keys: Seq<i64>, sel: spec_fn(int) -> bool, np: int, lo: int, mid: int, hi: int, p: int, sd: u64)
    requires lo <= mid <= hi,
    ensures
        prows(keys, sel, np, lo, mid, p, sd).len() <= prows(keys, sel, np, lo, hi, p, sd).len(),
        prows(keys, sel, np, lo, hi, p, sd).subrange(0, prows(keys, sel, np, lo, mid, p, sd).len() as int) == prows(keys, sel, np, lo, mid, p, sd),
    decreases hi - lo,
{
    if hi > lo && mid < hi {
        lemma_prows_prefix(keys, sel, np, lo, mid, hi - 1, p, sd);
        let s = prows(keys, sel, np, lo, hi - 1, p, sd);
        let t = prows(keys, sel, np, lo, hi, p, sd);
        assert(t.subrange(0, prows(keys, sel, np, lo, mid, p, sd).len() as int)
            =~= s.subrange(0, prows(keys, sel, np, lo, mid, p, sd).len() as int));
    } else if hi > lo {
        let t = prows(keys, sel, np, lo, hi, p, sd);
        assert(t.subrange(0, t.len() as int) =~= t);
    }
}

/// The members of `prows(lo, hi)` are exactly the selected rows of `lo..hi` of the partition.
pub proof fn lemma_prows_members(keys: Seq<i64>, sel: spec_fn(int) -> bool, np: int, lo: int, hi: int, p: int, sd: u64)
    requires lo <= hi,
    ensures
        forall|k: int| 0 <= k < prows(keys, sel, np, lo, hi, p, sd).len() ==> {
            let r = #[trigger] prows(keys, sel, np, lo, hi, p, sd)[k];
            lo <= r < hi && sel(r) && part_of(mix(keys[r], sd), np) == p
        },
        forall|r: int| lo <= r < hi && sel(r) && part_of(mix(keys[r], sd), np) == p ==> prows(keys, sel, np, lo, hi, p, sd).contains(r),
    decreases hi - lo,
{
    if hi > lo {
        lemma_prows_members(keys, sel, np, lo, hi - 1, p, sd);
        let s = prows(keys, sel, np, lo, hi - 1, p, sd);
        let t = prows(keys, sel, np, lo, hi, p, sd);
        assert forall|r: int| lo <= r < hi && sel(r) && part_of(mix(keys[r], sd), np) == p implies t.contains(r) by {
            if r < hi - 1 {
                assert(s.contains(r));
                let k = choose|k: int| 0 <= k < s.len() && s[k] == r;
                assert(t[k] == r);
            } else {
                assert(t[t.len() - 1] == r);
            }
        }
        assert forall|k: int| 0 <= k < t.len() implies {
            let r = #[trigger] t[k];
            lo <= r < hi && sel(r) && part_of(mix(keys[r], sd), np) == p
        } by {
            if k < s.len() {
                assert(t[k] == s[k]);
            }
        }
    }
}

/// One task's partitioned rows: `buf[offs[p]..offs[p + 1]]` lists `prows(lo, hi, p)`, and `kbuf` their keys (so the
/// build reads the keys in list order instead of gathering them from the key column).
pub struct PartOut {
    pub buf: Vec<usize>,
    pub kbuf: Vec<i64>,
    pub offs: Vec<usize>,
    pub ok: bool,
}

pub open spec fn part_out_ok(o: PartOut, keys: Seq<i64>, sel: spec_fn(int) -> bool, np: int, lo: int, hi: int, sd: u64) -> bool {
    &&& o.offs@.len() == np + 1
    &&& o.offs@[np] <= o.buf@.len()
    &&& forall|p: int| 0 <= p < np ==> #[trigger] o.offs@[p] <= o.offs@[p + 1]
    &&& forall|p: int| 0 <= p < np ==> o.buf@.subrange(#[trigger] o.offs@[p] as int, o.offs@[p + 1] as int).map_values(|r: usize| r as int)
            == prows(keys, sel, np, lo, hi, p, sd)
    &&& o.kbuf@.len() == o.buf@.len()
    &&& kplaced(o.kbuf@, o.offs@, keys, sel, np, lo, hi, hi, sd)
}

/// The tasks' partitioned rows cover rows `0..n` in consecutive ranges `bounds`.
pub open spec fn parts_ok(outs: Seq<PartOut>, bounds: Seq<int>, keys: Seq<i64>, sel: spec_fn(int) -> bool, np: int, n: int, sd: u64) -> bool {
    &&& bounds.len() == outs.len() + 1
    &&& bounds[0] == 0 && bounds[outs.len() as int] == n
    &&& forall|t: int| 0 <= t < outs.len() ==> bounds[t] <= #[trigger] bounds[t + 1]
    &&& forall|t: int| 0 <= t < outs.len() ==> part_out_ok(#[trigger] outs[t], keys, sel, np, bounds[t], bounds[t + 1], sd)
}

/// The partition of key `k` among `np = 2^pb` partitions.
#[inline(always)]
pub fn km_part(pb: u64, np: usize, k: i64, sd: u64) -> (p: usize)
    requires pb <= 6, np as u64 == 1u64 << pb, np >= 1,
    ensures p as int == part_of(mix(k, sd), np as int), p < np,
    no_unwind
{
    let h = mix_exec(k, sd);
    proof {
        reveal(part_of);
        lemma_mask_mod(h >> 58u64, pb);
    }
    ((h >> 58u64) & (np as u64 - 1)) as usize
}

/// `prows(lo, hi)` has at most `hi - lo` rows.
pub proof fn lemma_prows_len(keys: Seq<i64>, sel: spec_fn(int) -> bool, np: int, lo: int, hi: int, p: int, sd: u64)
    requires lo <= hi,
    ensures prows(keys, sel, np, lo, hi, p, sd).len() <= hi - lo,
    decreases hi - lo,
{
    if hi > lo {
        lemma_prows_len(keys, sel, np, lo, hi - 1, p, sd);
    }
}

/// Offsets that never decrease step by step never decrease.
pub proof fn lemma_offs_mono(offs: Seq<usize>, np: int)
    requires offs.len() == np + 1, forall|q: int| 0 <= q < np ==> #[trigger] offs[q] <= offs[q + 1],
    ensures forall|a: int, b: int| 0 <= a <= b <= np ==> #[trigger] offs[a] <= #[trigger] offs[b],
{
    assert forall|a: int, b: int| 0 <= a <= b <= np implies #[trigger] offs[a] <= #[trigger] offs[b] by {
        lemma_offs_step(offs, np, a, b);
    }
}

proof fn lemma_offs_step(offs: Seq<usize>, np: int, a: int, b: int)
    requires offs.len() == np + 1, forall|q: int| 0 <= q < np ==> #[trigger] offs[q] <= offs[q + 1], 0 <= a <= b <= np,
    ensures offs[a] <= offs[b],
    decreases b - a,
{
    if b > a {
        lemma_offs_step(offs, np, a, b - 1);
        assert(offs[b - 1] <= offs[b]);
    }
}

/// The offsets of a partition output: partition `q`'s rows go to `offs[q]..offs[q + 1]`, within `cap`.
#[verifier::opaque]
pub open spec fn offs_ok(offs: Seq<usize>, keys: Seq<i64>, sel: spec_fn(int) -> bool, np: int, lo: int, hi: int, cap: int, sd: u64) -> bool {
    &&& offs.len() == np + 1 && offs[0] == 0 && offs[np] <= cap
    &&& forall|q: int| 0 <= q <= np ==> #[trigger] offs[q] <= cap
    &&& forall|a: int, b: int| 0 <= a <= b <= np ==> #[trigger] offs[a] <= #[trigger] offs[b]
    &&& forall|q: int| 0 <= q < np ==> #[trigger] offs[q + 1] == offs[q] + prows(keys, sel, np, lo, hi, q, sd).len()
}

/// The rows `lo..r` are placed: `buf[offs[q] + k]` is the `k`-th row of partition `q`.
#[verifier::opaque]
pub open spec fn placed(buf: Seq<usize>, offs: Seq<usize>, keys: Seq<i64>, sel: spec_fn(int) -> bool, np: int, lo: int, hi: int, r: int, sd: u64)
    -> bool
{
    forall|q: int, k: int| 0 <= q < np && 0 <= k < prows(keys, sel, np, lo, r, q, sd).len() ==>
        #[trigger] buf[offs[q] + k] as int == prows(keys, sel, np, lo, hi, q, sd)[k]
}

/// The keys of the rows `lo..r` are placed: `kbuf[offs[q] + k]` is the key of the `k`-th row of partition `q`.
#[verifier::opaque]
pub open spec fn kplaced(kbuf: Seq<i64>, offs: Seq<usize>, keys: Seq<i64>, sel: spec_fn(int) -> bool, np: int, lo: int, hi: int, r: int, sd: u64)
    -> bool
{
    forall|q: int, k: int| 0 <= q < np && 0 <= k < prows(keys, sel, np, lo, r, q, sd).len() ==>
        #[trigger] kbuf[offs[q] + k] == keys[prows(keys, sel, np, lo, hi, q, sd)[k]]
}

/// A placed row of another partition, or an earlier row of the same partition, is not at the cursor of `q`.
proof fn lemma_place_index(offs: Seq<usize>, keys: Seq<i64>, sel: spec_fn(int) -> bool, np: int, lo: int, hi: int, r: int, q: int,
    q2: int, k: int, cap: int, sd: u64)
    requires
        offs_ok(offs, keys, sel, np, lo, hi, cap, sd), lo <= r < hi, 0 <= q < np, 0 <= q2 < np,
        0 <= k < prows(keys, sel, np, lo, r, q2, sd).len(), sel(r), part_of(mix(keys[r], sd), np) == q,
    ensures offs[q2] + k != offs[q] + prows(keys, sel, np, lo, r, q, sd).len(),
        offs[q2] + k < offs[q2 + 1],
{
    reveal(offs_ok);
    lemma_prows_prefix(keys, sel, np, lo, r, hi, q2, sd);
    lemma_prows_prefix(keys, sel, np, lo, r + 1, hi, q, sd);
    assert(prows(keys, sel, np, lo, r + 1, q, sd).len() == prows(keys, sel, np, lo, r, q, sd).len() + 1);
    assert(offs[q2 + 1] == offs[q2] + prows(keys, sel, np, lo, hi, q2, sd).len());
    assert(offs[q + 1] == offs[q] + prows(keys, sel, np, lo, hi, q, sd).len());
    if q2 < q {
        assert(offs[q2 + 1] <= offs[q]);
    } else if q2 > q {
        assert(offs[q + 1] <= offs[q2]);
    }
}

/// One placed row after placing row `r` of partition `q`: unchanged unless it is the new one.
proof fn lemma_place_one(buf0: Seq<usize>, buf1: Seq<usize>, offs: Seq<usize>, keys: Seq<i64>, sel: spec_fn(int) -> bool, np: int,
    lo: int, hi: int, r: int, q: int, q2: int, k: int, sd: u64)
    requires
        offs_ok(offs, keys, sel, np, lo, hi, buf0.len() as int, sd), placed(buf0, offs, keys, sel, np, lo, hi, r, sd),
        lo <= r < hi, 0 <= q < np, sel(r), part_of(mix(keys[r], sd), np) == q,
        offs[q] + prows(keys, sel, np, lo, r, q, sd).len() < buf0.len(),
        buf1 == buf0.update(offs[q] + prows(keys, sel, np, lo, r, q, sd).len(), r as usize),
        0 <= q2 < np, 0 <= k < prows(keys, sel, np, lo, r + 1, q2, sd).len(), 0 <= lo, hi <= usize::MAX,
    ensures buf1[offs[q2] + k] as int == prows(keys, sel, np, lo, hi, q2, sd)[k],
{
    let len_q = prows(keys, sel, np, lo, r, q, sd).len() as int;
    let at = offs[q] + len_q;
    assert(prows(keys, sel, np, lo, r + 1, q, sd) == prows(keys, sel, np, lo, r, q, sd).push(r));
    if q2 == q && k == len_q {
        lemma_prows_prefix(keys, sel, np, lo, r + 1, hi, q, sd);
        let big = prows(keys, sel, np, lo, hi, q, sd);
        assert(big.subrange(0, len_q + 1) == prows(keys, sel, np, lo, r + 1, q, sd));
        assert(big.subrange(0, len_q + 1)[len_q] == big[len_q]);
        assert(big[len_q] == r);
        assert(offs[q2] + k == at);
        assert(buf1[at] == r as usize);
    } else {
        if q2 != q {
            assert(prows(keys, sel, np, lo, r + 1, q2, sd) == prows(keys, sel, np, lo, r, q2, sd));
        }
        assert(k < prows(keys, sel, np, lo, r, q2, sd).len());
        lemma_place_index(offs, keys, sel, np, lo, hi, r, q, q2, k, buf0.len() as int, sd);
        assert(buf1[offs[q2] + k] == buf0[offs[q2] + k]);
        reveal(placed);
        assert(buf0[offs[q2] + k] as int == prows(keys, sel, np, lo, hi, q2, sd)[k]);
    }
}

/// Placing selected row `r` of partition `q` at the cursor `offs[q] + |prows(lo, r, q)|` keeps every placed row and
/// places `r`.
proof fn lemma_place(buf0: Seq<usize>, buf1: Seq<usize>, offs: Seq<usize>, keys: Seq<i64>, sel: spec_fn(int) -> bool, np: int,
    lo: int, hi: int, r: int, q: int, sd: u64)
    requires
        offs_ok(offs, keys, sel, np, lo, hi, buf0.len() as int, sd), placed(buf0, offs, keys, sel, np, lo, hi, r, sd),
        lo <= r < hi, 0 <= q < np, sel(r), part_of(mix(keys[r], sd), np) == q,
        offs[q] + prows(keys, sel, np, lo, r, q, sd).len() < buf0.len(),
        buf1 == buf0.update(offs[q] + prows(keys, sel, np, lo, r, q, sd).len(), r as usize), 0 <= lo, hi <= usize::MAX,
    ensures placed(buf1, offs, keys, sel, np, lo, hi, r + 1, sd),
{
    assert forall|q2: int, k: int| 0 <= q2 < np && 0 <= k < prows(keys, sel, np, lo, r + 1, q2, sd).len() implies
        #[trigger] buf1[offs[q2] + k] as int == prows(keys, sel, np, lo, hi, q2, sd)[k] by {
        lemma_place_one(buf0, buf1, offs, keys, sel, np, lo, hi, r, q, q2, k, sd);
    }
    reveal(placed);
}

/// Placing the key of selected row `r` of partition `q` at its cursor keeps every placed key and places `r`'s.
proof fn lemma_kplace(kb0: Seq<i64>, kb1: Seq<i64>, offs: Seq<usize>, keys: Seq<i64>, sel: spec_fn(int) -> bool, np: int,
    lo: int, hi: int, r: int, q: int, sd: u64)
    requires
        offs_ok(offs, keys, sel, np, lo, hi, kb0.len() as int, sd), kplaced(kb0, offs, keys, sel, np, lo, hi, r, sd),
        lo <= r < hi, 0 <= q < np, sel(r), part_of(mix(keys[r], sd), np) == q,
        offs[q] + prows(keys, sel, np, lo, r, q, sd).len() < kb0.len(),
        kb1 == kb0.update(offs[q] + prows(keys, sel, np, lo, r, q, sd).len(), keys[r]), 0 <= lo, hi <= usize::MAX,
    ensures kplaced(kb1, offs, keys, sel, np, lo, hi, r + 1, sd),
{
    assert forall|q2: int, k: int| 0 <= q2 < np && 0 <= k < prows(keys, sel, np, lo, r + 1, q2, sd).len() implies
        #[trigger] kb1[offs[q2] + k] == keys[prows(keys, sel, np, lo, hi, q2, sd)[k]] by {
        let len_q = prows(keys, sel, np, lo, r, q, sd).len() as int;
        let at = offs[q] + len_q;
        assert(prows(keys, sel, np, lo, r + 1, q, sd) == prows(keys, sel, np, lo, r, q, sd).push(r));
        if q2 == q && k == len_q {
            lemma_prows_prefix(keys, sel, np, lo, r + 1, hi, q, sd);
            let big = prows(keys, sel, np, lo, hi, q, sd);
            assert(big.subrange(0, len_q + 1) == prows(keys, sel, np, lo, r + 1, q, sd));
            assert(big.subrange(0, len_q + 1)[len_q] == big[len_q]);
            assert(big[len_q] == r);
            assert(offs[q2] + k == at);
        } else {
            if q2 != q {
                assert(prows(keys, sel, np, lo, r + 1, q2, sd) == prows(keys, sel, np, lo, r, q2, sd));
            }
            assert(k < prows(keys, sel, np, lo, r, q2, sd).len());
            lemma_place_index(offs, keys, sel, np, lo, hi, r, q, q2, k, kb0.len() as int, sd);
            assert(kb1[offs[q2] + k] == kb0[offs[q2] + k]);
            reveal(kplaced);
            assert(kb0[offs[q2] + k] == keys[prows(keys, sel, np, lo, hi, q2, sd)[k]]);
        }
    }
    reveal(kplaced);
}

/// An unselected row changes no partition's rows.
proof fn lemma_place_skip(buf: Seq<usize>, offs: Seq<usize>, keys: Seq<i64>, sel: spec_fn(int) -> bool, np: int, lo: int, hi: int, r: int, sd: u64)
    requires placed(buf, offs, keys, sel, np, lo, hi, r, sd), lo <= r, !sel(r),
    ensures placed(buf, offs, keys, sel, np, lo, hi, r + 1, sd),
{
    reveal(placed);
    assert forall|q: int| 0 <= q < np implies #[trigger] prows(keys, sel, np, lo, r + 1, q, sd) == prows(keys, sel, np, lo, r, q, sd) by {}
}

/// An unselected row changes no partition's keys.
proof fn lemma_kplace_skip(kbuf: Seq<i64>, offs: Seq<usize>, keys: Seq<i64>, sel: spec_fn(int) -> bool, np: int, lo: int, hi: int, r: int, sd: u64)
    requires kplaced(kbuf, offs, keys, sel, np, lo, hi, r, sd), lo <= r, !sel(r),
    ensures kplaced(kbuf, offs, keys, sel, np, lo, hi, r + 1, sd),
{
    reveal(kplaced);
    assert forall|q: int| 0 <= q < np implies #[trigger] prows(keys, sel, np, lo, r + 1, q, sd) == prows(keys, sel, np, lo, r, q, sd) by {}
}

/// One partition task: the selected rows of `lo..hi` (bits `sel`) listed by partition (a counting sort).
pub struct BitsPartTask {
    pub keys: &'static [i64],
    pub n: usize,
    pub bits: Arc<Vec<u64>>,
    pub nw: usize,
    pub pb: u64,
    pub np: usize,
    pub lo: usize,
    pub hi: usize,
    pub sd: u64,
    pub sel: Ghost<spec_fn(int) -> bool>,
}

/// Row `r` is selected (its bit).
fn sel_bit(bits: &Vec<u64>, r: usize, Ghost(nw): Ghost<int>, Ghost(n): Ghost<int>, Ghost(sel): Ghost<spec_fn(int) -> bool>) -> (b: bool)
    requires sel_bits_ok(bits@, nw, n, sel), r < n,
    ensures b == sel(r as int),
    no_unwind
{
    assert(r / 64 < nw) by (nonlinear_arith) requires r < n, n <= 64 * nw;
    let b = (bits[r / 64] >> ((r % 64) as u64)) & 1 == 1;
    assert(word_bit(bits@, r as int) == b);
    b
}

impl WorkerTask for BitsPartTask {
    type Output = PartOut;

    open spec fn pre(&self) -> bool {
        &&& self.keys@.len() == self.n
        &&& sel_bits_ok(self.bits@, self.nw as int, self.n as int, self.sel@)
        &&& self.lo <= self.hi <= self.n
        &&& self.pb <= 6 && self.np as u64 == 1u64 << self.pb && self.np >= 1 && self.np <= 64
    }

    open spec fn post(&self, out: PartOut) -> bool {
        out.ok ==> part_out_ok(out, self.keys@, self.sel@, self.np as int, self.lo as int, self.hi as int, self.sd)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: PartOut) {
        let keys = self.keys;
        let bits: &Vec<u64> = &*self.bits;
        let (lo, hi, pb, np, sd) = (self.lo, self.hi, self.pb, self.np, self.sd);
        let ghost (sel, nw, n) = (self.sel@, self.nw as int, self.n as int);
        let ghost npi = np as int;
        let mut cnt: Vec<usize> = vec![0usize; np];
        let mut offs: Vec<usize> = vec![0usize; np + 1];
        part_count(keys, bits, &mut cnt, lo, hi, pb, np, Ghost(sel), Ghost(nw), Ghost(n), sd);
        if !part_offsets(&cnt, &mut offs, np, hi - lo, keys, Ghost(sel), Ghost(lo as int), Ghost(hi as int), Ghost(sd)) {
            return PartOut { buf: Vec::new(), kbuf: Vec::new(), offs, ok: false };
        }
        // the lists hold exactly the selected rows (a buffer per row of the range would be zeroed for nothing)
        let tot = offs[np];
        proof {
            lemma_offs_tight(offs@, keys@, sel, npi, lo as int, hi as int, (hi - lo) as int, sd);
        }
        let mut buf = fresh_usize(tot);
        let mut kbuf = fresh_i64(tot);
        // cursors
        let mut p: usize = 0;
        while p < np
            invariant cnt@.len() == np, offs@.len() == np + 1, p <= np, forall|q: int| 0 <= q < p ==> #[trigger] cnt@[q] == offs@[q],
            decreases np - p,
        {
            let a = offs[p];
            let ghost c1 = cnt@;
            crate::gendb_entry::work::put(&mut cnt, p, a);
            proof {
                assert forall|q: int| 0 <= q < p + 1 implies #[trigger] cnt@[q] == offs@[q] by {
                    if q < p { assert(cnt@[q] == c1[q]); }
                }
            }
            p = p + 1;
        }
        part_place(keys, bits, &mut buf, &mut kbuf, &mut cnt, &offs, lo, hi, tot, pb, np, Ghost(sel), Ghost(nw), Ghost(n), sd);
        proof {
            lemma_part_out(buf@, offs@, keys@, sel, npi, lo as int, hi as int, sd);
        }
        PartOut { buf, kbuf, offs, ok: true }
    }
}

/// Offsets within some capacity are within their own total.
proof fn lemma_offs_tight(offs: Seq<usize>, keys: Seq<i64>, sel: spec_fn(int) -> bool, np: int, lo: int, hi: int, cap: int, sd: u64)
    requires offs_ok(offs, keys, sel, np, lo, hi, cap, sd),
    ensures offs.len() == np + 1, offs_ok(offs, keys, sel, np, lo, hi, offs[np] as int, sd),
{
    reveal(offs_ok);
    assert forall|q: int| 0 <= q <= np implies #[trigger] offs[q] <= offs[np] as int by {
        assert(offs[q] <= offs[np]);
    }
}

/// The offsets of a partition output from its counts: `false` when they would pass `cap`.
fn part_offsets(cnt: &Vec<usize>, offs: &mut Vec<usize>, np: usize, cap: usize, keys: &'static [i64], Ghost(sel): Ghost<spec_fn(int) -> bool>,
    Ghost(lo): Ghost<int>, Ghost(hi): Ghost<int>, Ghost(sd): Ghost<u64>) -> (ok: bool)
    requires
        cnt@.len() == np, old(offs)@.len() == np + 1, lo <= hi,
        forall|q: int| 0 <= q < np ==> #[trigger] cnt@[q] as int == prows(keys@, sel, np as int, lo, hi, q, sd).len(),
    ensures
        final(offs)@.len() == np + 1,
        ok ==> offs_ok(final(offs)@, keys@, sel, np as int, lo, hi, cap as int, sd),
    no_unwind
{
    crate::gendb_entry::work::put(offs, 0, 0usize);
    let mut p: usize = 0;
    while p < np
        invariant
            cnt@.len() == np, offs@.len() == np + 1, p <= np, offs@[0] == 0usize,
            forall|q: int| 0 <= q <= p ==> #[trigger] offs@[q] <= cap,
            forall|q: int| 0 <= q < p ==> #[trigger] offs@[q + 1] == offs@[q] + cnt@[q],
        decreases np - p,
    {
        let a = offs[p];
        let x = cnt[p];
        if x > cap - a {
            return false;
        }
        let ghost offs0 = offs@;
        crate::gendb_entry::work::put(offs, p + 1, a + x);
        proof {
            assert forall|q: int| 0 <= q < p + 1 implies #[trigger] offs@[q + 1] == offs@[q] + cnt@[q] by {
                if q < p { assert(offs@[q + 1] == offs0[q + 1] && offs@[q] == offs0[q]); }
            }
            assert forall|q: int| 0 <= q <= p + 1 implies #[trigger] offs@[q] <= cap by {
                if q <= p { assert(offs@[q] == offs0[q]); }
            }
        }
        p = p + 1;
    }
    proof {
        assert forall|q: int| 0 <= q < np implies #[trigger] offs@[q] <= offs@[q + 1] by {
            assert(offs@[q + 1] == offs@[q] + cnt@[q]);
        }
        lemma_offs_mono(offs@, np as int);
        reveal(offs_ok);
        assert forall|q: int| 0 <= q < np implies #[trigger] offs@[q + 1] == offs@[q] + prows(keys@, sel, np as int, lo, hi, q, sd).len() by {
            assert(offs@[q + 1] == offs@[q] + cnt@[q]);
        }
    }
    true
}

/// Partition `q`'s rows of a buffer with every row placed lie between its offsets.
proof fn lemma_part_out_one(buf: Seq<usize>, offs: Seq<usize>, keys: Seq<i64>, sel: spec_fn(int) -> bool, np: int, lo: int, hi: int, sd: u64,
    q: int)
    requires offs_ok(offs, keys, sel, np, lo, hi, buf.len() as int, sd), placed(buf, offs, keys, sel, np, lo, hi, hi, sd), 0 <= q < np,
    ensures
        offs[q] <= offs[q + 1] <= buf.len(),
        buf.subrange(offs[q] as int, offs[q + 1] as int).map_values(|x: usize| x as int) == prows(keys, sel, np, lo, hi, q, sd),
{
    reveal(offs_ok);
    let pr = prows(keys, sel, np, lo, hi, q, sd);
    assert(offs[q + 1] == offs[q] + pr.len());
    assert(offs[q + 1] <= buf.len());
    let sub = buf.subrange(offs[q] as int, offs[q + 1] as int).map_values(|x: usize| x as int);
    assert(sub.len() == pr.len());
    assert forall|k: int| 0 <= k < pr.len() implies sub[k] == pr[k] by {
        reveal(placed);
        assert(buf[offs[q] + k] as int == pr[k]);
    }
    assert(sub =~= pr);
}

/// A buffer with every row placed lists each partition's rows between its offsets.
proof fn lemma_part_out(buf: Seq<usize>, offs: Seq<usize>, keys: Seq<i64>, sel: spec_fn(int) -> bool, np: int, lo: int, hi: int, sd: u64)
    requires offs_ok(offs, keys, sel, np, lo, hi, buf.len() as int, sd), placed(buf, offs, keys, sel, np, lo, hi, hi, sd),
    ensures
        offs.len() == np + 1, offs[np] <= buf.len(),
        forall|q: int| 0 <= q < np ==> #[trigger] offs[q] <= offs[q + 1],
        forall|q: int| 0 <= q < np ==> buf.subrange(#[trigger] offs[q] as int, offs[q + 1] as int).map_values(|x: usize| x as int)
            == prows(keys, sel, np, lo, hi, q, sd),
{
    assert(offs.len() == np + 1 && offs[np] <= buf.len()) by { reveal(offs_ok); }
    assert forall|q: int| 0 <= q < np implies #[trigger] offs[q] <= offs[q + 1]
        && buf.subrange(offs[q] as int, offs[q + 1] as int).map_values(|x: usize| x as int) == prows(keys, sel, np, lo, hi, q, sd) by {
        lemma_part_out_one(buf, offs, keys, sel, np, lo, hi, sd, q);
    }
}

/// The rows of a selection word: row `r + u` (`r` a multiple of 64) is selected exactly when bit `u` of `x` is set.
proof fn lemma_word_rows(bits: Seq<u64>, nw: int, n: int, sel: spec_fn(int) -> bool, r: int, x: u64)
    requires sel_bits_ok(bits, nw, n, sel), 0 <= r, r % 64 == 0, r + 64 <= n, x == bits[r / 64],
    ensures forall|u: u64| u < 64 ==> #[trigger] bit(x, u) == sel(r + u),
{
    assert forall|u: u64| u < 64 implies #[trigger] bit(x, u) == sel(r + u) by {
        assert((r + u) / 64 == r / 64);
        assert((r + u) % 64 == u as int);
        assert(word_bit(bits, r + u) == sel(r + u));
    }
}

/// Unselected rows `a..b` add no row to any partition.
proof fn lemma_prows_unsel(keys: Seq<i64>, sel: spec_fn(int) -> bool, np: int, lo: int, a: int, b: int, q: int, sd: u64)
    requires lo <= a <= b, forall|r: int| a <= r < b ==> !#[trigger] sel(r),
    ensures prows(keys, sel, np, lo, b, q, sd) == prows(keys, sel, np, lo, a, q, sd),
    decreases b - a,
{
    if b > a {
        lemma_prows_unsel(keys, sel, np, lo, a, b - 1, q, sd);
        assert(!sel(b - 1));
    }
}

/// Placed rows and keys stay placed over unselected rows `a..b`.
proof fn lemma_placed_unsel(buf: Seq<usize>, kbuf: Seq<i64>, offs: Seq<usize>, keys: Seq<i64>, sel: spec_fn(int) -> bool, np: int,
    lo: int, hi: int, a: int, b: int, sd: u64)
    requires
        lo <= a <= b, forall|r: int| a <= r < b ==> !#[trigger] sel(r),
        placed(buf, offs, keys, sel, np, lo, hi, a, sd), kplaced(kbuf, offs, keys, sel, np, lo, hi, a, sd),
    ensures placed(buf, offs, keys, sel, np, lo, hi, b, sd), kplaced(kbuf, offs, keys, sel, np, lo, hi, b, sd),
{
    assert forall|q: int| 0 <= q < np implies #[trigger] prows(keys, sel, np, lo, b, q, sd) == prows(keys, sel, np, lo, a, q, sd) by {
        lemma_prows_unsel(keys, sel, np, lo, a, b, q, sd);
    }
    reveal(placed);
    reveal(kplaced);
}

/// Pass 1 over one selection word `x` (rows `r..r + 64`): only its set bits are looked at.
fn part_count_word(keys: &'static [i64], cnt: &mut Vec<usize>, lo: usize, hi: usize, r: usize, x: u64, pb: u64, np: usize,
    table: &[u8; 64], Ghost(sel): Ghost<spec_fn(int) -> bool>, sd: u64)
    requires
        lo <= r, r + 64 <= hi, hi <= keys@.len(), table@.len() == 64,
        pb <= 6, np as u64 == 1u64 << pb, np >= 1, np <= 64, old(cnt)@.len() == np,
        forall|u: u64| u < 64 ==> #[trigger] bit(x, u) == sel(r + u),
        forall|q: int| 0 <= q < np ==> #[trigger] old(cnt)@[q] as int == prows(keys@, sel, np as int, lo as int, r as int, q, sd).len(),
    ensures
        final(cnt)@.len() == np,
        forall|q: int| 0 <= q < np ==> #[trigger] final(cnt)@[q] as int == prows(keys@, sel, np as int, lo as int, r + 64, q, sd).len(),
    no_unwind
{
    let ghost npi = np as int;
    let mut y = x;
    let ghost mut pos: int = 0;
    while y != 0
        invariant
            lo <= r, r + 64 <= hi, hi <= keys@.len(), table@.len() == 64, npi == np as int,
            pb <= 6, np as u64 == 1u64 << pb, np >= 1, np <= 64, cnt@.len() == np,
            forall|u: u64| u < 64 ==> #[trigger] bit(x, u) == sel(r + u),
            0 <= pos <= 64,
            forall|u: u64| u < 64 ==> #[trigger] bit(y, u) == (bit(x, u) && u >= pos),
            forall|q: int| 0 <= q < np ==> #[trigger] cnt@[q] as int == prows(keys@, sel, npi, lo as int, r + pos, q, sd).len(),
        decreases 64 - pos,
    {
        let t = tz64(y, table);
        proof {
            lemma_first_bit(y);
            assert(bit(y, t as u64));
            assert(t as int >= pos);
            // the rows from `pos` to the set bit are not selected
            assert forall|rr: int| r + pos <= rr < r + t implies !#[trigger] sel(rr) by {
                let u = (rr - r) as u64;
                assert(!bit(y, u));
                assert(bit(x, u) == sel(r + u));
            }
            assert forall|q: int| 0 <= q < np implies #[trigger] prows(keys@, sel, npi, lo as int, r + t, q, sd)
                == prows(keys@, sel, npi, lo as int, r + pos, q, sd) by {
                lemma_prows_unsel(keys@, sel, npi, lo as int, r + pos, r + t, q, sd);
            }
            assert(sel(r + t));
        }
        let rr = r + t as usize;
        let ghost c0 = cnt@;
        proof {
            assert(rr as int == r + t);
            assert forall|q2: int| 0 <= q2 < np implies #[trigger] c0[q2] as int == prows(keys@, sel, npi, lo as int, rr as int, q2, sd).len() by {
                assert(prows(keys@, sel, npi, lo as int, rr as int, q2, sd) == prows(keys@, sel, npi, lo as int, r + t, q2, sd));
            }
        }
        let q = km_part(pb, np, keys[rr], sd);
        let c = cnt[q];
        proof {
            lemma_prows_len(keys@, sel, npi, lo as int, rr as int, q as int, sd);
        }
        crate::gendb_entry::work::put(cnt, q, c + 1);
        proof {
            assert forall|q2: int| 0 <= q2 < np implies #[trigger] cnt@[q2] as int
                == prows(keys@, sel, npi, lo as int, rr + 1, q2, sd).len() by {
                if q2 != q as int { assert(cnt@[q2] == c0[q2]); }
            }
        }
        let ghost y0 = y;
        y = y & (y - 1);
        proof {
            assert(y0 - 1 == sub(y0, 1));
            assert forall|u: u64| u < 64 implies #[trigger] bit(y, u) == (bit(x, u) && u >= t + 1) by {
                lemma_clear_lowest(y0, t as u64, u);
                if pos <= u < t {
                    assert(!bit(y0, u));
                }
            }
            pos = t + 1;
        }
    }
    proof {
        assert forall|rr: int| r + pos <= rr < r + 64 implies !#[trigger] sel(rr) by {
            let u = (rr - r) as u64;
            lemma_bit_zero(u);
            assert(!bit(y, u));
            assert(bit(x, u) == sel(r + u));
        }
        assert forall|q: int| 0 <= q < np implies #[trigger] prows(keys@, sel, npi, lo as int, r + 64, q, sd)
            == prows(keys@, sel, npi, lo as int, r + pos, q, sd) by {
            lemma_prows_unsel(keys@, sel, npi, lo as int, r + pos, r + 64, q, sd);
        }
    }
}

/// Pass 2 over one selection word `x` (rows `r..r + 64`): every selected row at its partition's cursor.
fn part_place_word(keys: &'static [i64], buf: &mut Vec<usize>, kbuf: &mut Vec<i64>, cnt: &mut Vec<usize>, offs: &Vec<usize>,
    lo: usize, hi: usize, cap: usize, r: usize, x: u64, pb: u64, np: usize, table: &[u8; 64], Ghost(sel): Ghost<spec_fn(int) -> bool>, sd: u64)
    requires
        lo <= r, r + 64 <= hi, hi <= keys@.len(), table@.len() == 64,
        pb <= 6, np as u64 == 1u64 << pb, np >= 1, np <= 64,
        old(cnt)@.len() == np, old(buf)@.len() == cap, old(kbuf)@.len() == cap,
        offs_ok(offs@, keys@, sel, np as int, lo as int, hi as int, cap as int, sd),
        forall|u: u64| u < 64 ==> #[trigger] bit(x, u) == sel(r + u),
        forall|q: int| 0 <= q < np ==> #[trigger] old(cnt)@[q] == offs@[q] + prows(keys@, sel, np as int, lo as int, r as int, q, sd).len(),
        placed(old(buf)@, offs@, keys@, sel, np as int, lo as int, hi as int, r as int, sd),
        kplaced(old(kbuf)@, offs@, keys@, sel, np as int, lo as int, hi as int, r as int, sd),
    ensures
        final(cnt)@.len() == np, final(buf)@.len() == cap, final(kbuf)@.len() == cap,
        forall|q: int| 0 <= q < np ==> #[trigger] final(cnt)@[q] == offs@[q] + prows(keys@, sel, np as int, lo as int, r + 64, q, sd).len(),
        placed(final(buf)@, offs@, keys@, sel, np as int, lo as int, hi as int, r + 64, sd),
        kplaced(final(kbuf)@, offs@, keys@, sel, np as int, lo as int, hi as int, r + 64, sd),
    no_unwind
{
    let ghost npi = np as int;
    let mut y = x;
    let ghost mut pos: int = 0;
    while y != 0
        invariant
            lo <= r, r + 64 <= hi, hi <= keys@.len(), table@.len() == 64, npi == np as int,
            pb <= 6, np as u64 == 1u64 << pb, np >= 1, np <= 64,
            cnt@.len() == np, buf@.len() == cap, kbuf@.len() == cap,
            offs_ok(offs@, keys@, sel, npi, lo as int, hi as int, cap as int, sd),
            forall|u: u64| u < 64 ==> #[trigger] bit(x, u) == sel(r + u),
            0 <= pos <= 64,
            forall|u: u64| u < 64 ==> #[trigger] bit(y, u) == (bit(x, u) && u >= pos),
            forall|q: int| 0 <= q < np ==> #[trigger] cnt@[q] == offs@[q] + prows(keys@, sel, npi, lo as int, r + pos, q, sd).len(),
            placed(buf@, offs@, keys@, sel, npi, lo as int, hi as int, r + pos, sd),
            kplaced(kbuf@, offs@, keys@, sel, npi, lo as int, hi as int, r + pos, sd),
        decreases 64 - pos,
    {
        let t = tz64(y, table);
        proof {
            lemma_first_bit(y);
            assert(bit(y, t as u64));
            assert(t as int >= pos);
            assert forall|rr: int| r + pos <= rr < r + t implies !#[trigger] sel(rr) by {
                let u = (rr - r) as u64;
                assert(!bit(y, u));
                assert(bit(x, u) == sel(r + u));
            }
            assert forall|q: int| 0 <= q < np implies #[trigger] prows(keys@, sel, npi, lo as int, r + t, q, sd)
                == prows(keys@, sel, npi, lo as int, r + pos, q, sd) by {
                lemma_prows_unsel(keys@, sel, npi, lo as int, r + pos, r + t, q, sd);
            }
            lemma_placed_unsel(buf@, kbuf@, offs@, keys@, sel, npi, lo as int, hi as int, r + pos, r + t, sd);
            assert(sel(r + t));
        }
        let rr = r + t as usize;
        proof {
            assert(rr as int == r + t);
            assert forall|q2: int| 0 <= q2 < np implies #[trigger] cnt@[q2] == offs@[q2] + prows(keys@, sel, npi, lo as int, rr as int, q2, sd).len() by {
                assert(prows(keys@, sel, npi, lo as int, rr as int, q2, sd) == prows(keys@, sel, npi, lo as int, r + t, q2, sd));
            }
            assert(placed(buf@, offs@, keys@, sel, npi, lo as int, hi as int, rr as int, sd));
            assert(kplaced(kbuf@, offs@, keys@, sel, npi, lo as int, hi as int, rr as int, sd));
        }
        let key = keys[rr];
        let q = km_part(pb, np, key, sd);
        proof {
            lemma_cursor_in(offs@, keys@, sel, npi, lo as int, hi as int, rr as int, q as int, cap as int, sd);
        }
        let at = cnt[q];
        let ghost (buf0, kbuf0, cnt0) = (buf@, kbuf@, cnt@);
        crate::gendb_entry::work::put(buf, at, rr);
        crate::gendb_entry::work::put(kbuf, at, key);
        crate::gendb_entry::work::put(cnt, q, at + 1);
        proof {
            lemma_place(buf0, buf@, offs@, keys@, sel, npi, lo as int, hi as int, rr as int, q as int, sd);
            lemma_kplace(kbuf0, kbuf@, offs@, keys@, sel, npi, lo as int, hi as int, rr as int, q as int, sd);
            assert(prows(keys@, sel, npi, lo as int, rr + 1, q as int, sd) == prows(keys@, sel, npi, lo as int, rr as int, q as int, sd).push(rr as int));
            assert forall|q2: int| 0 <= q2 < np implies #[trigger] cnt@[q2]
                == offs@[q2] + prows(keys@, sel, npi, lo as int, rr + 1, q2, sd).len() by {
                if q2 != q as int { assert(cnt@[q2] == cnt0[q2]); }
            }
        }
        let ghost y0 = y;
        y = y & (y - 1);
        proof {
            assert(y0 - 1 == sub(y0, 1));
            assert forall|u: u64| u < 64 implies #[trigger] bit(y, u) == (bit(x, u) && u >= t + 1) by {
                lemma_clear_lowest(y0, t as u64, u);
                if pos <= u < t {
                    assert(!bit(y0, u));
                }
            }
            pos = t + 1;
        }
    }
    proof {
        assert forall|rr: int| r + pos <= rr < r + 64 implies !#[trigger] sel(rr) by {
            let u = (rr - r) as u64;
            lemma_bit_zero(u);
            assert(!bit(y, u));
            assert(bit(x, u) == sel(r + u));
        }
        assert forall|q: int| 0 <= q < np implies #[trigger] prows(keys@, sel, npi, lo as int, r + 64, q, sd)
            == prows(keys@, sel, npi, lo as int, r + pos, q, sd) by {
            lemma_prows_unsel(keys@, sel, npi, lo as int, r + pos, r + 64, q, sd);
        }
        lemma_placed_unsel(buf@, kbuf@, offs@, keys@, sel, npi, lo as int, hi as int, r + pos, r + 64, sd);
    }
}

/// Pass 1 of a partition task: `cnt[q]` = the selected rows of `lo..hi` in partition `q`.
fn part_count(keys: &'static [i64], bits: &Vec<u64>, cnt: &mut Vec<usize>, lo: usize, hi: usize, pb: u64, np: usize,
    Ghost(sel): Ghost<spec_fn(int) -> bool>, Ghost(nw): Ghost<int>, Ghost(n): Ghost<int>, sd: u64)
    requires
        keys@.len() == n, sel_bits_ok(bits@, nw, n, sel), lo <= hi <= n,
        pb <= 6, np as u64 == 1u64 << pb, np >= 1, np <= 64, old(cnt)@.len() == np,
    ensures
        final(cnt)@.len() == np,
        forall|q: int| 0 <= q < np ==> #[trigger] final(cnt)@[q] as int == prows(keys@, sel, np as int, lo as int, hi as int, q, sd).len(),
    no_unwind
{
    let ghost npi = np as int;
    let mut p: usize = 0;
    while p < np
        invariant cnt@.len() == np, p <= np, forall|q: int| 0 <= q < p ==> #[trigger] cnt@[q] == 0usize,
        decreases np - p,
    {
        let ghost c0 = cnt@;
        crate::gendb_entry::work::put(cnt, p, 0usize);
        proof {
            assert forall|q: int| 0 <= q < p + 1 implies #[trigger] cnt@[q] == 0usize by {
                if q < p { assert(cnt@[q] == c0[q]); }
            }
        }
        p = p + 1;
    }
    let table = tz_table_array();
    let mut r = lo;
    while r < hi
        invariant
            keys@.len() == n, sel_bits_ok(bits@, nw, n, sel), lo <= r <= hi, hi <= n, npi == np as int, table@.len() == 64,
            pb <= 6, np as u64 == 1u64 << pb, np >= 1, np <= 64, cnt@.len() == np,
            forall|q: int| 0 <= q < np ==> #[trigger] cnt@[q] as int == prows(keys@, sel, npi, lo as int, r as int, q, sd).len(),
        decreases hi - r,
    {
        if r % 64 == 0 && hi - r >= 64 {
            // a whole word: only its set bits
            let x = bits[r / 64];
            proof {
                lemma_word_rows(bits@, nw, n, sel, r as int, x);
            }
            part_count_word(keys, cnt, lo, hi, r, x, pb, np, &table, Ghost(sel), sd);
            r = r + 64;
            continue;
        }
        let ghost c0 = cnt@;
        if sel_bit(bits, r, Ghost(nw), Ghost(n), Ghost(sel)) {
            let q = km_part(pb, np, keys[r], sd);
            let x = cnt[q];
            proof {
                lemma_prows_len(keys@, sel, npi, lo as int, r as int, q as int, sd);
            }
            crate::gendb_entry::work::put(cnt, q, x + 1);
            proof {
                assert forall|q2: int| 0 <= q2 < np implies #[trigger] cnt@[q2] as int
                    == prows(keys@, sel, npi, lo as int, r + 1, q2, sd).len() by {
                    if q2 != q as int { assert(cnt@[q2] == c0[q2]); }
                }
            }
        } else {
            proof {
                assert forall|q2: int| 0 <= q2 < np implies #[trigger] cnt@[q2] as int
                    == prows(keys@, sel, npi, lo as int, r + 1, q2, sd).len() by {}
            }
        }
        r = r + 1;
    }
}

/// Pass 2 of a partition task: every selected row of `lo..hi` at its partition's cursor.
fn part_place(keys: &'static [i64], bits: &Vec<u64>, buf: &mut Vec<usize>, kbuf: &mut Vec<i64>, cnt: &mut Vec<usize>, offs: &Vec<usize>,
    lo: usize, hi: usize, cap: usize, pb: u64, np: usize, Ghost(sel): Ghost<spec_fn(int) -> bool>, Ghost(nw): Ghost<int>, Ghost(n): Ghost<int>, sd: u64)
    requires
        keys@.len() == n, sel_bits_ok(bits@, nw, n, sel), lo <= hi <= n,
        pb <= 6, np as u64 == 1u64 << pb, np >= 1, np <= 64,
        old(cnt)@.len() == np, old(buf)@.len() == cap, old(kbuf)@.len() == cap,
        offs_ok(offs@, keys@, sel, np as int, lo as int, hi as int, cap as int, sd),
        forall|q: int| 0 <= q < np ==> #[trigger] old(cnt)@[q] == offs@[q],
    ensures
        final(buf)@.len() == cap, final(kbuf)@.len() == cap,
        placed(final(buf)@, offs@, keys@, sel, np as int, lo as int, hi as int, hi as int, sd),
        kplaced(final(kbuf)@, offs@, keys@, sel, np as int, lo as int, hi as int, hi as int, sd),
    no_unwind
{
    let ghost npi = np as int;
    proof {
        reveal(placed);
        reveal(kplaced);
        assert(placed(buf@, offs@, keys@, sel, npi, lo as int, hi as int, lo as int, sd));
        assert(kplaced(kbuf@, offs@, keys@, sel, npi, lo as int, hi as int, lo as int, sd));
    }
    let table = tz_table_array();
    let mut r = lo;
    while r < hi
        invariant
            keys@.len() == n, sel_bits_ok(bits@, nw, n, sel), lo <= r <= hi, hi <= n, npi == np as int, table@.len() == 64,
            pb <= 6, np as u64 == 1u64 << pb, np >= 1, np <= 64,
            cnt@.len() == np, buf@.len() == cap, kbuf@.len() == cap,
            offs_ok(offs@, keys@, sel, npi, lo as int, hi as int, cap as int, sd),
            forall|q: int| 0 <= q < np ==> #[trigger] cnt@[q] == offs@[q] + prows(keys@, sel, npi, lo as int, r as int, q, sd).len(),
            placed(buf@, offs@, keys@, sel, npi, lo as int, hi as int, r as int, sd),
            kplaced(kbuf@, offs@, keys@, sel, npi, lo as int, hi as int, r as int, sd),
        decreases hi - r,
    {
        if r % 64 == 0 && hi - r >= 64 {
            // a whole word: only its set bits
            let x = bits[r / 64];
            proof {
                lemma_word_rows(bits@, nw, n, sel, r as int, x);
            }
            part_place_word(keys, buf, kbuf, cnt, offs, lo, hi, cap, r, x, pb, np, &table, Ghost(sel), sd);
            r = r + 64;
            continue;
        }
        if sel_bit(bits, r, Ghost(nw), Ghost(n), Ghost(sel)) {
            let key = keys[r];
            let q = km_part(pb, np, key, sd);
            proof {
                lemma_cursor_in(offs@, keys@, sel, npi, lo as int, hi as int, r as int, q as int, cap as int, sd);
            }
            let at = cnt[q];
            let ghost (buf0, kbuf0, cnt0) = (buf@, kbuf@, cnt@);
            crate::gendb_entry::work::put(buf, at, r);
            crate::gendb_entry::work::put(kbuf, at, key);
            crate::gendb_entry::work::put(cnt, q, at + 1);
            proof {
                lemma_place(buf0, buf@, offs@, keys@, sel, npi, lo as int, hi as int, r as int, q as int, sd);
                lemma_kplace(kbuf0, kbuf@, offs@, keys@, sel, npi, lo as int, hi as int, r as int, q as int, sd);
                assert(prows(keys@, sel, npi, lo as int, r + 1, q as int, sd) == prows(keys@, sel, npi, lo as int, r as int, q as int, sd).push(r as int));
                assert forall|q2: int| 0 <= q2 < np implies #[trigger] cnt@[q2]
                    == offs@[q2] + prows(keys@, sel, npi, lo as int, r + 1, q2, sd).len() by {
                    if q2 != q as int { assert(cnt@[q2] == cnt0[q2]); }
                }
            }
        } else {
            proof {
                lemma_place_skip(buf@, offs@, keys@, sel, npi, lo as int, hi as int, r as int, sd);
                lemma_kplace_skip(kbuf@, offs@, keys@, sel, npi, lo as int, hi as int, r as int, sd);
                assert forall|q2: int| 0 <= q2 < np implies #[trigger] prows(keys@, sel, npi, lo as int, r + 1, q2, sd)
                    == prows(keys@, sel, npi, lo as int, r as int, q2, sd) by {}
            }
        }
        r = r + 1;
    }
}

/// The cursor of partition `q` before selected row `r` of `q` is inside the buffer.
proof fn lemma_cursor_in(offs: Seq<usize>, keys: Seq<i64>, sel: spec_fn(int) -> bool, np: int, lo: int, hi: int, r: int, q: int, cap: int, sd: u64)
    requires offs_ok(offs, keys, sel, np, lo, hi, cap, sd), lo <= r < hi, 0 <= q < np, sel(r), part_of(mix(keys[r], sd), np) == q,
    ensures offs[q] + prows(keys, sel, np, lo, r, q, sd).len() < cap,
{
    reveal(offs_ok);
    lemma_prows_prefix(keys, sel, np, lo, r + 1, hi, q, sd);
    assert(prows(keys, sel, np, lo, r + 1, q, sd) == prows(keys, sel, np, lo, r, q, sd).push(r));
    assert(offs[q + 1] == offs[q] + prows(keys, sel, np, lo, hi, q, sd).len());
    assert(offs[q + 1] <= offs[np]);
}

/// The bounds of partitioned rows lie in `0..n`.
pub proof fn lemma_parts_bounds(outs: Seq<PartOut>, bounds: Seq<int>, keys: Seq<i64>, sel: spec_fn(int) -> bool, np: int, n: int, u: int, sd: u64)
    requires parts_ok(outs, bounds, keys, sel, np, n, sd), 0 <= u < outs.len(),
    ensures 0 <= bounds[u] <= bounds[u + 1] <= n,
{
    lemma_parts_lower(outs, bounds, keys, sel, np, n, u, sd);
    lemma_parts_upper(outs, bounds, keys, sel, np, n, u + 1, sd);
}

proof fn lemma_parts_lower(outs: Seq<PartOut>, bounds: Seq<int>, keys: Seq<i64>, sel: spec_fn(int) -> bool, np: int, n: int, u: int, sd: u64)
    requires parts_ok(outs, bounds, keys, sel, np, n, sd), 0 <= u <= outs.len(),
    ensures 0 <= bounds[u],
    decreases u,
{
    if u > 0 {
        lemma_parts_lower(outs, bounds, keys, sel, np, n, u - 1, sd);
        let t = u - 1;
        assert(bounds[t] <= bounds[t + 1]);
    }
}

proof fn lemma_parts_upper(outs: Seq<PartOut>, bounds: Seq<int>, keys: Seq<i64>, sel: spec_fn(int) -> bool, np: int, n: int, u: int, sd: u64)
    requires parts_ok(outs, bounds, keys, sel, np, n, sd), 0 <= u <= outs.len(),
    ensures bounds[u] <= n,
    decreases outs.len() - u,
{
    if u < outs.len() {
        lemma_parts_upper(outs, bounds, keys, sel, np, n, u + 1, sd);
        assert(bounds[u] <= bounds[u + 1]);
    }
}

/// Insert the listed rows `buf[a..b]` (`rows`, selected rows of partition `p`) into table `t` and filter `f`.
fn insert_rows(t: &mut Vec<(i64, usize)>, f: &mut Vec<u64>, keys: &'static [i64], n: usize, buf: &Vec<usize>, kbuf: &Vec<i64>,
    a: usize, b: usize, sh: KmShape, p: usize, left: &mut usize, Ghost(rows): Ghost<Seq<int>>, Ghost(lo): Ghost<int>, Ghost(hi): Ghost<int>,
    Ghost(sel): Ghost<spec_fn(int) -> bool>)
    -> (ok: bool)
    requires
        shape_ok(sh), p < sh.np, keys@.len() == n, a <= b <= buf@.len(), 0 <= lo <= hi <= n, kbuf@.len() == buf@.len(),
        buf@.subrange(a as int, b as int).map_values(|r: usize| r as int) == rows,
        forall|q: int| 0 <= q < rows.len() ==> #[trigger] kbuf@[a + q] == keys@[rows[q]],
        forall|q: int| 0 <= q < rows.len() ==> {
            let r = #[trigger] rows[q];
            lo <= r < hi && sel(r) && part_of(mix(keys@[r], sh.seed), sh.np as int) == p
        },
        table_ok(old(t)@, p as int, sh.np as int, sh.len as int, keys@, sel, sh.seed),
        filter_ok(old(f)@, old(t)@, sh.len as int, sh.fw as int, sh.seed),
    ensures
        final(t)@.len() == old(t)@.len(), final(f)@.len() == old(f)@.len(),
        table_ok(final(t)@, p as int, sh.np as int, sh.len as int, keys@, sel, sh.seed),
        forall|k2: i64| table_has(old(t)@, k2) ==> table_has(final(t)@, k2),
        ok ==> filter_ok(final(f)@, final(t)@, sh.len as int, sh.fw as int, sh.seed),
        ok ==> forall|q: int| 0 <= q < rows.len() ==> #[trigger] table_has(final(t)@, keys@[rows[q]]),
    no_unwind
{
    let ghost (np, len, fw) = (sh.np as int, sh.len as int, sh.fw as int);
    let ghost (t_in, f_in) = (t@, f@);
    let mut k = a;
    while k < b
        invariant
            shape_ok(sh), p < sh.np, keys@.len() == n, np == sh.np as int, len == sh.len as int, fw == sh.fw as int,
            a <= k <= b, b <= buf@.len(), 0 <= lo <= hi <= n, kbuf@.len() == buf@.len(),
            buf@.subrange(a as int, b as int).map_values(|r: usize| r as int) == rows,
            forall|q: int| 0 <= q < rows.len() ==> #[trigger] kbuf@[a + q] == keys@[rows[q]],
            forall|q: int| 0 <= q < rows.len() ==> {
                let r = #[trigger] rows[q];
                lo <= r < hi && sel(r) && part_of(mix(keys@[r], sh.seed), np) == p
            },
            t_in == old(t)@, f_in == old(f)@,
            t@.len() == t_in.len(), f@.len() == f_in.len(),
            table_ok(t@, p as int, np, len, keys@, sel, sh.seed),
            filter_ok(f@, t@, len, fw, sh.seed),
            forall|k2: i64| table_has(t_in, k2) ==> table_has(t@, k2),
            forall|q: int| 0 <= q < k - a ==> #[trigger] table_has(t@, keys@[rows[q]]),
        decreases b - k,
    {
        let r = buf[k];
        let key = kbuf[k];
        proof {
            assert(rows[k - a] == r as int);
            assert(kbuf@[a + (k - a)] == keys@[rows[k - a]]);
            assert(key == keys@[r as int]);
        }
        let (q, h, fwi, fm) = km_slot(sh, key);
        let ghost (t0, f0) = (t@, f@);
        let (ins, steps) = table_insert(t, sh.len, h, key, r, *left, Ghost(p as int), Ghost(np), Ghost(keys@), Ghost(sel), Ghost(sh.seed));
        if !ins {
            return false;
        }
        *left = *left - steps;
        filter_set(f, fwi, fm, Ghost(mix(key, sh.seed)), sh.fw);
        proof {
            assert forall|s2: int| 0 <= s2 < len && #[trigger] used(t@, s2) implies fhas(f@, mix(t@[s2].0, sh.seed), fw) by {
                if used(t0, s2) && t@[s2] == t0[s2] {
                    assert(fhas(f0, mix(t0[s2].0, sh.seed), fw));
                }
            }
            assert forall|q2: int| 0 <= q2 < k + 1 - a implies #[trigger] table_has(t@, keys@[rows[q2]]) by {
                if q2 < k - a {
                    assert(table_has(t0, keys@[rows[q2]]));
                }
            }
        }
        k = k + 1;
    }
    true
}

/// The keys listed for partition `p`, from `kplaced`.
proof fn lemma_kbuf_rows(kbuf: Seq<i64>, offs: Seq<usize>, keys: Seq<i64>, sel: spec_fn(int) -> bool, np: int, lo: int, hi: int, p: int, sd: u64)
    requires kplaced(kbuf, offs, keys, sel, np, lo, hi, hi, sd), 0 <= p < np,
    ensures forall|q: int| 0 <= q < prows(keys, sel, np, lo, hi, p, sd).len() ==>
        #[trigger] kbuf[offs[p] + q] == keys[prows(keys, sel, np, lo, hi, p, sd)[q]],
{
    reveal(kplaced);
}

/// Insert the rows that one partition task listed for partition `p` (rows `lo..hi`).
fn insert_part(t: &mut Vec<(i64, usize)>, f: &mut Vec<u64>, keys: &'static [i64], n: usize, o: &PartOut, sh: KmShape, p: usize, left: &mut usize,
    Ghost(lo): Ghost<int>, Ghost(hi): Ghost<int>, Ghost(sel): Ghost<spec_fn(int) -> bool>) -> (ok: bool)
    requires
        shape_ok(sh), p < sh.np, keys@.len() == n, 0 <= lo <= hi <= n,
        part_out_ok(*o, keys@, sel, sh.np as int, lo, hi, sh.seed),
        table_ok(old(t)@, p as int, sh.np as int, sh.len as int, keys@, sel, sh.seed),
        table_complete(old(t)@, p as int, sh.np as int, keys@, sel, lo, sh.seed),
        filter_ok(old(f)@, old(t)@, sh.len as int, sh.fw as int, sh.seed),
    ensures
        final(t)@.len() == old(t)@.len(), final(f)@.len() == old(f)@.len(),
        table_ok(final(t)@, p as int, sh.np as int, sh.len as int, keys@, sel, sh.seed),
        ok ==> table_complete(final(t)@, p as int, sh.np as int, keys@, sel, hi, sh.seed),
        ok ==> filter_ok(final(f)@, final(t)@, sh.len as int, sh.fw as int, sh.seed),
    no_unwind
{
    let ghost np = sh.np as int;
    let a = o.offs[p];
    let b = o.offs[p + 1];
    let ghost rows = prows(keys@, sel, np, lo, hi, p as int, sh.seed);
    proof {
        assert(o.buf@.subrange(a as int, b as int).map_values(|r: usize| r as int) == rows);
        lemma_prows_members(keys@, sel, np, lo, hi, p as int, sh.seed);
        lemma_kbuf_rows(o.kbuf@, o.offs@, keys@, sel, np, lo, hi, p as int, sh.seed);
    }
    let ghost (t0, f0) = (t@, f@);
    if !insert_rows(t, f, keys, n, &o.buf, &o.kbuf, a, b, sh, p, left, Ghost(rows), Ghost(lo), Ghost(hi), Ghost(sel)) {
        return false;
    }
    proof {
        assert forall|r2: int| 0 <= r2 < hi && r2 < keys@.len() && sel(r2) && part_of(mix(keys@[r2], sh.seed), np) == p implies
            #[trigger] table_has(t@, keys@[r2]) by {
            if r2 < lo {
                assert(table_has(t0, keys@[r2]));
            } else {
                assert(rows.contains(r2));
                let q2 = choose|q2: int| 0 <= q2 < rows.len() && rows[q2] == r2;
                assert(table_has(t@, keys@[rows[q2]]));
            }
        }
    }
    true
}

/// One build task over partitioned rows: partition `p`'s table and filter (allocated by the task) from the rows the
/// tasks listed for it.
pub struct KeyMapListTask {
    pub keys: &'static [i64],
    pub n: usize,
    pub outs: Arc<Vec<PartOut>>,
    pub nt: usize,
    pub bounds: Ghost<Seq<int>>,
    pub sh: KmShape,
    pub p: usize,
    /// The most probe steps that the partition's insertions may take (a bound on hash collisions).
    pub budget: usize,
    pub sel: Ghost<spec_fn(int) -> bool>,
}

pub struct BuildOut {
    pub table: Vec<(i64, usize)>,
    pub filt: Vec<u64>,
    pub ok: bool,
}

impl WorkerTask for KeyMapListTask {
    type Output = BuildOut;

    open spec fn pre(&self) -> bool {
        &&& shape_ok(self.sh)
        &&& self.p < self.sh.np
        &&& self.keys@.len() == self.n
        &&& self.outs@.len() == self.nt
        &&& parts_ok(self.outs@, self.bounds@, self.keys@, self.sel@, self.sh.np as int, self.n as int, self.sh.seed)
    }

    open spec fn post(&self, out: BuildOut) -> bool {
        out.ok ==> {
            &&& table_ok(out.table@, self.p as int, self.sh.np as int, self.sh.len as int, self.keys@, self.sel@, self.sh.seed)
            &&& table_complete(out.table@, self.p as int, self.sh.np as int, self.keys@, self.sel@, self.n as int, self.sh.seed)
            &&& filter_ok(out.filt@, out.table@, self.sh.len as int, self.sh.fw as int, self.sh.seed)
        }
    }

    fn declared_rows(&self) -> (u64, u64) {
        (0, self.n as u64)
    }

    fn run(self) -> (out: BuildOut) {
        let keys = self.keys;
        let n = self.n;
        let sh = self.sh;
        let p = self.p;
        let nt = self.nt;
        let ghost sel = self.sel@;
        let ghost bounds = self.bounds@;
        let ghost (np, len, fw) = (sh.np as int, sh.len as int, sh.fw as int);
        let outs: &Vec<PartOut> = &*self.outs;
        let mut t: Vec<(i64, usize)> = Vec::with_capacity(sh.len);
        let mut f = fresh_u64(sh.fw);
        let mut s: usize = 0;
        while s < sh.len
            invariant t@.len() == s, s <= sh.len, forall|s2: int| 0 <= s2 < s ==> (#[trigger] t@[s2]).1 == 0usize,
            decreases sh.len - s,
        {
            t.push((0i64, 0usize));
            s = s + 1;
        }
        proof {
            assert forall|s2: int| 0 <= s2 < sh.len implies !#[trigger] used(t@, s2) by {
                assert(t@[s2].1 == 0usize);
            }
            lemma_free_ok(t@, p as int, np, len, keys@, sel, sh.seed);
        }
        let mut left = self.budget;
        let mut u: usize = 0;
        while u < nt
            invariant
                shape_ok(sh), p < sh.np, keys@.len() == n, outs@.len() == nt, np == sh.np as int, len == sh.len as int, fw == sh.fw as int,
                parts_ok(outs@, bounds, keys@, sel, np, n as int, sh.seed),
                u <= nt,
                table_ok(t@, p as int, np, len, keys@, sel, sh.seed),
                table_complete(t@, p as int, np, keys@, sel, bounds[u as int], sh.seed),
                filter_ok(f@, t@, len, fw, sh.seed),
            decreases nt - u,
        {
            let o = &outs[u];
            let ghost (lo, hi) = (bounds[u as int], bounds[u + 1]);
            assert(part_out_ok(*o, keys@, sel, np, lo, hi, sh.seed));
            proof {
                lemma_parts_bounds(outs@, bounds, keys@, sel, np, n as int, u as int, sh.seed);
            }
            if !insert_part(&mut t, &mut f, keys, n, o, sh, p, &mut left, Ghost(lo), Ghost(hi), Ghost(sel)) {
                return BuildOut { table: t, filt: f, ok: false };
            }
            u = u + 1;
        }
        BuildOut { table: t, filt: f, ok: true }
    }
}

/// The selected rows (bits) partitioned by tasks over consecutive row ranges, then one build task per partition:
/// `None` when a check failed. The tables are sized from the actual partition counts, so a build cannot run out of
/// free slots.
fn km_attempt(keys: &'static [i64], n: usize, bits: Arc<Vec<u64>>, nw: usize, workers: usize, hint: usize, dispatch: &mut Dispatch, sd: u64,
    strict: bool, Ghost(sel): Ghost<spec_fn(int) -> bool>)
    -> (r: Result<Option<(Vec<Vec<(i64, usize)>>, Vec<Vec<u64>>, KmShape)>, WorkerFailure>)
    requires keys@.len() == n, sel_bits_ok(bits@, nw as int, n as int, sel), 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(Some((tabs, filts, sh))) ==> km_ok(tabs@, filts@, sh, keys@, sel),
{
    // two partitions per worker (balance), and about 32K keys per partition at most (a table in the L2 cache) up to 64
    let by_workers = 2 * workers;
    let by_keys = hint / KM_PART_KEYS + 1;
    let (pb, np) = km_parts(if by_keys > by_workers { by_keys } else { by_workers });
    // 1. partition the selected rows (about 64K rows per task at least, up to 4 tasks per worker)
    let want = n / 65536 + 1;
    let workers = if want < KM_TASKS_PER_WORKER * workers { want } else { KM_TASKS_PER_WORKER * workers };
    let q = n / workers;
    let rm = n % workers;
    let mut tasks: Vec<BitsPartTask> = Vec::new();
    let mut lo: usize = 0;
    let mut k: usize = 0;
    while k < workers
        invariant
            keys@.len() == n, sel_bits_ok(bits@, nw as int, n as int, sel), 1 <= workers <= KM_TASKS_PER_WORKER * MAX_WORKERS,
            pb <= 6, np as u64 == 1u64 << pb, np >= 1, np <= 64,
            k <= workers, q == n / workers, rm == n % workers, tasks@.len() == k,
            lo == split_at(n as int, workers as int, k as int),
            forall|t: int| 0 <= t < k ==> (#[trigger] tasks@[t]).pre() && tasks@[t].keys@ == keys@ && tasks@[t].sel@ == sel
                && tasks@[t].np == np && tasks@[t].n == n && tasks@[t].sd == sd
                && tasks@[t].lo == split_at(n as int, workers as int, t)
                && tasks@[t].hi == split_at(n as int, workers as int, t + 1),
        decreases workers - k,
    {
        proof { lemma_split(n as int, workers as int, k as int); }
        let hi = lo + q + if k < rm { 1 } else { 0 };
        let task = BitsPartTask { keys, n, bits: bits.clone(), nw, pb, np, lo, hi, sd, sel: Ghost(sel) };
        tasks.push(task);
        lo = hi;
        k = k + 1;
    }
    let ghost tasks0 = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    let mut t: usize = 0;
    while t < outs.len()
        invariant t <= outs@.len(), forall|u: int| 0 <= u < t ==> (#[trigger] outs@[u]).ok,
        decreases outs@.len() - t,
    {
        if !outs[t].ok {
            return Ok(None);
        }
        t = t + 1;
    }
    let ghost bounds = Seq::new((workers + 1) as nat, |t: int| split_at(n as int, workers as int, t));
    proof {
        lemma_split(n as int, workers as int, 0);
        assert(bounds[outs@.len() as int] == n as int) by {
            lemma_split(n as int, workers as int, (workers - 1) as int);
        }
        assert forall|u: int| 0 <= u < outs@.len() implies bounds[u] <= #[trigger] bounds[u + 1] by {
            lemma_split(n as int, workers as int, u);
        }
        assert forall|u: int| 0 <= u < outs@.len() implies part_out_ok(#[trigger] outs@[u], keys@, sel, np as int, bounds[u], bounds[u + 1], sd) by {
            assert(tasks0[u].post(outs@[u]));
        }
    }
    let nt = outs.len();
    // 2. the largest partition sizes the tables; with `strict`, a partition may take 16 probe steps per key (plus
    // 64K) for its insertions, and none may hold more than twice its share (plus 64K): random hashing stays far
    // within both, so a failure shows keys that collide under this seed
    let mut most: usize = 0;
    let mut all: usize = 0;
    let mut budgets: Vec<usize> = Vec::new();
    let mut p: usize = 0;
    while p < np
        invariant p <= np, outs@.len() == nt, parts_ok(outs@, bounds, keys@, sel, np as int, n as int, sd), budgets@.len() == p,
        decreases np - p,
    {
        let mut tot: usize = 0;
        let mut t: usize = 0;
        while t < nt
            invariant t <= nt, p < np, outs@.len() == nt, parts_ok(outs@, bounds, keys@, sel, np as int, n as int, sd),
            decreases nt - t,
        {
            proof {
                assert(part_out_ok(outs@[t as int], keys@, sel, np as int, bounds[t as int], bounds[t + 1], sd));
            }
            let a = outs[t].offs[p];
            let b = outs[t].offs[p + 1];
            let d = if b >= a { b - a } else { 0 };
            tot = if tot > usize::MAX - d { usize::MAX } else { tot + d };
            t = t + 1;
        }
        if tot > most { most = tot; }
        all = if all > usize::MAX - tot { usize::MAX } else { all + tot };
        let b = if !strict || tot > (usize::MAX - 65536) / 16 { usize::MAX } else { 16 * tot + 65536 };
        budgets.push(b);
        p = p + 1;
    }
    if strict && most > 65536 && (most - 65536) / 2 > all / np {
        return Ok(None);
    }
    let sh = km_shape_np(pb, np, most, sd);
    let outs = Arc::new(outs);
    match km_build_lists(keys, n, outs, nt, Ghost(bounds), sh, &budgets, dispatch, Ghost(sel)) {
        Ok(Some((tabs, filts))) => Ok(Some((tabs, filts, sh))),
        Ok(None) => Ok(None),
        Err(e) => Err(e),
    }
}

/// The map of the selected rows of key column `keys`: `None` when a check failed. A seed whose hashes put more than
/// twice its share of the keys into one partition, or whose insertions probe too long, is replaced by the next seed;
/// the last seed is taken without these limits (any keys finish).
pub fn km_build_bits(keys: &'static [i64], n: usize, bits: Arc<Vec<u64>>, nw: usize, workers: usize, hint: usize, dispatch: &mut Dispatch,
    Ghost(sel): Ghost<spec_fn(int) -> bool>) -> (r: Result<Option<(Vec<Vec<(i64, usize)>>, Vec<Vec<u64>>, KmShape)>, WorkerFailure>)
    requires keys@.len() == n, sel_bits_ok(bits@, nw as int, n as int, sel), 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(Some((tabs, filts, sh))) ==> km_ok(tabs@, filts@, sh, keys@, sel),
{
    let seeds: [u64; 4] = [0x9E37_79B9_7F4A_7C15u64, 0xC2B2_AE3D_27D4_EB4Fu64, 0x1656_67B1_9E37_79F9u64, 0xD6E8_FEB8_6659_FD93u64];
    let mut i: usize = 0;
    while i < 3
        invariant i <= 3, keys@.len() == n, sel_bits_ok(bits@, nw as int, n as int, sel), 1 <= workers <= MAX_WORKERS,
        decreases 3 - i,
    {
        match km_attempt(keys, n, bits.clone(), nw, workers, hint, dispatch, seeds[i], true, Ghost(sel)) {
            Ok(Some(x)) => { return Ok(Some(x)); },
            Ok(None) => {},
            Err(e) => { return Err(e); },
        }
        i = i + 1;
    }
    km_attempt(keys, n, bits, nw, workers, hint, dispatch, seeds[3], false, Ghost(sel))
}

/// Build the map from the tasks' partitioned rows, one build task per partition: `None` when some partition found no
/// free slot.
pub fn km_build_lists(keys: &'static [i64], n: usize, outs: Arc<Vec<PartOut>>, nt: usize, Ghost(bounds): Ghost<Seq<int>>, sh: KmShape,
    budgets: &Vec<usize>,
    dispatch: &mut Dispatch, Ghost(sel): Ghost<spec_fn(int) -> bool>)
    -> (r: Result<Option<(Vec<Vec<(i64, usize)>>, Vec<Vec<u64>>)>, WorkerFailure>)
    requires
        keys@.len() == n, shape_ok(sh), sh.np <= MAX_WORKERS, outs@.len() == nt, budgets@.len() == sh.np,
        parts_ok(outs@, bounds, keys@, sel, sh.np as int, n as int, sh.seed),
    ensures r matches Ok(Some((tabs, filts))) ==> km_ok(tabs@, filts@, sh, keys@, sel),
{
    let mut tasks: Vec<KeyMapListTask> = Vec::new();
    let mut p: usize = 0;
    while p < sh.np
        invariant
            shape_ok(sh), keys@.len() == n, outs@.len() == nt, parts_ok(outs@, bounds, keys@, sel, sh.np as int, n as int, sh.seed),
            p <= sh.np, tasks@.len() == p, budgets@.len() == sh.np,
            forall|t: int| 0 <= t < p ==> (#[trigger] tasks@[t]).pre() && tasks@[t].p == t && tasks@[t].sh == sh
                && tasks@[t].keys@ == keys@ && tasks@[t].n == n && tasks@[t].sel@ == sel,
        decreases sh.np - p,
    {
        let task = KeyMapListTask { keys, n, outs: outs.clone(), nt, bounds: Ghost(bounds), sh, p, budget: budgets[p], sel: Ghost(sel) };
        tasks.push(task);
        p = p + 1;
    }
    let ghost tasks0 = tasks@;
    let res = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    let ghost res0 = res@;
    proof {
        assert forall|u: int| 0 <= u < sh.np implies (#[trigger] res0[u]).ok ==> (
            table_ok(res0[u].table@, u, sh.np as int, sh.len as int, keys@, sel, sh.seed)
            && table_complete(res0[u].table@, u, sh.np as int, keys@, sel, n as int, sh.seed)
            && filter_ok(res0[u].filt@, res0[u].table@, sh.len as int, sh.fw as int, sh.seed)) by {
            assert(tasks0[u].post(res0[u]));
        }
    }
    let mut res = res;
    let mut tabs: Vec<Vec<(i64, usize)>> = Vec::new();
    let mut filts: Vec<Vec<u64>> = Vec::new();
    let mut u: usize = 0;
    while u < sh.np
        invariant
            u <= sh.np, res0.len() == sh.np, res@ == res0.subrange(u as int, sh.np as int), tabs@.len() == u, filts@.len() == u,
            forall|v: int| 0 <= v < sh.np ==> (#[trigger] res0[v]).ok ==> (
                table_ok(res0[v].table@, v, sh.np as int, sh.len as int, keys@, sel, sh.seed)
                && table_complete(res0[v].table@, v, sh.np as int, keys@, sel, n as int, sh.seed)
                && filter_ok(res0[v].filt@, res0[v].table@, sh.len as int, sh.fw as int, sh.seed)),
            forall|v: int| 0 <= v < u ==> #[trigger] tabs@[v]@ == res0[v].table@ && filts@[v]@ == res0[v].filt@ && res0[v].ok,
        decreases sh.np - u,
    {
        let o = res.remove(0);
        let BuildOut { table, filt, ok } = o;
        if !ok {
            return Ok(None);
        }
        tabs.push(table);
        filts.push(filt);
        proof {
            assert(res@ =~= res0.subrange(u + 1, sh.np as int));
        }
        u = u + 1;
    }
    proof {
        assert forall|v: int| 0 <= v < sh.np implies table_ok(#[trigger] tabs@[v]@, v, sh.np as int, sh.len as int, keys@, sel, sh.seed) by {
            assert(tabs@[v]@ == res0[v].table@);
        }
        assert forall|v: int| 0 <= v < sh.np implies table_complete(#[trigger] tabs@[v]@, v, sh.np as int, keys@, sel, keys@.len() as int, sh.seed) by {
            assert(tabs@[v]@ == res0[v].table@);
        }
        assert forall|v: int| 0 <= v < sh.np implies filter_ok(#[trigger] filts@[v]@, tabs@[v]@, sh.len as int, sh.fw as int, sh.seed) by {
            assert(tabs@[v]@ == res0[v].table@ && filts@[v]@ == res0[v].filt@);
        }
    }
    Ok(Some((tabs, filts)))
}

} // verus!
