//! The supplier key map: from an `l_suppkey` value to its "slot", a cell that stands for exactly one supplier key and
//! knows the `supplier` row holding it. Its representation is chosen from the keys of the call, by what the data
//! shows, never by an assumed layout:
//! - `Ident`: the keys are `base, base + 1, ..` in row order (checked over every row): slot = row = key - base;
//! - `Direct`: the keys lie in a span of at most `DIRECT_SPAN_FACTOR * ns + DIRECT_SPAN_EXTRA` values from `lo`:
//!   slot = key - lo; position segments of `2^sbits` cells hold `row + 1` per slot (0: no supplier has that key);
//! - `Hash`: any other keys: `2^rbits` regions of `2^lbits` cells each; a key lives in the region given by the top
//!   `rbits` bits of its mixed hash (`mix`), in a cell found by linear probing inside the region; a cell holds
//!   `(key, row + 1)` (row 0: empty); slot = region * 2^lbits + cell. Every region has at least twice as many cells
//!   as keys; a key set whose largest region exceeds `REGION_SKEW` times the mean (keys that collide under `mix`) is
//!   kept in one region.
//! With more workers and many keys the `Hash` map is built in two parallel stages: tasks over supplier row ranges
//! scatter `(key, row)` by region (`ScatterTask`), then one task per region group inserts them (`RegionTask`).
//!
//! Meaning (`map_wf`): a slot answered for a key holds that key (`find`); slots holding a key hold distinct keys
//! (`slot_key` is injective) and know the supplier row with their key (`slot_row`). A key the map does not answer
//! has no slot for the fast path (the caller then declines; every supplier key is answered by construction, which
//! the proof does not need). Every key's route (`route_spec`: its region, or its slot range in `Ident`) is a function
//! of the key alone, so the fast path can partition rows by route before any table lookup.
use vstd::prelude::*;
use crate::gendb_entry::parallel::{Dispatch, fork_join, MAX_WORKERS, WorkerTask};

verus! {

/// Span factor of the `Direct` representation: at most this many slots per supplier row.
pub const DIRECT_SPAN_FACTOR: u64 = 4;

/// Extra slots allowed in the `Direct` representation (small supplier tables with spread keys).
pub const DIRECT_SPAN_EXTRA: u64 = 4096;

/// Supplier tables from this many rows build their `Hash` map with parallel tasks.
pub const PAR_BUILD_KEYS: usize = 65536;

/// Keys per region aimed at by the `Hash` map (a region of 2^lbits >= 2 * keys cells stays in a core's cache).
pub const REGION_KEYS: usize = 8192;

/// A region with more than this many times the mean keys makes the map one region.
pub const REGION_SKEW: usize = 8;

/// No two supplier rows share a key (the declared primary key).
pub open spec fn keys_unique(keys: Seq<i64>) -> bool {
    forall|i: int, j: int| 0 <= i < keys.len() && 0 <= j < keys.len() && #[trigger] keys[i] == #[trigger] keys[j] ==> i == j
}

/// The mixed 64-bit hash of a key (the splitmix64 finalizer: every input bit reaches every output bit).
pub open spec fn mix_spec(key: i64) -> u64 {
    let z0 = key as u64;
    let z1 = (z0 ^ (z0 >> 30u64)).wrapping_mul(0xBF58_476D_1CE4_E5B9u64);
    let z2 = (z1 ^ (z1 >> 27u64)).wrapping_mul(0x94D0_49BB_1331_11EBu64);
    z2 ^ (z2 >> 31u64)
}

pub fn mix(key: i64) -> (h: u64)
    ensures h == mix_spec(key),
    no_unwind
{
    let z0 = key as u64;
    let z1 = (z0 ^ (z0 >> 30u64)).wrapping_mul(0xBF58_476D_1CE4_E5B9u64);
    let z2 = (z1 ^ (z1 >> 27u64)).wrapping_mul(0x94D0_49BB_1331_11EBu64);
    z2 ^ (z2 >> 31u64)
}

/// The region of a hash: its top `rbits` bits (region 0 when `rbits == 0`).
pub open spec fn region_spec(h: u64, rbits: u32) -> int {
    if rbits == 0 { 0 } else { (h >> (64 - rbits) as u64) as int }
}

pub fn region_of(h: u64, rbits: u32) -> (r: usize)
    requires rbits <= 16,
    ensures r as int == region_spec(h, rbits), r < pow2(rbits as nat),
    no_unwind
{
    if rbits == 0 {
        proof { vstd::arithmetic::power2::lemma2_to64(); }
        0
    } else {
        let s = (64 - rbits) as u64;
        let r = h >> s;
        proof {
            lemma_shr_bound(h, rbits);
            if rbits < 16 {
                vstd::arithmetic::power2::lemma_pow2_strictly_increases(rbits as nat, 16);
            }
            vstd::arithmetic::power2::lemma2_to64();
            assert(r < 0x1_0000);
        }
        r as usize
    }
}

/// `h >> (64 - b) < 2^b`.
pub proof fn lemma_shr_bound(h: u64, b: u32)
    requires 1 <= b <= 16,
    ensures (h >> (64 - b) as u64) < pow2(b as nat),
{
    vstd::arithmetic::power2::lemma2_to64();
    let s = (64 - b) as u64;
    assert(h >> s <= u64::MAX >> s) by (bit_vector);
    if b == 1 { assert(u64::MAX >> 63u64 == 1u64) by (bit_vector); }
    else if b == 2 { assert(u64::MAX >> 62u64 == 3u64) by (bit_vector); }
    else if b == 3 { assert(u64::MAX >> 61u64 == 7u64) by (bit_vector); }
    else if b == 4 { assert(u64::MAX >> 60u64 == 15u64) by (bit_vector); }
    else if b == 5 { assert(u64::MAX >> 59u64 == 31u64) by (bit_vector); }
    else if b == 6 { assert(u64::MAX >> 58u64 == 63u64) by (bit_vector); }
    else if b == 7 { assert(u64::MAX >> 57u64 == 127u64) by (bit_vector); }
    else if b == 8 { assert(u64::MAX >> 56u64 == 255u64) by (bit_vector); }
    else if b == 9 { assert(u64::MAX >> 55u64 == 511u64) by (bit_vector); }
    else if b == 10 { assert(u64::MAX >> 54u64 == 1023u64) by (bit_vector); }
    else if b == 11 { assert(u64::MAX >> 53u64 == 2047u64) by (bit_vector); }
    else if b == 12 { assert(u64::MAX >> 52u64 == 4095u64) by (bit_vector); }
    else if b == 13 { assert(u64::MAX >> 51u64 == 8191u64) by (bit_vector); }
    else if b == 14 { assert(u64::MAX >> 50u64 == 16383u64) by (bit_vector); }
    else if b == 15 { assert(u64::MAX >> 49u64 == 32767u64) by (bit_vector); }
    else { assert(u64::MAX >> 48u64 == 65535u64) by (bit_vector); }
}

/// `2^e` (vstd's `pow2`).
pub open spec fn pow2(e: nat) -> int {
    vstd::arithmetic::power2::pow2(e) as int
}

/// `2^e` for `e <= 31`.
pub fn pow2_exec(e: u32) -> (r: usize)
    requires e <= 31,
    ensures r as int == pow2(e as nat), r >= 1,
    no_unwind
{
    let mut r: usize = 1;
    let mut i: u32 = 0;
    proof {
        vstd::arithmetic::power2::lemma2_to64();
    }
    while i < e
        invariant i <= e <= 31, r as int == pow2(i as nat), 1 <= r <= 0x8000_0000,
        decreases e - i,
    {
        proof {
            vstd::arithmetic::power2::lemma_pow2_unfold((i + 1) as nat);
            vstd::arithmetic::power2::lemma_pow2_strictly_increases((i + 1) as nat, 32);
            vstd::arithmetic::power2::lemma2_to64();
            if i + 1 < 31 {
                vstd::arithmetic::power2::lemma_pow2_strictly_increases((i + 1) as nat, 31);
            }
        }
        r = r * 2;
        i = i + 1;
    }
    r
}

/// `x / 2^e`.
pub fn shr_u(x: usize, e: u32) -> (r: usize)
    requires e < 64,
    ensures r as int == x as int / pow2(e as nat), r <= x,
    no_unwind
{
    proof {
        vstd::bits::lemma_u64_shr_is_div(x as u64, e as u64);
        vstd::arithmetic::power2::lemma_pow2_pos(e as nat);
        vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(x as int, 1, pow2(e as nat));
    }
    ((x as u64) >> (e as u64)) as usize
}

/// `x % 2^e`.
pub fn low_u(x: usize, e: u32) -> (r: usize)
    requires e < 64,
    ensures r as int == x as int % pow2(e as nat), r <= x,
    no_unwind
{
    let one: u64 = 1;
    proof {
        vstd::bits::lemma_u64_pow2_no_overflow(e as nat);
        vstd::bits::lemma_u64_shl_is_mul(one, e as u64);
        vstd::bits::lemma_u64_low_bits_mask_is_mod(x as u64, e as nat);
        vstd::arithmetic::power2::lemma_pow2_pos(e as nat);
        vstd::arithmetic::div_mod::lemma_mod_bound(x as int, pow2(e as nat));
        vstd::arithmetic::div_mod::lemma_mod_is_mod_recursive(x as int, pow2(e as nat));
    }
    let mask = (one << (e as u64)) - 1;
    proof {
        assert(mask == vstd::bits::low_bits_mask(e as nat) as u64);
        vstd::arithmetic::div_mod::lemma_mod_decreases(x as nat, pow2(e as nat) as nat);
    }
    ((x as u64) & mask) as usize
}

/// A supplier key map (see the module header).
pub enum KeyMap {
    Ident { base: i64, ns: usize },
    Direct { lo: i64, span: usize, sbits: u32, segs: Vec<Vec<u32>> },
    Hash { rbits: u32, lbits: u32, regions: Vec<Vec<(i64, u32)>> },
}

/// The slots of the map.
pub open spec fn nslots(m: KeyMap) -> int {
    match m {
        KeyMap::Ident { ns, .. } => ns as int,
        KeyMap::Direct { span, .. } => span as int,
        KeyMap::Hash { rbits, lbits, .. } => pow2(rbits as nat) * pow2(lbits as nat),
    }
}

/// The position cell of `Direct` slot `d`.
pub open spec fn dcell(segs: Seq<Vec<u32>>, sbits: u32, d: int) -> u32 {
    segs[d / pow2(sbits as nat)]@[d % pow2(sbits as nat)]
}

/// The key a slot holds, if any.
pub open spec fn slot_key(m: KeyMap, s: int) -> Option<i64> {
    match m {
        KeyMap::Ident { base, ns } => if 0 <= s < ns { Some((base + s) as i64) } else { None },
        KeyMap::Direct { lo, span, sbits, segs } =>
            if 0 <= s < span && dcell(segs@, sbits, s) != 0 { Some((lo + s) as i64) } else { None },
        KeyMap::Hash { rbits, lbits, regions } => {
            let r = s / pow2(lbits as nat);
            let i = s % pow2(lbits as nat);
            if 0 <= s < nslots(m) && regions@[r]@[i].1 != 0 { Some(regions@[r]@[i].0) } else { None }
        },
    }
}

/// The supplier row of a slot that holds a key.
pub open spec fn slot_row(m: KeyMap, s: int) -> int {
    match m {
        KeyMap::Ident { .. } => s,
        KeyMap::Direct { sbits, segs, .. } => dcell(segs@, sbits, s) as int - 1,
        KeyMap::Hash { lbits, regions, .. } => regions@[s / pow2(lbits as nat)]@[s % pow2(lbits as nat)].1 as int - 1,
    }
}

/// Every nonzero cell `i` of a position segment starting at slot `a` holds `row + 1` of the row with key
/// `lo + a + i`.
pub open spec fn seg_ok(seg: Seq<u32>, a: int, lo: int, keys: Seq<i64>) -> bool {
    forall|i: int| 0 <= i < seg.len() && #[trigger] seg[i] != 0 ==>
        seg[i] as int - 1 < keys.len() && keys[seg[i] as int - 1] as int == lo + a + i
}

/// A hash region: every occupied cell holds the key of its row, routed to region `r`; the rows of the occupied
/// cells are distinct.
pub open spec fn region_ok(tab: Seq<(i64, u32)>, r: int, rbits: u32, keys: Seq<i64>) -> bool {
    &&& forall|i: int| 0 <= i < tab.len() && #[trigger] tab[i].1 != 0 ==>
        tab[i].1 as int - 1 < keys.len() && keys[tab[i].1 as int - 1] == tab[i].0
        && region_spec(mix_spec(tab[i].0), rbits) == r
    &&& forall|i: int, j: int| 0 <= i < tab.len() && 0 <= j < tab.len() && i != j && #[trigger] tab[i].1 != 0
        && #[trigger] tab[j].1 != 0 ==> tab[i].1 != tab[j].1
}

/// The map's slots hold keys of `keys` (`ns` rows, distinct), each with its row; no two slots hold one key.
pub open spec fn map_wf(m: KeyMap, keys: Seq<i64>) -> bool {
    &&& keys.len() < 0x1_0000_0000
    &&& keys_unique(keys)
    &&& nslots(m) < 0x1_0000_0000
    &&& match m {
        KeyMap::Ident { base, ns } => ns == keys.len()
            && forall|i: int| 0 <= i < ns ==> #[trigger] keys[i] as int == base as int + i,
        KeyMap::Direct { lo, span, sbits, segs } => sbits <= 30 && segs@.len() * pow2(sbits as nat) >= span
            && forall|g: int| 0 <= g < segs@.len() ==> (#[trigger] segs@[g])@.len() == pow2(sbits as nat)
                && seg_ok(segs@[g]@, g * pow2(sbits as nat), lo as int, keys),
        KeyMap::Hash { rbits, lbits, regions } => rbits <= 16 && 4 <= lbits <= 30 && rbits + lbits <= 31
            && regions@.len() == pow2(rbits as nat)
            && forall|r: int| 0 <= r < regions@.len() ==> (#[trigger] regions@[r])@.len() == pow2(lbits as nat)
                && region_ok(regions@[r]@, r, rbits, keys),
    }
}

/// What `map_wf` gives about slots: an answered slot's row holds its key; one key, one slot.
pub proof fn lemma_slots(m: KeyMap, keys: Seq<i64>)
    requires map_wf(m, keys),
    ensures
        forall|s: int| 0 <= s < nslots(m) && (#[trigger] slot_key(m, s)) is Some ==>
            0 <= slot_row(m, s) < keys.len() && keys[slot_row(m, s)] == slot_key(m, s)->Some_0,
        forall|s: int, t: int| 0 <= s < nslots(m) && 0 <= t < nslots(m) && (#[trigger] slot_key(m, s)) is Some
            && #[trigger] slot_key(m, t) == slot_key(m, s) ==> s == t,
{
    match m {
        KeyMap::Ident { base, ns } => {
            assert forall|s: int| 0 <= s < nslots(m) && (#[trigger] slot_key(m, s)) is Some implies
                0 <= slot_row(m, s) < keys.len() && keys[slot_row(m, s)] == slot_key(m, s)->Some_0 by {
                assert(keys[s] as int == base as int + s);
            }
            assert forall|s: int, t: int| 0 <= s < nslots(m) && 0 <= t < nslots(m) && (#[trigger] slot_key(m, s)) is Some
                && #[trigger] slot_key(m, t) == slot_key(m, s) implies s == t by {
                assert(keys[s] as int == base as int + s);
                assert(keys[t] as int == base as int + t);
            }
        },
        KeyMap::Direct { lo, span, sbits, segs } => {
            let l = pow2(sbits as nat);
            vstd::arithmetic::power2::lemma_pow2_pos(sbits as nat);
            assert forall|s: int| 0 <= s < nslots(m) && (#[trigger] slot_key(m, s)) is Some implies
                0 <= slot_row(m, s) < keys.len() && keys[slot_row(m, s)] == slot_key(m, s)->Some_0 by {
                lemma_cell_of(s, l, segs@.len() as int);
                let g = s / l;
                assert(seg_ok(segs@[g]@, g * l, lo as int, keys));
            }
            assert forall|s: int, t: int| 0 <= s < nslots(m) && 0 <= t < nslots(m) && (#[trigger] slot_key(m, s)) is Some
                && #[trigger] slot_key(m, t) == slot_key(m, s) implies s == t by {
                lemma_cell_of(s, l, segs@.len() as int);
                lemma_cell_of(t, l, segs@.len() as int);
                let (gs, gt) = (s / l, t / l);
                assert(seg_ok(segs@[gs]@, gs * l, lo as int, keys));
                assert(seg_ok(segs@[gt]@, gt * l, lo as int, keys));
                let rs = dcell(segs@, sbits, s) as int - 1;
                let rt = dcell(segs@, sbits, t) as int - 1;
                assert(keys[rs] as int == lo as int + s);
                assert(keys[rt] as int == lo as int + t);
            }
        },
        KeyMap::Hash { rbits, lbits, regions } => {
            let l = pow2(lbits as nat);
            vstd::arithmetic::power2::lemma_pow2_pos(lbits as nat);
            vstd::arithmetic::power2::lemma_pow2_pos(rbits as nat);
            assert forall|s: int| 0 <= s < nslots(m) && (#[trigger] slot_key(m, s)) is Some implies
                0 <= slot_row(m, s) < keys.len() && keys[slot_row(m, s)] == slot_key(m, s)->Some_0 by {
                lemma_cell_of(s, l, pow2(rbits as nat));
                let r = s / l;
                assert(region_ok(regions@[r]@, r, rbits, keys));
            }
            assert forall|s: int, t: int| 0 <= s < nslots(m) && 0 <= t < nslots(m) && (#[trigger] slot_key(m, s)) is Some
                && #[trigger] slot_key(m, t) == slot_key(m, s) implies s == t by {
                lemma_cell_of(s, l, pow2(rbits as nat));
                lemma_cell_of(t, l, pow2(rbits as nat));
                let (rs, is, rt, it) = (s / l, s % l, t / l, t % l);
                assert(region_ok(regions@[rs]@, rs, rbits, keys));
                assert(region_ok(regions@[rt]@, rt, rbits, keys));
                let ks = regions@[rs]@[is];
                let kt = regions@[rt]@[it];
                // the same key routes to one region; one region holds a row once; rows hold distinct keys
                assert(rs == rt);
                assert(keys[ks.1 as int - 1] == keys[kt.1 as int - 1]);
                assert(ks.1 == kt.1);
                if is != it {
                    assert(regions@[rs]@[is].1 != regions@[rs]@[it].1);
                }
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod(s, l);
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod(t, l);
            }
        },
    }
}

/// Region and cell of a slot.
pub proof fn lemma_cell_of(s: int, l: int, nr: int)
    requires l >= 1, nr >= 1, 0 <= s < nr * l,
    ensures 0 <= s / l < nr, 0 <= s % l < l, s == (s / l) * l + s % l,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(s, l);
    vstd::arithmetic::div_mod::lemma_mod_bound(s, l);
    vstd::arithmetic::div_mod::lemma_div_pos_is_pos(s, l);
    vstd::arithmetic::div_mod::lemma_div_by_multiple_is_strongly_ordered(s, nr * l, nr, l);
    assert(s / l < nr) by {
        vstd::arithmetic::div_mod::lemma_div_is_ordered(s, nr * l - 1, l);
        assert((nr * l - 1) / l < nr) by {
            vstd::arithmetic::div_mod::lemma_div_multiples_vanish_fancy(nr - 1, l - 1, l);
            assert(nr * l - 1 == (nr - 1) * l + (l - 1)) by (nonlinear_arith);
        }
    }
    assert(s == l * (s / l) + s % l);
    assert(l * (s / l) == (s / l) * l) by (nonlinear_arith);
}

/// The route of a key: its region (`Hash`) or its slot range of `2^pshift` slots (`Ident`, keys of the range).
pub open spec fn route_spec(m: KeyMap, pshift: u32, key: i64) -> int {
    match m {
        KeyMap::Ident { base, .. } => (key as int - base as int) / pow2(pshift as nat),
        KeyMap::Direct { lo, .. } => (key as int - lo as int) / pow2(pshift as nat),
        KeyMap::Hash { rbits, .. } => region_spec(mix_spec(key), rbits),
    }
}

/// The first slot of route `p`.
pub open spec fn part_lo(m: KeyMap, pshift: u32, p: int) -> int {
    match m {
        KeyMap::Ident { ns, .. } => if p * pow2(pshift as nat) < ns { p * pow2(pshift as nat) } else { ns as int },
        KeyMap::Direct { span, .. } => if p * pow2(pshift as nat) < span { p * pow2(pshift as nat) } else { span as int },
        KeyMap::Hash { lbits, .. } => p * pow2(lbits as nat),
    }
}

/// The routes of the map (`Ident`: slot ranges of `2^pshift`; `Hash`: regions).
pub open spec fn nparts(m: KeyMap, pshift: u32) -> int {
    match m {
        KeyMap::Ident { ns, .. } => ns as int / pow2(pshift as nat) + 1,
        KeyMap::Direct { span, .. } => span as int / pow2(pshift as nat) + 1,
        KeyMap::Hash { rbits, .. } => pow2(rbits as nat),
    }
}

/// The slot of `key`, or `None` when the map has none.
pub fn find(m: &KeyMap, key: i64, Ghost(keys): Ghost<Seq<i64>>) -> (r: Option<usize>)
    requires map_wf(*m, keys),
    ensures r matches Some(s) ==> s < nslots(*m) && slot_key(*m, s as int) == Some(key),
    no_unwind
{
    match m {
        KeyMap::Ident { base, ns } => {
            let d = key as i128 - *base as i128;
            if 0 <= d && d < *ns as i128 {
                proof {
                    assert(keys[d as int] as int == *base as int + d);
                    vstd::arithmetic::power2::lemma2_to64();
                }
                Some(d as usize)
            } else {
                None
            }
        },
        KeyMap::Direct { lo, span, sbits, segs } => {
            let d = key as i128 - *lo as i128;
            if d < 0 || d >= *span as i128 {
                return None;
            }
            let d = d as usize;
            let g = shr_u(d, *sbits);
            let i = low_u(d, *sbits);
            if g < segs.len() && i < segs[g].len() && segs[g][i] != 0 {
                Some(d)
            } else {
                None
            }
        },
        KeyMap::Hash { rbits, lbits, regions } => {
            let r = region_of(mix(key), *rbits);
            let tab = &regions[r];
            proof {
                assert(region_ok(regions@[r as int]@, r as int, *rbits, keys));
                vstd::arithmetic::power2::lemma_pow2_pos(*lbits as nat);
            }
            match probe(tab, key, mix(key), Ghost(r as int), Ghost(*rbits), Ghost(keys)) {
                Some(i) => {
                    let l = pow2_exec(*lbits);
                    proof {
                        vstd::arithmetic::power2::lemma_pow2_pos(*rbits as nat);
                        lemma_slot_parts(r as int, i as int, l as int, pow2(*rbits as nat));
                    }
                    Some(r * l + i)
                },
                None => None,
            }
        },
    }
}

/// Slot `r * l + i` of region `r`, cell `i`.
pub proof fn lemma_slot_parts(r: int, i: int, l: int, nr: int)
    requires 0 <= r < nr, 0 <= i < l,
    ensures 0 <= r * l + i < nr * l, (r * l + i) / l == r, (r * l + i) % l == i,
{
    assert((r + 1) * l <= nr * l) by (nonlinear_arith) requires r + 1 <= nr, l >= 0;
    assert((r + 1) * l == r * l + l) by (nonlinear_arith);
    assert(0 <= r * l) by (nonlinear_arith) requires 0 <= r, 0 <= l;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(r * l + i, l, r, i);
}

/// The cell of `key` in a region table (linear probing from the low bits of `h`), or `None`.
pub fn probe(tab: &Vec<(i64, u32)>, key: i64, h: u64, Ghost(r): Ghost<int>, Ghost(rbits): Ghost<u32>,
    Ghost(keys): Ghost<Seq<i64>>) -> (c: Option<usize>)
    requires tab@.len() >= 1, region_ok(tab@, r, rbits, keys),
    ensures c matches Some(i) ==> i < tab@.len() && tab@[i as int].1 != 0 && tab@[i as int].0 == key,
    no_unwind
{
    let len = tab.len();
    let mask = (len - 1) as u64;
    proof {
        assert(h & mask <= mask) by (bit_vector);
    }
    let mut i = (h & mask) as usize;
    let mut probes: usize = 0;
    while probes < len
        invariant len == tab@.len(), i < len, probes <= len,
        decreases len - probes,
    {
        let e = tab[i];
        if e.1 == 0 {
            return None;
        }
        if e.0 == key {
            return Some(i);
        }
        i = if i + 1 == len { 0 } else { i + 1 };
        probes = probes + 1;
    }
    None
}

/// The supplier row of slot `s` (a slot holding a key).
pub fn row_of(m: &KeyMap, s: usize, Ghost(keys): Ghost<Seq<i64>>) -> (row: usize)
    requires map_wf(*m, keys), s < nslots(*m), slot_key(*m, s as int) is Some,
    ensures row as int == slot_row(*m, s as int), row < keys.len(), keys[row as int] == slot_key(*m, s as int)->Some_0,
    no_unwind
{
    proof {
        lemma_slots(*m, keys);
    }
    match m {
        KeyMap::Ident { .. } => s,
        KeyMap::Direct { sbits, segs, .. } => {
            let g = shr_u(s, *sbits);
            let i = low_u(s, *sbits);
            proof {
                vstd::arithmetic::power2::lemma_pow2_pos(*sbits as nat);
                if segs@.len() == 0 {
                    assert(segs@.len() * pow2(*sbits as nat) == 0) by (nonlinear_arith) requires segs@.len() == 0;
                }
                lemma_cell_of(s as int, pow2(*sbits as nat), segs@.len() as int);
            }
            (segs[g][i] - 1) as usize
        },
        KeyMap::Hash { rbits, lbits, regions } => {
            let l = pow2_exec(*lbits);
            let g = shr_u(s, *lbits);
            let i = low_u(s, *lbits);
            proof {
                vstd::arithmetic::power2::lemma_pow2_pos(*rbits as nat);
                lemma_cell_of(s as int, l as int, pow2(*rbits as nat));
            }
            (regions[g][i].1 - 1) as usize
        },
    }
}

/// Whether the keys `[lo, hi)` are `base + i` (chunks of 1024 keys compared without a branch per key, so the compare
/// vectorizes).
pub fn chunk_dense(keys: &[i64], base: i64, lo: usize, hi: usize) -> (dense: bool)
    requires lo <= hi <= keys@.len(), base as int + keys@.len() - 1 <= i64::MAX, keys@.len() < 0x1_0000_0000,
    ensures dense ==> forall|i: int| lo <= i < hi ==> #[trigger] keys@[i] as int == base as int + i,
    no_unwind
{
    let ghost ns = keys@.len();
    let mut i: usize = lo;
    while i < hi
        invariant
            lo <= i <= hi <= ns, ns == keys@.len(), ns < 0x1_0000_0000,
            base as int + ns - 1 <= i64::MAX,
            forall|r: int| lo <= r < i ==> #[trigger] keys@[r] as int == base as int + r,
        decreases hi - i,
    {
        let e = if hi - i > 1024 { i + 1024 } else { hi };
        let mut diff: u64 = 0;
        let mut j: usize = i;
        while j < e
            invariant
                ns == keys@.len(), ns < 0x1_0000_0000,
                i <= j <= e <= hi <= ns,
                base as int + ns - 1 <= i64::MAX,
                diff == 0 ==> forall|r: int| i <= r < j ==> #[trigger] keys@[r] as int == base as int + r,
            decreases e - j,
        {
            let k = keys[j];
            let v = base + j as i64;
            let x = (k ^ v) as u64;
            let nd = diff | x;
            proof {
                assert(nd == 0u64 ==> diff == 0u64 && x == 0u64) by (bit_vector) requires nd == diff | x;
                assert(x == 0u64 ==> k == v) by (bit_vector) requires x == (k ^ v) as u64;
                if nd == 0 {
                    assert(keys@[j as int] as int == base as int + j as int);
                }
            }
            diff = nd;
            j = j + 1;
        }
        if diff != 0 {
            return false;
        }
        i = e;
    }
    true
}

/// Whether the keys fit `base + ns - 1 <= i64::MAX` for `base = keys[0]`, the base of a dense run.
pub fn dense_base(keys: &[i64], ns: usize) -> (r: Option<i64>)
    requires keys@.len() == ns,
    ensures r matches Some(b) ==> ns >= 1 && b == keys@[0] && b as int + ns - 1 <= i64::MAX,
{
    if ns == 0 {
        return None;
    }
    let base = keys[0];
    if base as i128 + ns as i128 - 1 > i64::MAX as i128 {
        return None;
    }
    Some(base)
}

/// One pass over the keys: whether they are `keys[0] + i` in row order.
pub fn keys_dense(keys: &[i64], ns: usize) -> (dense: bool)
    requires keys@.len() == ns, ns >= 1, ns < 0x1_0000_0000,
    ensures dense ==> forall|i: int| 0 <= i < ns ==> #[trigger] keys@[i] as int == keys@[0] as int + i,
{
    match dense_base(keys, ns) {
        Some(base) => chunk_dense(keys, base, 0, ns),
        None => false,
    }
}

// ------------------------------------------------------------------------------------------------ hash build

/// A scattered `(key, row)` list of region `r`: each row holds its key and routes there.
pub open spec fn scatter_ok(l: Seq<(i64, u32)>, r: int, rbits: u32, keys: Seq<i64>) -> bool {
    forall|q: int| 0 <= q < l.len() ==> (#[trigger] l[q]).1 as int >= 1 && l[q].1 as int - 1 < keys.len()
        && keys[l[q].1 as int - 1] == l[q].0 && region_spec(mix_spec(l[q].0), rbits) == r
}

/// Stage A: the rows `[lo, hi)` scattered by region (one list per region; entries `(key, row + 1)`).
pub fn scatter(keys: &[i64], lo: usize, hi: usize, rbits: u32) -> (lists: Vec<Vec<(i64, u32)>>)
    requires keys@.len() < 0x1_0000_0000, lo <= hi <= keys@.len(), rbits <= 16,
    ensures
        lists@.len() == pow2(rbits as nat),
        forall|r: int| 0 <= r < lists@.len() ==> scatter_ok((#[trigger] lists@[r])@, r, rbits, keys@),
{
    let nr = pow2_exec(rbits);
    let mut lists: Vec<Vec<(i64, u32)>> = Vec::with_capacity(nr);
    let mut r: usize = 0;
    while r < nr
        invariant r <= nr, lists@.len() == r, forall|q: int| 0 <= q < r ==> (#[trigger] lists@[q])@.len() == 0,
        decreases nr - r,
    {
        lists.push(Vec::new());
        r = r + 1;
    }
    let mut i: usize = lo;
    while i < hi
        invariant
            keys@.len() < 0x1_0000_0000,
            lo <= i <= hi <= keys@.len(),
            rbits <= 16,
            nr as int == pow2(rbits as nat),
            lists@.len() == nr,
            forall|r: int| 0 <= r < lists@.len() ==> scatter_ok((#[trigger] lists@[r])@, r, rbits, keys@),
        decreases hi - i,
    {
        let key = keys[i];
        let r = region_of(mix(key), rbits);
        let ghost before = lists@;
        lists[r].push((key, (i + 1) as u32));
        proof {
            assert forall|q: int| 0 <= q < lists@.len() implies scatter_ok((#[trigger] lists@[q])@, q, rbits, keys@) by {
                if q != r as int {
                    assert(lists@[q] == before[q]);
                } else {
                    let lq = lists@[q]@;
                    assert forall|u: int| 0 <= u < lq.len() implies (#[trigger] lq[u]).1 as int >= 1 && lq[u].1 as int - 1 < keys@.len()
                        && keys@[lq[u].1 as int - 1] == lq[u].0 && region_spec(mix_spec(lq[u].0), rbits) == q by {
                        if u < lq.len() - 1 {
                            assert(lq[u] == before[q]@[u]);
                        }
                    }
                }
            }
        }
        i = i + 1;
    }
    lists
}

/// Stage B: region `r`'s table of `2^lbits` cells from the scattered lists `parts[t][r]`, rows inserted in increasing
/// order (checked: `None` if not, or if the table fills).
pub fn build_region(parts: &Vec<Vec<Vec<(i64, u32)>>>, r: usize, rbits: u32, lbits: u32, Ghost(keys): Ghost<Seq<i64>>)
    -> (tab: Option<Vec<(i64, u32)>>)
    requires
        4 <= lbits <= 30,
        parts_scattered(parts@, pow2(rbits as nat), rbits, keys),
        r < pow2(rbits as nat),
    ensures tab matches Some(tb) ==> tb@.len() == pow2(lbits as nat) && region_ok(tb@, r as int, rbits, keys),
{
    let cells = pow2_exec(lbits);
    proof {
        vstd::arithmetic::power2::lemma_pow2_strictly_increases(3, lbits as nat);
        vstd::arithmetic::power2::lemma2_to64();
    }
    let mut tab: Vec<(i64, u32)> = Vec::with_capacity(cells);
    let mut z: usize = 0;
    while z < cells
        invariant z <= cells, tab@.len() == z, forall|h: int| 0 <= h < z ==> #[trigger] tab@[h].1 == 0u32,
        decreases cells - z,
    {
        tab.push((0i64, 0u32));
        z = z + 1;
    }
    // every occupied cell's row is at most `last`
    let mut last: u32 = 0;
    let mut t: usize = 0;
    while t < parts.len()
        invariant
            cells as int == pow2(lbits as nat),
            cells >= 16,
            tab@.len() == cells,
            region_ok(tab@, r as int, rbits, keys),
            forall|i: int| 0 <= i < tab@.len() ==> #[trigger] tab@[i].1 <= last,
            parts_scattered(parts@, pow2(rbits as nat), rbits, keys),
            r < pow2(rbits as nat),
        decreases parts@.len() - t,
    {
        let l = &parts[t][r];
        proof {
            assert(scatter_ok(parts@[t as int]@[r as int]@, r as int, rbits, keys));
        }
        let mut q: usize = 0;
        while q < l.len()
            invariant
                cells as int == pow2(lbits as nat),
                cells >= 16,
                tab@.len() == cells,
                region_ok(tab@, r as int, rbits, keys),
                forall|i: int| 0 <= i < tab@.len() ==> #[trigger] tab@[i].1 <= last,
                scatter_ok(l@, r as int, rbits, keys),
            decreases l@.len() - q,
        {
            let (key, row1) = l[q];
            if row1 <= last {
                return None;
            }
            proof {
                assert(scatter_ok(l@, r as int, rbits, keys));
                assert(l@[q as int] == (key, row1));
            }
            let h = mix(key);
            let mask = (cells - 1) as u64;
            proof {
                assert(h & mask <= mask) by (bit_vector);
            }
            let mut i = (h & mask) as usize;
            let mut probes: usize = 0;
            while tab[i].1 != 0
                invariant
                    tab@.len() == cells,
                    cells >= 16,
                    i < cells,
                    probes < cells,
                decreases cells - probes,
            {
                if probes + 1 >= cells {
                    return None;
                }
                i = if i + 1 == cells { 0 } else { i + 1 };
                probes = probes + 1;
            }
            let ghost before = tab@;
            tab.set(i, (key, row1));
            proof {
                assert forall|a: int| 0 <= a < tab@.len() && #[trigger] tab@[a].1 != 0 implies
                    tab@[a].1 as int - 1 < keys.len() && keys[tab@[a].1 as int - 1] == tab@[a].0
                    && region_spec(mix_spec(tab@[a].0), rbits) == r as int by {
                    if a != i as int {
                        assert(tab@[a] == before[a]);
                    }
                }
                assert forall|a: int, b: int| 0 <= a < tab@.len() && 0 <= b < tab@.len() && a != b
                    && #[trigger] tab@[a].1 != 0 && #[trigger] tab@[b].1 != 0 implies tab@[a].1 != tab@[b].1 by {
                    if a != i as int && b != i as int {
                        assert(before[a].1 != before[b].1);
                    } else if a == i as int {
                        assert(before[b].1 <= last);
                    } else {
                        assert(before[a].1 <= last);
                    }
                }
                assert forall|a: int| 0 <= a < tab@.len() implies #[trigger] tab@[a].1 <= row1 by {
                    if a != i as int {
                        assert(tab@[a] == before[a]);
                    }
                }
            }
            last = row1;
            q = q + 1;
        }
        t = t + 1;
    }
    Some(tab)
}

/// Stage A as a task: supplier rows `[lo, hi)`.
pub struct ScatterTask {
    pub keys: &'static [i64],
    pub lo: usize,
    pub hi: usize,
    pub rbits: u32,
}

impl WorkerTask for ScatterTask {
    type Output = Vec<Vec<(i64, u32)>>;

    open spec fn pre(&self) -> bool {
        self.keys@.len() < 0x1_0000_0000 && self.lo <= self.hi <= self.keys@.len() && self.rbits <= 16
    }

    open spec fn post(&self, out: Vec<Vec<(i64, u32)>>) -> bool {
        &&& out@.len() == pow2(self.rbits as nat)
        &&& forall|r: int| 0 <= r < out@.len() ==> scatter_ok((#[trigger] out@[r])@, r, self.rbits, self.keys@)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: Vec<Vec<(i64, u32)>>) {
        scatter(self.keys, self.lo, self.hi, self.rbits)
    }
}

/// Stage B as a task: region `r`.
pub struct RegionTask {
    pub parts: std::sync::Arc<Vec<Vec<Vec<(i64, u32)>>>>,
    pub r: usize,
    pub rbits: u32,
    pub lbits: u32,
    pub keys: Ghost<Seq<i64>>,
}

/// The scattered lists: every list `t` has a list per region, each `scatter_ok`.
pub open spec fn parts_scattered(parts: Seq<Vec<Vec<(i64, u32)>>>, nr: int, rbits: u32, keys: Seq<i64>) -> bool {
    &&& forall|t: int| 0 <= t < parts.len() ==> (#[trigger] parts[t])@.len() == nr
    &&& forall|t: int, r: int| 0 <= t < parts.len() && 0 <= r < nr ==> scatter_ok((#[trigger] parts[t]@[r])@, r, rbits, keys)
}

impl WorkerTask for RegionTask {
    type Output = Option<Vec<(i64, u32)>>;

    open spec fn pre(&self) -> bool {
        &&& 4 <= self.lbits <= 30
        &&& parts_scattered(self.parts@, pow2(self.rbits as nat), self.rbits, self.keys@)
        &&& self.r < pow2(self.rbits as nat)
    }

    open spec fn post(&self, out: Option<Vec<(i64, u32)>>) -> bool {
        out matches Some(tb) ==> tb@.len() == pow2(self.lbits as nat) && region_ok(tb@, self.r as int, self.rbits, self.keys@)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.r as u64, self.r as u64)
    }

    fn run(self) -> (out: Option<Vec<(i64, u32)>>) {
        build_region(&self.parts, self.r, self.rbits, self.lbits, self.keys)
    }
}

/// The supplier rows `[t * (ns / nt), ..)` of scatter task `t` of `nt` (the last ends at `ns`).
pub fn task_rows(t: usize, nt: usize, ns: usize) -> (r: (usize, usize))
    requires 1 <= nt, t < nt,
    ensures r.0 <= r.1 <= ns,
{
    let q = ns / nt;
    proof {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(ns as int, nt as int);
        vstd::arithmetic::div_mod::lemma_mod_bound(ns as int, nt as int);
        vstd::arithmetic::div_mod::lemma_div_pos_is_pos(ns as int, nt as int);
        assert(q * t <= q * (t + 1)) by (nonlinear_arith) requires q >= 0, t >= 0;
        assert(q * (t + 1) <= q * nt) by (nonlinear_arith) requires q >= 0, t + 1 <= nt;
        assert(q * nt <= ns) by (nonlinear_arith) requires ns == nt * q + ns % nt, ns % nt >= 0;
    }
    let lo = q * t;
    let hi = if t + 1 == nt { ns } else { q * (t + 1) };
    (lo, hi)
}

/// Stage A over all supplier rows: `nt` scatter tasks (parallel when `par`).
pub fn scatter_all(keys: &'static [i64], ns: usize, nt: usize, rbits: u32, par: bool, dispatch: &mut Dispatch)
    -> (parts: Option<Vec<Vec<Vec<(i64, u32)>>>>)
    requires keys@.len() == ns, ns < 0x1_0000_0000, 1 <= nt <= MAX_WORKERS, rbits <= 10,
    ensures parts matches Some(p) ==> parts_scattered(p@, pow2(rbits as nat), rbits, keys@),
{
    if !par {
        let mut o: Vec<Vec<Vec<(i64, u32)>>> = Vec::new();
        o.push(scatter(keys, 0, ns, rbits));
        proof {
            assert forall|t: int, r: int| 0 <= t < o@.len() && 0 <= r < pow2(rbits as nat) implies
                scatter_ok((#[trigger] o@[t]@[r])@, r, rbits, keys@) by {
                assert(t == 0);
            }
        }
        return Some(o);
    }
    let mut tasks: Vec<ScatterTask> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            1 <= nt <= MAX_WORKERS, t <= nt, tasks@.len() == t, rbits <= 10, keys@.len() == ns, ns < 0x1_0000_0000,
            forall|u: int| 0 <= u < t ==> (#[trigger] tasks@[u]).pre() && tasks@[u].keys == keys && tasks@[u].rbits == rbits,
        decreases nt - t,
    {
        let (lo, hi) = task_rows(t, nt, ns);
        tasks.push(ScatterTask { keys, lo, hi, rbits });
        t = t + 1;
    }
    let ghost tv = tasks@;
    let parts = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => return None,
    };
    proof {
        assert forall|t: int| 0 <= t < parts@.len() implies (#[trigger] parts@[t])@.len() == pow2(rbits as nat) by {
            assert(tv[t].post(parts@[t]));
        }
        assert forall|t: int, r: int| 0 <= t < parts@.len() && 0 <= r < pow2(rbits as nat) implies
            scatter_ok((#[trigger] parts@[t]@[r])@, r, rbits, keys@) by {
            assert(tv[t].post(parts@[t]));
        }
    }
    Some(parts)
}

/// The `Hash` map: scatter by region, then build the regions (in parallel with `workers >= 2` and at least
/// `PAR_BUILD_KEYS` keys); `None` if the regions need more than `2^31` cells in all, a task round fails, or a region
/// cannot be built (never, by construction).
pub fn build_hash(keys: &'static [i64], ns: usize, workers: usize, dispatch: &mut Dispatch, Ghost(gk): Ghost<Seq<i64>>)
    -> (m: Option<KeyMap>)
    requires keys@ == gk, keys@.len() == ns, ns < 0x1_0000_0000, keys_unique(gk), 1 <= workers <= MAX_WORKERS,
    ensures m matches Some(mm) ==> map_wf(mm, gk),
{
    let par = workers >= 2 && ns >= PAR_BUILD_KEYS;
    // regions: about REGION_KEYS keys each, at least 2 per worker when parallel, at most 2^10
    let mut rbits: u32 = 0;
    while rbits < 10 && ((ns >> rbits) > REGION_KEYS || (par && (1usize << rbits) < 2 * workers))
        invariant rbits <= 10, workers <= MAX_WORKERS,
        decreases 10 - rbits,
    {
        rbits = rbits + 1;
    }
    let nr = pow2_exec(rbits);
    proof {
        vstd::arithmetic::power2::lemma_pow2_pos(rbits as nat);
        assert(pow2(rbits as nat) <= 1024) by {
            if rbits < 10 {
                vstd::arithmetic::power2::lemma_pow2_strictly_increases(rbits as nat, 10);
            }
            vstd::arithmetic::power2::lemma2_to64();
        }
    }
    let nt = if par { workers } else { 1 };
    let parts = match scatter_all(keys, ns, nt, rbits, par, dispatch) {
        Some(p) => p,
        None => return None,
    };
    // cells per region: a power of two >= 2 * the largest region's keys; one region when the keys collide
    let mut largest: u64 = 0;
    let mut r: usize = 0;
    while r < nr
        invariant parts_scattered(parts@, nr as int, rbits, gk), largest <= 0x1_0000_0000, nr as int == pow2(rbits as nat),
        decreases nr - r,
    {
        let mut cnt: u64 = 0;
        let mut t: usize = 0;
        while t < parts.len()
            invariant parts_scattered(parts@, nr as int, rbits, gk), r < nr, cnt <= 0x1_0000_0000, nr as int == pow2(rbits as nat),
            decreases parts.len() - t,
        {
            let len = parts[t][r].len() as u64;
            cnt = if len <= 0x1_0000_0000 - cnt { cnt + len } else { 0x1_0000_0000 };
            t = t + 1;
        }
        if cnt > largest {
            largest = cnt;
        }
        r = r + 1;
    }
    if rbits > 0 && largest > (REGION_SKEW as u64) * ((ns / nr) as u64 + 1) {
        return build_hash_one(keys, ns, Ghost(gk));
    }
    let mut lbits: u32 = 4;
    while lbits < 30 && (1u64 << lbits as u64) < 2 * largest
        invariant 4 <= lbits <= 30, largest <= 0x1_0000_0000,
        decreases 30 - lbits,
    {
        lbits = lbits + 1;
    }
    if rbits + lbits > 31 {
        return None;
    }
    let shared = std::sync::Arc::new(parts);
    let mut regions: Vec<Vec<(i64, u32)>> = Vec::new();
    if par {
        let mut rtasks: Vec<RegionTask> = Vec::new();
        let mut r: usize = 0;
        while r < nr
            invariant
                r <= nr, nr as int == pow2(rbits as nat), 4 <= lbits <= 30, rtasks@.len() == r,
                parts_scattered(shared@, nr as int, rbits, gk),
                forall|u: int| 0 <= u < r ==> (#[trigger] rtasks@[u]).pre() && rtasks@[u].r == u
                    && rtasks@[u].rbits == rbits && rtasks@[u].lbits == lbits && rtasks@[u].keys@ == gk,
            decreases nr - r,
        {
            rtasks.push(RegionTask { parts: shared.clone(), r, rbits, lbits, keys: Ghost(gk) });
            r = r + 1;
        }
        let ghost rv = rtasks@;
        let outs = match fork_join(dispatch, rtasks) {
            Ok(o) => o,
            Err(_) => return None,
        };
        let mut outs = outs;
        let ghost o0 = outs@;
        let mut r: usize = 0;
        while r < nr
            invariant
                r <= nr, nr as int == pow2(rbits as nat), rv.len() == nr, o0.len() == nr,
                outs@ == o0.subrange(r as int, nr as int),
                forall|u: int| 0 <= u < nr ==> rv[u].post(#[trigger] o0[u]) && rv[u].r == u
                    && rv[u].rbits == rbits && rv[u].lbits == lbits && rv[u].keys@ == gk,
                regions@.len() == r,
                forall|u: int| 0 <= u < r ==> (#[trigger] regions@[u])@.len() == pow2(lbits as nat)
                    && region_ok(regions@[u]@, u, rbits, gk),
            decreases nr - r,
        {
            let o = outs.remove(0);
            proof {
                assert(o == o0[r as int]);
                assert(rv[r as int].post(o0[r as int]));
            }
            match o {
                Some(tb) => regions.push(tb),
                None => return None,
            }
            proof {
                assert(outs@ =~= o0.subrange(r + 1, nr as int));
            }
            r = r + 1;
        }
    } else {
        let mut r: usize = 0;
        while r < nr
            invariant
                r <= nr, nr as int == pow2(rbits as nat), 4 <= lbits <= 30,
                parts_scattered(shared@, nr as int, rbits, gk),
                regions@.len() == r,
                forall|u: int| 0 <= u < r ==> (#[trigger] regions@[u])@.len() == pow2(lbits as nat)
                    && region_ok(regions@[u]@, u, rbits, gk),
            decreases nr - r,
        {
            match build_region(&shared, r, rbits, lbits, Ghost(gk)) {
                Some(tb) => regions.push(tb),
                None => return None,
            }
            r = r + 1;
        }
    }
    proof {
        vstd::arithmetic::power2::lemma_pow2_adds(rbits as nat, lbits as nat);
        vstd::arithmetic::power2::lemma_pow2_strictly_increases((rbits + lbits) as nat, 32);
        vstd::arithmetic::power2::lemma2_to64();
    }
    Some(KeyMap::Hash { rbits, lbits, regions })
}

/// The `Hash` map in one region (keys that collide under `mix`).
pub fn build_hash_one(keys: &'static [i64], ns: usize, Ghost(gk): Ghost<Seq<i64>>) -> (m: Option<KeyMap>)
    requires keys@ == gk, keys@.len() == ns, ns < 0x1_0000_0000, keys_unique(gk),
    ensures m matches Some(mm) ==> map_wf(mm, gk),
{
    let mut lbits: u32 = 4;
    while lbits < 30 && (1u64 << lbits as u64) < 2 * ns as u64
        invariant 4 <= lbits <= 30, ns < 0x1_0000_0000,
        decreases 30 - lbits,
    {
        lbits = lbits + 1;
    }
    let mut parts: Vec<Vec<Vec<(i64, u32)>>> = Vec::new();
    parts.push(scatter(keys, 0, ns, 0));
    proof {
        vstd::arithmetic::power2::lemma2_to64();
        assert(parts_scattered(parts@, pow2(0), 0, gk)) by {
            assert forall|t: int, r: int| 0 <= t < parts@.len() && 0 <= r < pow2(0) implies
                scatter_ok((#[trigger] parts@[t]@[r])@, r, 0, gk) by {
                assert(t == 0);
            }
        }
    }
    let tab = match build_region(&parts, 0, 0, lbits, Ghost(gk)) {
        Some(tb) => tb,
        None => return None,
    };
    let mut regions: Vec<Vec<(i64, u32)>> = Vec::new();
    regions.push(tab);
    proof {
        vstd::arithmetic::power2::lemma_pow2_adds(0, lbits as nat);
        vstd::arithmetic::power2::lemma_pow2_strictly_increases(lbits as nat, 32);
        assert forall|r: int| 0 <= r < regions@.len() implies (#[trigger] regions@[r])@.len() == pow2(lbits as nat)
            && region_ok(regions@[r]@, r, 0, gk) by {
            assert(r == 0);
        }
    }
    Some(KeyMap::Hash { rbits: 0, lbits, regions })
}

/// One pass over the keys: the smallest and the largest.
pub fn key_range(keys: &[i64], ns: usize) -> (r: (i64, i64))
    requires keys@.len() == ns, ns >= 1,
    ensures r.0 <= r.1, forall|i: int| 0 <= i < ns ==> r.0 <= #[trigger] keys@[i] <= r.1,
    no_unwind
{
    let mut lo = keys[0];
    let mut hi = keys[0];
    let mut i: usize = 0;
    while i < ns
        invariant
            keys@.len() == ns,
            i <= ns,
            lo <= hi,
            forall|r: int| 0 <= r < i ==> lo <= #[trigger] keys@[r] <= hi,
        decreases ns - i,
    {
        let x = keys[i];
        if x < lo {
            lo = x;
        }
        if x > hi {
            hi = x;
        }
        i = i + 1;
    }
    (lo, hi)
}

/// The position segment of slots `[a, a + 2^sbits)` of the span from `lo`: every key in it, at `key - lo - a`.
pub fn build_seg(keys: &[i64], ns: usize, lo: i64, a: usize, sbits: u32) -> (seg: Vec<u32>)
    requires keys@.len() == ns, ns < 0x1_0000_0000, sbits <= 30,
    ensures seg@.len() == pow2(sbits as nat), seg_ok(seg@, a as int, lo as int, keys@),
{
    let len = pow2_exec(sbits);
    let mut seg: Vec<u32> = Vec::with_capacity(len);
    let mut z: usize = 0;
    while z < len
        invariant z <= len, seg@.len() == z, forall|h: int| 0 <= h < z ==> #[trigger] seg@[h] == 0u32,
        decreases len - z,
    {
        seg.push(0u32);
        z = z + 1;
    }
    let mut i: usize = 0;
    while i < ns
        invariant
            keys@.len() == ns,
            ns < 0x1_0000_0000,
            i <= ns,
            seg@.len() == len,
            len as int == pow2(sbits as nat),
            seg_ok(seg@, a as int, lo as int, keys@),
        decreases ns - i,
    {
        let d = keys[i] as i128 - lo as i128 - a as i128;
        if 0 <= d && d < len as i128 {
            seg.set(d as usize, (i + 1) as u32);
        }
        i = i + 1;
    }
    seg
}

/// One `Direct` segment build as a task.
pub struct SegTask {
    pub keys: &'static [i64],
    pub ns: usize,
    pub lo: i64,
    pub a: usize,
    pub sbits: u32,
}

impl WorkerTask for SegTask {
    type Output = Vec<u32>;

    open spec fn pre(&self) -> bool {
        self.keys@.len() == self.ns && self.ns < 0x1_0000_0000 && self.sbits <= 30
    }

    open spec fn post(&self, out: Vec<u32>) -> bool {
        out@.len() == pow2(self.sbits as nat) && seg_ok(out@, self.a as int, self.lo as int, self.keys@)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (0, self.ns as u64)
    }

    fn run(self) -> (out: Vec<u32>) {
        build_seg(self.keys, self.ns, self.lo, self.a, self.sbits)
    }
}

/// The `Direct` segments: `nseg` segments of `2^sbits` cells, segment `g` from slot `g * 2^sbits`.
pub open spec fn segs_ok(segs: Seq<Vec<u32>>, nseg: int, sbits: u32, lo: int, keys: Seq<i64>) -> bool {
    &&& segs.len() == nseg
    &&& forall|g: int| 0 <= g < nseg ==> (#[trigger] segs[g])@.len() == pow2(sbits as nat)
        && seg_ok(segs[g]@, g * pow2(sbits as nat), lo, keys)
}

/// The `nseg` position segments of `2^sbits` cells (`width`), by parallel tasks when `par`.
pub fn direct_segs(keys: &'static [i64], ns: usize, lo: i64, sbits: u32, width: usize, nseg: usize, par: bool,
    dispatch: &mut Dispatch) -> (segs: Option<Vec<Vec<u32>>>)
    requires
        keys@.len() == ns, ns < 0x1_0000_0000, sbits <= 30, width as int == pow2(sbits as nat),
        (nseg - 1) * width <= 0x8000_0000, nseg >= 1,
    ensures segs matches Some(sg) ==> segs_ok(sg@, nseg as int, sbits, lo as int, keys@),
{
    let mut tasks: Vec<SegTask> = Vec::new();
    let mut g: usize = 0;
    while g < nseg
        invariant
            keys@.len() == ns, ns < 0x1_0000_0000, sbits <= 30, width as int == pow2(sbits as nat),
            (nseg - 1) * width <= 0x8000_0000, g <= nseg, tasks@.len() == g,
            forall|u: int| 0 <= u < g ==> (#[trigger] tasks@[u]).pre() && tasks@[u].a == u * width
                && tasks@[u].sbits == sbits && tasks@[u].lo == lo && tasks@[u].keys == keys,
        decreases nseg - g,
    {
        proof {
            assert(g * width <= (nseg - 1) * width) by (nonlinear_arith) requires g <= nseg - 1, width >= 0;
        }
        tasks.push(SegTask { keys, ns, lo, a: g * width, sbits });
        g = g + 1;
    }
    let ghost tv = tasks@;
    if par {
        let segs = match fork_join(dispatch, tasks) {
            Ok(o) => o,
            Err(_) => return None,
        };
        proof {
            assert forall|g: int| 0 <= g < nseg implies (#[trigger] segs@[g])@.len() == pow2(sbits as nat)
                && seg_ok(segs@[g]@, g * pow2(sbits as nat), lo as int, keys@) by {
                assert(tv[g].post(segs@[g]));
            }
        }
        Some(segs)
    } else {
        let mut segs: Vec<Vec<u32>> = Vec::new();
        let mut g: usize = 0;
        while g < nseg
            invariant
                keys@.len() == ns, ns < 0x1_0000_0000, sbits <= 30, width as int == pow2(sbits as nat),
                (nseg - 1) * width <= 0x8000_0000, g <= nseg, segs@.len() == g,
                forall|u: int| 0 <= u < g ==> (#[trigger] segs@[u])@.len() == pow2(sbits as nat)
                    && seg_ok(segs@[u]@, u * pow2(sbits as nat), lo as int, keys@),
            decreases nseg - g,
        {
            proof {
                assert(g * width <= (nseg - 1) * width) by (nonlinear_arith) requires g <= nseg - 1, width >= 0;
            }
            segs.push(build_seg(keys, ns, lo, g * width, sbits));
            g = g + 1;
        }
        Some(segs)
    }
}

/// The `Direct` map over the span `[lo, lo + span)` (every key lies there): about one segment per worker, built
/// in parallel with `workers >= 2` and many keys.
pub fn build_direct(keys: &'static [i64], ns: usize, lo: i64, span: usize, workers: usize, dispatch: &mut Dispatch,
    Ghost(gk): Ghost<Seq<i64>>) -> (m: Option<KeyMap>)
    requires keys@ == gk, keys@.len() == ns, ns < 0x1_0000_0000, keys_unique(gk), 1 <= workers <= MAX_WORKERS,
        1 <= span < 0x8000_0000,
    ensures m matches Some(mm) ==> map_wf(mm, gk),
{
    let par = workers >= 2 && ns >= PAR_BUILD_KEYS;
    let pieces: usize = if par { workers } else { 1 };
    let mut sbits: u32 = 10;
    while sbits < 30 && (span >> sbits) >= pieces
        invariant 10 <= sbits <= 30,
        decreases 30 - sbits,
    {
        sbits = sbits + 1;
    }
    let width = pow2_exec(sbits);
    let q = shr_u(span, sbits);
    let nseg = q + 1;
    proof {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(span as int, width as int);
        vstd::arithmetic::div_mod::lemma_mod_bound(span as int, width as int);
        assert(q * width <= span) by (nonlinear_arith) requires span == width * q + span % width, span % width >= 0;
        assert(nseg * width > span) by (nonlinear_arith) requires span == width * q + span % width, span % width < width, nseg == q + 1;
    }
    let segs = match direct_segs(keys, ns, lo, sbits, width, nseg, par, dispatch) {
        Some(sg) => sg,
        None => return None,
    };
    proof {
        assert(segs@.len() * pow2(sbits as nat) >= span);
    }
    Some(KeyMap::Direct { lo, span, sbits, segs })
}

/// The map of the keys `keys` (`ns` rows): `Ident` when they are dense in row order, else `Direct` when they span
/// few values, else `Hash`.
pub fn build_map(keys: &'static [i64], ns: usize, try_dense: bool, workers: usize, dispatch: &mut Dispatch,
    Ghost(gk): Ghost<Seq<i64>>) -> (m: Option<KeyMap>)
    requires keys@ == gk, keys@.len() == ns, ns < 0x1_0000_0000, keys_unique(gk), 1 <= workers <= MAX_WORKERS,
    ensures m matches Some(mm) ==> map_wf(mm, gk),
{
    if ns == 0 || (try_dense && keys_dense(keys, ns)) {
        let base = if ns == 0 { 0 } else { keys[0] };
        return Some(KeyMap::Ident { base, ns });
    }
    let (lo, hi) = key_range(keys, ns);
    let span = hi as i128 - lo as i128 + 1;

    let lim: u64 = DIRECT_SPAN_FACTOR * (ns as u64) + DIRECT_SPAN_EXTRA;
    if span <= lim as i128 && span < 0x8000_0000 {
        return build_direct(keys, ns, lo, span as usize, workers, dispatch, Ghost(gk));
    }
    build_hash(keys, ns, workers, dispatch, Ghost(gk))
}

} // verus!
