//! A map from `i64` keys to `u32` codes: it answers `f(k)` for every key `k`, where `f(k) != ABSENT` exactly for the
//! listed keys (`map_means`), for any key values and any order in which the keys were listed (`codemap_build`).
//! Each key has an index: `key - base` when the listed keys span a bounded range (direct), else the top `ibits` bits
//! of a 64-bit mix of the key (hashed). Indexes are cut into groups of `2^gshift` (group `idx >> gshift`, local
//! index `idx & (2^gshift - 1)`), each built by one task. A group holds a bitmap of the local indexes of its listed
//! keys (the filter; exact for direct indexes) and a store of their codes:
//! - direct, dense: `code + 1` per local index (bytes when every code is below 255);
//! - direct, sparse: the codes in index order (`codes[rank] = code + 1`, `rank_spec` the number of set bits before
//!   the index, from the rank `dir` of every 512-index superblock); a lookup follows the key order, so sorted probes
//!   read the structure sequentially;
//! - hashed: a linear-probing table (`keys`, `codes` holding `code + 1`, `0` an empty slot; home slot
//!   `mix(key) & (2^tbits - 1)`; slots past the home slots absorb the overflow, so a probe never wraps).
use vstd::prelude::*;
use crate::agent::common::bitmap::*;

verus! {


/// The answer for a key that is not listed.
pub const ABSENT: u32 = 0xFFFF_FFFF;

/// The index layout of a map (see the module comment).
#[derive(Clone, Copy)]
pub struct MapShape {
    pub direct: bool,
    /// Direct: the smallest listed key and the number of indexes (`key - base < span`).
    pub base: i64,
    pub span: u64,
    /// Hashed: index bits.
    pub ibits: u64,
    /// Indexes per group: `2^gshift`.
    pub gshift: u64,
    pub ngroups: usize,
    /// Direct only: codes stored per local index (`dense`), as bytes (`narrow`).
    pub dense: bool,
    pub narrow: bool,
}

/// One group: the filter bitmap of its local indexes and its code store.
pub struct MapGroup {
    pub bits: Vec<u64>,
    pub dir: Vec<u64>,
    pub codes: Vec<u32>,
    pub codes8: Vec<u8>,
    pub keys: Vec<i64>,
    pub tbits: u64,
}

pub struct CodeMap {
    pub shape: MapShape,
    pub groups: Vec<MapGroup>,
}

// ------------------------------------------------------------------------------------------ specification

/// Key `k` is listed.
pub open spec fn listed(f: spec_fn(i64) -> u32, k: i64) -> bool {
    f(k) != ABSENT
}

pub open spec fn mix_spec(k: i64) -> u64 {
    let x0 = k as u64;
    let x1 = x0 ^ (x0 >> 33u64);
    let x2 = x1.wrapping_mul(0xff51afd7ed558ccdu64);
    let x3 = x2 ^ (x2 >> 33u64);
    let x4 = x3.wrapping_mul(0xc4ceb9fe1a85ec53u64);
    x4 ^ (x4 >> 33u64)
}

/// Whether key `k` has an index, and the index.
pub open spec fn index_spec(s: MapShape, k: i64) -> (bool, u64) {
    if s.direct {
        if k >= s.base && (k as int - s.base as int) < s.span as int { (true, (k as int - s.base as int) as u64) } else { (false, 0) }
    } else {
        (true, mix_spec(k) >> ((64 - s.ibits) as u64))
    }
}

/// The mask of a local index.
pub open spec fn lmask(s: MapShape) -> u64 {
    ((((1u64 << s.gshift) - 1) as u64) as u64) as u64
}

/// The group and the local index of key `k`.
pub open spec fn gof(s: MapShape, k: i64) -> int {
    (index_spec(s, k).1 >> s.gshift) as int
}

pub open spec fn loc(s: MapShape, k: i64) -> int {
    (index_spec(s, k).1 & lmask(s)) as int
}

/// Local indexes per group.
pub open spec fn gsize(s: MapShape) -> int {
    (1u64 << s.gshift) as int
}

/// The shape is well formed: every indexed key's group exists.
pub open spec fn shape_ok(s: MapShape) -> bool {
    &&& 9 <= s.gshift <= 31
    &&& 1 <= s.ngroups
    &&& !s.direct ==> 1 <= s.ibits <= 63
    &&& s.narrow ==> s.dense
    &&& s.dense ==> s.direct
    &&& forall|k: i64| #[trigger] index_spec(s, k).0 ==> gof(s, k) < s.ngroups
}

/// The SWAR population count (as computed by `popcount`).
pub open spec fn popcount_spec(x: u64) -> u64 {
    let x1 = x.wrapping_sub((x >> 1u64) & 0x5555_5555_5555_5555u64);
    let x2 = (x1 & 0x3333_3333_3333_3333u64).wrapping_add((x1 >> 2u64) & 0x3333_3333_3333_3333u64);
    let x3 = x2.wrapping_add(x2 >> 4u64) & 0x0f0f_0f0f_0f0f_0f0fu64;
    x3.wrapping_mul(0x0101_0101_0101_0101u64) >> 56u64
}

/// The running sum of the population counts of `bits[from..to)`, from `acc`.
pub open spec fn pc_sum(bits: Seq<u64>, from: int, to: int, acc: u64) -> u64
    decreases to - from,
{
    if to <= from { acc } else { pc_sum(bits, from + 1, to, acc.wrapping_add(popcount_spec(bits[from]))) }
}

/// The store position of local index `l` in a sparse direct group (as computed by `rank_in`): the superblock's
/// rank plus the set bits before `l` in its superblock. Nothing depends on what it counts: the build checks that
/// every position it uses holds one code.
pub open spec fn rank_spec(bits: Seq<u64>, dir: Seq<u64>, l: int) -> int {
    let w = l / 64;
    let sb = w / 8;
    if sb < dir.len() && w < bits.len() {
        pc_sum(bits, sb * 8, w, dir[sb]).wrapping_add(popcount_spec(bits[w] & (((1u64 << ((l % 64) as u64)) - 1) as u64))) as usize as int
    } else {
        0
    }
}

/// The home slot of key `k` in the table of group `g`.
pub open spec fn home(g: MapGroup, k: i64) -> int {
    (mix_spec(k) & ((((1u64 << g.tbits) - 1) as u64) as u64)) as int
}

pub open spec fn occupied(g: MapGroup, slot: int) -> bool {
    g.codes@[slot] != 0
}

/// The linear-probing table of a hashed group: every occupied slot holds a listed key with its code plus one, and
/// is reached from its key's home slot through occupied slots; every listed key of the group occupies a slot.
#[verifier::opaque]
pub open spec fn table_ok(s: MapShape, g: MapGroup, gi: int, f: spec_fn(i64) -> u32) -> bool {
    &&& g.keys@.len() >= g.codes@.len()
    &&& g.tbits < 63
    &&& forall|slot: int| 0 <= slot < g.codes@.len() && #[trigger] occupied(g, slot) ==> {
        &&& listed(f, g.keys@[slot])
        &&& g.codes@[slot] as int == f(g.keys@[slot]) as int + 1
        &&& home(g, g.keys@[slot]) <= slot
        &&& forall|t: int| home(g, g.keys@[slot]) <= t < slot ==> occupied(g, t)
    }
    &&& forall|k: i64| listed(f, k) && gof(s, k) == gi ==>
        exists|slot: int| 0 <= slot < g.codes@.len() && #[trigger] occupied(g, slot) && g.keys@[slot] == k
}

/// Group `gi` of a map with shape `s` answers `f` (opaque; its facts come from the `lemma_group_*` lemmas).
#[verifier::opaque]
pub open spec fn group_ok(s: MapShape, g: MapGroup, gi: int, f: spec_fn(i64) -> u32) -> bool {
    &&& g.bits@.len() * 64 >= gsize(s)
    &&& forall|k: i64| listed(f, k) && #[trigger] gof(s, k) == gi ==> bit_at(g.bits@, loc(s, k))
    &&& s.direct ==> forall|l: int| 0 <= l < gsize(s) && #[trigger] bit_at(g.bits@, l) ==>
        exists|k: i64| listed(f, k) && gof(s, k) == gi && loc(s, k) == l
    &&& s.narrow ==> g.codes8@.len() >= gsize(s) && forall|k: i64| listed(f, k) && #[trigger] gof(s, k) == gi ==>
        g.codes8@[loc(s, k)] as int == f(k) as int + 1
    &&& s.dense && !s.narrow ==> g.codes@.len() >= gsize(s) && forall|k: i64| listed(f, k) && #[trigger] gof(s, k) == gi ==>
        g.codes@[loc(s, k)] as int == f(k) as int + 1
    &&& s.direct && !s.dense ==> forall|k: i64| listed(f, k) && #[trigger] gof(s, k) == gi ==>
        0 <= rank_spec(g.bits@, g.dir@, loc(s, k)) < g.codes@.len()
        && g.codes@[rank_spec(g.bits@, g.dir@, loc(s, k))] as int == f(k) as int + 1
    &&& !s.direct ==> table_ok(s, g, gi, f)
}

/// `m` answers `f(k)` for every key `k`.
pub open spec fn map_means(m: CodeMap, f: spec_fn(i64) -> u32) -> bool {
    &&& shape_ok(m.shape)
    &&& m.groups@.len() == m.shape.ngroups
    &&& forall|k: i64| listed(f, k) ==> #[trigger] index_spec(m.shape, k).0
    &&& forall|k: i64| #[trigger] listed(f, k) ==> f(k) < ABSENT - 1
    &&& forall|gi: int| 0 <= gi < m.groups@.len() ==> group_ok(m.shape, #[trigger] m.groups@[gi], gi, f)
}

// ------------------------------------------------------------------------------------------ lemmas

/// In a direct shape, a key is determined by its group and local index.
pub proof fn lemma_direct_injective(s: MapShape, k1: i64, k2: i64)
    requires s.direct, shape_ok(s), index_spec(s, k1).0, index_spec(s, k2).0, gof(s, k1) == gof(s, k2), loc(s, k1) == loc(s, k2),
    ensures k1 == k2,
{
    let i1 = index_spec(s, k1).1;
    let i2 = index_spec(s, k2).1;
    let g = s.gshift;
    assert(i1 == i2) by (bit_vector)
        requires (i1 >> g) == (i2 >> g), (i1 & (((1u64 << g) - 1) as u64)) == (i2 & (((1u64 << g) - 1) as u64)), g < 64;
}

/// A local index lies below the group size.
pub proof fn lemma_loc_bound(s: MapShape, k: i64)
    requires shape_ok(s),
    ensures 0 <= loc(s, k) < gsize(s),
{
    let i = index_spec(s, k).1;
    let g = s.gshift;
    assert((i & (((1u64 << g) - 1) as u64)) < (1u64 << g)) by (bit_vector) requires 9 <= g <= 31;
}

/// A zero word has no set bit.
pub proof fn lemma_zero_bit(w: u64, c: u64)
    requires w == 0, c < 64,
    ensures !wbit(w, c as int),
{
    assert((w >> c) & 1u64 == 0u64) by (bit_vector) requires w == 0, c < 64;
}

/// Bits `[a, b]` (`a <= b < 64`) of `w & (!0 << a) & (!0 >> (63 - b))` are the bits of `w`.
proof fn lemma_masked(w: u64, a: u64, b: u64, c: u64)
    requires a <= b < 64, a <= c <= b,
    ensures wbit(w & (0xFFFF_FFFF_FFFF_FFFFu64 << a) & (0xFFFF_FFFF_FFFF_FFFFu64 >> ((63 - b) as u64)), c as int) == wbit(w, c as int),
{
    assert(((w & (0xFFFF_FFFF_FFFF_FFFFu64 << a) & (0xFFFF_FFFF_FFFF_FFFFu64 >> ((63 - b) as u64))) >> c) & 1u64
        == (w >> c) & 1u64) by (bit_vector) requires a <= b < 64, a <= c <= b;
}

/// The filter bit of a listed key of the group is set; the bitmap covers the group.
pub proof fn lemma_group_bits(s: MapShape, g: MapGroup, gi: int, f: spec_fn(i64) -> u32, k: i64)
    requires group_ok(s, g, gi, f),
    ensures g.bits@.len() * 64 >= gsize(s), listed(f, k) && gof(s, k) == gi ==> bit_at(g.bits@, loc(s, k)),
{
    reveal(group_ok);
}

/// In a direct group, a set filter bit belongs to the listed key with that index.
pub proof fn lemma_group_direct(s: MapShape, g: MapGroup, gi: int, f: spec_fn(i64) -> u32, k: i64)
    requires group_ok(s, g, gi, f), shape_ok(s), s.direct, index_spec(s, k).0, gof(s, k) == gi, bit_at(g.bits@, loc(s, k)),
        forall|k3: i64| listed(f, k3) ==> #[trigger] index_spec(s, k3).0,
    ensures listed(f, k),
{
    reveal(group_ok);
    lemma_loc_bound(s, k);
    let l = loc(s, k);
    let k2 = choose|k2: i64| listed(f, k2) && gof(s, k2) == gi && loc(s, k2) == l;
    lemma_direct_injective(s, k, k2);
}

/// The store facts of a group for a listed key of it.
pub proof fn lemma_group_store(s: MapShape, g: MapGroup, gi: int, f: spec_fn(i64) -> u32, k: i64)
    requires group_ok(s, g, gi, f), listed(f, k), gof(s, k) == gi,
    ensures
        s.narrow ==> g.codes8@.len() >= gsize(s) && g.codes8@[loc(s, k)] as int == f(k) as int + 1,
        s.dense && !s.narrow ==> g.codes@.len() >= gsize(s) && g.codes@[loc(s, k)] as int == f(k) as int + 1,
        s.direct && !s.dense ==> 0 <= rank_spec(g.bits@, g.dir@, loc(s, k)) < g.codes@.len()
            && g.codes@[rank_spec(g.bits@, g.dir@, loc(s, k))] as int == f(k) as int + 1,
        !s.direct ==> table_ok(s, g, gi, f),
{
    reveal(group_ok);
}

/// An occupied slot of a table: a listed key with its code plus one, reached from its home slot through occupied
/// slots.
pub proof fn lemma_table_slot(s: MapShape, g: MapGroup, gi: int, f: spec_fn(i64) -> u32, sl: int)
    requires table_ok(s, g, gi, f), 0 <= sl < g.codes@.len(), occupied(g, sl),
    ensures
        g.keys@.len() >= g.codes@.len(), listed(f, g.keys@[sl]), g.codes@[sl] as int == f(g.keys@[sl]) as int + 1,
        home(g, g.keys@[sl]) <= sl, forall|t: int| home(g, g.keys@[sl]) <= t < sl ==> occupied(g, t),
{
    reveal(table_ok);
}

/// A listed key of the group occupies a slot.
pub proof fn lemma_table_has(s: MapShape, g: MapGroup, gi: int, f: spec_fn(i64) -> u32, k: i64)
    requires table_ok(s, g, gi, f), listed(f, k), gof(s, k) == gi,
    ensures exists|sl: int| 0 <= sl < g.codes@.len() && #[trigger] occupied(g, sl) && g.keys@[sl] == k,
{
    reveal(table_ok);
}

/// The table's sizes.
pub proof fn lemma_table_sizes(s: MapShape, g: MapGroup, gi: int, f: spec_fn(i64) -> u32)
    requires table_ok(s, g, gi, f),
    ensures g.keys@.len() >= g.codes@.len(), g.tbits < 63,
{
    reveal(table_ok);
}

/// A hashed group's table.
pub proof fn lemma_group_table(s: MapShape, g: MapGroup, gi: int, f: spec_fn(i64) -> u32)
    requires group_ok(s, g, gi, f), !s.direct,
    ensures table_ok(s, g, gi, f),
{
    reveal(group_ok);
}

// ------------------------------------------------------------------------------------------ lookups

/// The 64-bit finalizer of MurmurHash3: every output bit depends on every input bit.
#[inline(always)]
pub fn mix(k: i64) -> (h: u64)
    ensures h == mix_spec(k),
    no_unwind
{
    let x0 = k as u64;
    let x1 = x0 ^ (x0 >> 33u64);
    let x2 = x1.wrapping_mul(0xff51afd7ed558ccdu64);
    let x3 = x2 ^ (x2 >> 33u64);
    let x4 = x3.wrapping_mul(0xc4ceb9fe1a85ec53u64);
    x4 ^ (x4 >> 33u64)
}

/// The number of set bits of `x` (the SWAR sum, which the compiler emits as one `popcnt`).
#[inline(always)]
pub fn popcount(x: u64) -> (c: u64)
    ensures c == popcount_spec(x),
    no_unwind
{
    let x1 = x.wrapping_sub((x >> 1u64) & 0x5555_5555_5555_5555u64);
    let x2 = (x1 & 0x3333_3333_3333_3333u64).wrapping_add((x1 >> 2u64) & 0x3333_3333_3333_3333u64);
    let x3 = x2.wrapping_add(x2 >> 4u64) & 0x0f0f_0f0f_0f0f_0f0fu64;
    x3.wrapping_mul(0x0101_0101_0101_0101u64) >> 56u64
}

/// Whether key `k` has an index, and the index.
#[inline(always)]
pub fn index_of(s: &MapShape, k: i64) -> (r: (bool, u64))
    requires shape_ok(*s),
    ensures r == index_spec(*s, k),
    no_unwind
{
    if s.direct {
        let d128 = k as i128 - s.base as i128;
        if 0 <= d128 && d128 < s.span as i128 { (true, d128 as u64) } else { (false, 0) }
    } else {
        (true, mix(k) >> (64 - s.ibits))
    }
}

/// The group and local index of an index.
#[inline(always)]
pub fn split_index(s: &MapShape, idx: u64) -> (r: (u64, u64))
    requires shape_ok(*s),
    ensures r.0 as int == (idx >> s.gshift) as int, r.1 as int == (idx & lmask(*s)) as int, (r.1 as int) < gsize(*s),
        r.1 < 0x8000_0000,
    no_unwind
{
    let g = s.gshift;
    proof { assert((1u64 << g) >= 512 && (1u64 << g) <= 0x8000_0000) by (bit_vector) requires 9 <= g <= 31; }
    let gi = idx >> g;
    let l = idx & (((1u64 << g) - 1) as u64);
    proof {
        assert(l < (1u64 << g)) by (bit_vector) requires l == idx & (((1u64 << g) - 1) as u64), 9 <= g <= 31;
    }
    (gi, l)
}

/// Whether the filter bit of key `k` is set (`false` means `k` is not listed; in a direct map, `true` means it is).
#[inline(always)]
pub fn filter_in(s: &MapShape, groups: &Vec<MapGroup>, k: i64, Ghost(m): Ghost<CodeMap>, Ghost(f): Ghost<spec_fn(i64) -> u32>) -> (hit: bool)
    requires map_means(m, f), *s == m.shape, groups@ == m.groups@,
    ensures !hit ==> !listed(f, k), s.direct ==> (hit == listed(f, k)),
    no_unwind
{
    let (ok, idx) = index_of(s, k);
    if !ok {
        return false;
    }
    let (gi, l) = split_index(s, idx);
    if gi >= groups.len() as u64 {
        return false;
    }
    let g = &groups[gi as usize];
    proof {
        assert(group_ok(m.shape, m.groups@[gi as int], gi as int, f));
        lemma_group_bits(m.shape, *g, gi as int, f, k);
    }
    let w = l / 64;
    if w >= g.bits.len() as u64 {
        return false;
    }
    let hit = ((g.bits[w as usize] >> (l % 64)) & 1u64) == 1u64;
    proof {
        assert(hit == bit_at(g.bits@, l as int));
        if s.direct && hit {
            lemma_group_direct(m.shape, *g, gi as int, f, k);
        }
    }
    hit
}

/// The filter bit of key `k` in a direct map (its shape's `base`, `span`, `gshift` and its groups), in a form that
/// keeps every field in a register in a scan loop: whether `k` is listed.
#[inline(always)]
pub fn direct_bit(base: i64, span: u64, gshift: u64, groups: &Vec<MapGroup>, k: i64, Ghost(m): Ghost<CodeMap>,
    Ghost(f): Ghost<spec_fn(i64) -> u32>) -> (hit: bool)
    requires map_means(m, f), m.shape.direct, base == m.shape.base, span == m.shape.span, gshift == m.shape.gshift,
        groups@ == m.groups@,
    ensures hit == listed(f, k),
    no_unwind
{
    let ghost s = m.shape;
    let d128 = k as i128 - base as i128;
    proof { assert(d128 as int == k as int - base as int); }
    if d128 < 0 || d128 >= span as i128 {
        proof {
            assert(!index_spec(s, k).0);
            if listed(f, k) { assert(index_spec(m.shape, k).0); }
        }
        return false;
    }
    let d = d128 as u64;
    proof { assert((1u64 << gshift) >= 512) by (bit_vector) requires 9 <= gshift <= 31; }
    let gi = d >> gshift;
    let l = d & ((1u64 << gshift) - 1);
    proof {
        assert(index_spec(s, k) == (true, d));
        assert(gi as int == gof(s, k) && l as int == loc(s, k));
    }
    if gi >= groups.len() as u64 {
        proof { assert(index_spec(s, k).0 ==> gof(s, k) < s.ngroups); }
        return false;
    }
    let w = l / 64;
    let bits = &groups[gi as usize].bits;
    proof {
        assert(group_ok(m.shape, m.groups@[gi as int], gi as int, f));
        lemma_group_bits(s, m.groups@[gi as int], gi as int, f, k);
        lemma_loc_bound(s, k);
    }
    if w >= bits.len() as u64 {
        return false;
    }
    let hit = ((bits[w as usize] >> (l % 64)) & 1u64) == 1u64;
    proof {
        assert(hit == bit_at(bits@, l as int));
        if hit {
            lemma_group_direct(s, m.groups@[gi as int], gi as int, f, k);
        }
    }
    hit
}

/// Whether a direct map certainly lists no key in `[lo, hi]`: the keys' indexes lie in one or two adjacent filter
/// words of one group, and their bits there are clear (`false` when this is not known).
#[inline(always)]
pub fn direct_range_clear(base: i64, span: u64, gshift: u64, groups: &Vec<MapGroup>, lo: i64, hi: i64, Ghost(m): Ghost<CodeMap>,
    Ghost(f): Ghost<spec_fn(i64) -> u32>) -> (clear: bool)
    requires map_means(m, f), m.shape.direct, base == m.shape.base, span == m.shape.span, gshift == m.shape.gshift,
        groups@ == m.groups@,
    ensures clear ==> forall|k: i64| lo <= k <= hi ==> !#[trigger] listed(f, k),
    no_unwind
{
    let ghost s = m.shape;
    if hi < base || lo > hi {
        proof {
            if hi < base {
                assert forall|k: i64| lo <= k <= hi implies !#[trigger] listed(f, k) by {
                    if listed(f, k) { assert(index_spec(s, k).0); }
                }
            }
        }
        return hi < base;
    }
    let lo128 = if lo < base { 0i128 } else { lo as i128 - base as i128 };
    if lo128 >= span as i128 {
        proof {
            assert forall|k: i64| lo <= k <= hi implies !#[trigger] listed(f, k) by {
                if listed(f, k) { assert(index_spec(s, k).0); }
            }
        }
        return true;
    }
    let hi128 = hi as i128 - base as i128;
    let d0 = lo128 as u64;
    let d1: u64 = if hi128 >= span as i128 { span - 1 } else { hi128 as u64 };
    proof { assert((1u64 << gshift) >= 512) by (bit_vector) requires 9 <= gshift <= 31; }
    let g0 = d0 >> gshift;
    let g1 = d1 >> gshift;
    let l0 = d0 & (((1u64 << gshift) - 1) as u64);
    let l1 = d1 & (((1u64 << gshift) - 1) as u64);
    proof {
        assert((1u64 << gshift) >= 512) by (bit_vector) requires 9 <= gshift <= 31;
    }
    if g0 != g1 || g0 >= groups.len() as u64 {
        return false;
    }
    let w0 = l0 / 64;
    let w1 = l1 / 64;
    let bits = &groups[g0 as usize].bits;
    if w1 >= bits.len() as u64 || w1 > w0 + 1 || l1 < l0 {
        return false;
    }
    let a = l0 % 64;
    let b = l1 % 64;
    let lomask: u64 = 0xFFFF_FFFF_FFFF_FFFFu64 << a;
    let himask: u64 = 0xFFFF_FFFF_FFFF_FFFFu64 >> (63 - b);
    let clear = if w0 == w1 {
        (bits[w0 as usize] & lomask & himask) == 0
    } else {
        (bits[w0 as usize] & lomask & 0xFFFF_FFFF_FFFF_FFFFu64) == 0 && (bits[w1 as usize] & 0xFFFF_FFFF_FFFF_FFFFu64 & himask) == 0
    };
    proof {
        if clear {
            assert(group_ok(m.shape, m.groups@[g0 as int], g0 as int, f));
            assert forall|k: i64| lo <= k <= hi implies !#[trigger] listed(f, k) by {
                lemma_group_bits(s, m.groups@[g0 as int], g0 as int, f, k);
                if listed(f, k) {
                    // `k`'s index lies in `[d0, d1]`, so in group `g0` at a local index in `[l0, l1]`.
                    let d = index_spec(s, k).1;
                    assert(index_spec(s, k).0);
                    assert(d0 <= d <= d1);
                    let g = gshift;
                    assert((d >> g) == g0 && l0 <= (d & (((1u64 << g) - 1) as u64)) && (d & (((1u64 << g) - 1) as u64)) <= l1) by (bit_vector)
                        requires d0 <= d <= d1, (d0 >> g) == g0, (d1 >> g) == g0,
                            l0 == (d0 & (((1u64 << g) - 1) as u64)), l1 == (d1 & (((1u64 << g) - 1) as u64)), 9 <= g <= 31;
                    let l = loc(s, k);
                    assert(gof(s, k) == g0);
                    assert(bit_at(bits@, l));
                    let w = l / 64;
                    let c = (l % 64) as u64;
                    if w0 == w1 {
                        assert(w == w0 && a <= c <= b);
                        lemma_masked(bits@[w0 as int], a, b, c);
                        lemma_zero_bit(bits@[w0 as int] & lomask & himask, c);
                    } else if w == w0 as int {
                        assert(a <= c <= 63);
                        lemma_masked(bits@[w0 as int], a, 63, c);
                        assert(0xFFFF_FFFF_FFFF_FFFFu64 >> ((63 - 63) as u64) == 0xFFFF_FFFF_FFFF_FFFFu64) by (bit_vector);
                        lemma_zero_bit(bits@[w0 as int] & lomask & 0xFFFF_FFFF_FFFF_FFFFu64, c);
                    } else {
                        assert(w == w1 as int && 0 <= c <= b);
                        lemma_masked(bits@[w1 as int], 0, b, c);
                        assert(0xFFFF_FFFF_FFFF_FFFFu64 << 0u64 == 0xFFFF_FFFF_FFFF_FFFFu64) by (bit_vector);
                        lemma_zero_bit(bits@[w1 as int] & 0xFFFF_FFFF_FFFF_FFFFu64 & himask, c);
                    }
                }
            }
        }
    }
    clear
}

/// The store position of local index `l` in group `g` (`rank_spec`).
#[inline(always)]
pub fn rank_in(g: &MapGroup, l: u64) -> (r: usize)
    ensures r as int == rank_spec(g.bits@, g.dir@, l as int),
    no_unwind
{
    let w = l / 64;
    let sb = w / 8;
    let nb = g.bits.len() as u64;
    if sb >= g.dir.len() as u64 || w >= nb {
        return 0;
    }
    let mut r = g.dir[sb as usize];
    let mut u = sb * 8;
    let ghost target = pc_sum(g.bits@, u as int, w as int, r);
    while u < w
        invariant sb * 8 <= u <= w < nb, nb == g.bits@.len(), g.bits@.len() <= usize::MAX, sb < g.dir@.len(),
            target == pc_sum(g.bits@, u as int, w as int, r),
            target == pc_sum(g.bits@, sb * 8, w as int, g.dir@[sb as int]),
        decreases w - u,
    {
        proof {
            assert(pc_sum(g.bits@, u as int, w as int, r)
                == pc_sum(g.bits@, u as int + 1, w as int, r.wrapping_add(popcount_spec(g.bits@[u as int]))));
        }
        r = r.wrapping_add(popcount(g.bits[u as usize]));
        u = u + 1;
    }
    let c = l % 64;
    proof { assert(1u64 << c >= 1) by (bit_vector) requires c < 64; }
    let below: u64 = (1u64 << c) - 1;
    let r2 = r.wrapping_add(popcount(g.bits[w as usize] & below));
    r2 as usize
}

/// Linear probing from the home slot of `k` up to its slot or the first empty slot: `f(k)`.
#[inline(always)]
pub fn probe(g: &MapGroup, k: i64, Ghost(s): Ghost<MapShape>, Ghost(gi): Ghost<int>, Ghost(f): Ghost<spec_fn(i64) -> u32>) -> (c: u32)
    requires table_ok(s, *g, gi, f), gof(s, k) == gi, forall|k2: i64| #[trigger] listed(f, k2) ==> f(k2) < ABSENT - 1,
    ensures c == f(k),
    no_unwind
{
    proof { lemma_table_sizes(s, *g, gi, f); }
    let n = g.codes.len() as u64;
    let tb = g.tbits;
    proof { assert(1u64 << tb >= 1) by (bit_vector) requires tb < 63; }
    let mask: u64 = (1u64 << tb) - 1;
    let h = mix(k) & mask;
    let mut slot = h;
    while slot < n
        invariant
            n == g.codes@.len(), n <= g.keys@.len(), g.codes@.len() <= usize::MAX, table_ok(s, *g, gi, f), gof(s, k) == gi,
            h as int == home(*g, k), h <= slot,
            forall|t: int| h <= t < slot ==> #[trigger] occupied(*g, t),
            forall|t: int| h <= t < slot ==> #[trigger] g.keys@[t] != k,
        decreases n - slot,
    {
        let v = g.codes[slot as usize];
        if v == 0 {
            proof {
                if listed(f, k) {
                    lemma_table_has(s, *g, gi, f, k);
                    let sl = choose|sl: int| 0 <= sl < n && #[trigger] occupied(*g, sl) && g.keys@[sl] == k;
                    lemma_table_slot(s, *g, gi, f, sl);
                    assert(!occupied(*g, slot as int));
                    if sl < slot { assert(g.keys@[sl] != k); }
                    if sl > slot { assert(occupied(*g, slot as int)); }
                }
            }
            return ABSENT;
        }
        let kk = g.keys[slot as usize];
        if kk == k {
            proof {
                assert(occupied(*g, slot as int));
                lemma_table_slot(s, *g, gi, f, slot as int);
            }
            return v - 1;
        }
        proof { assert(occupied(*g, slot as int) && g.keys@[slot as int] != k); }
        slot = slot + 1;
    }
    proof {
        if listed(f, k) {
            lemma_table_has(s, *g, gi, f, k);
            let sl = choose|sl: int| 0 <= sl < n && #[trigger] occupied(*g, sl) && g.keys@[sl] == k;
            lemma_table_slot(s, *g, gi, f, sl);
            assert(g.keys@[sl] != k);
        }
    }
    ABSENT
}

/// The code of key `k` (in group `gi` at local index `l`, filter bit set) from the group's store: `f(k)`.
#[inline(always)]
fn group_get(s: &MapShape, g: &MapGroup, gi: u64, l: u64, k: i64, Ghost(f): Ghost<spec_fn(i64) -> u32>) -> (c: u32)
    requires group_ok(*s, *g, gi as int, f), shape_ok(*s), index_spec(*s, k).0, gof(*s, k) == gi, loc(*s, k) == l,
        s.direct ==> listed(f, k), forall|k2: i64| #[trigger] listed(f, k2) ==> f(k2) < ABSENT - 1,
    ensures c == f(k),
    no_unwind
{
    if s.direct {
        proof { lemma_group_store(*s, *g, gi as int, f, k); lemma_loc_bound(*s, k); }
        if s.narrow {
            let v = if l < g.codes8.len() as u64 { g.codes8[l as usize] } else { 0 };
            if v == 0 { ABSENT } else { (v - 1) as u32 }
        } else if s.dense {
            let v = if l < g.codes.len() as u64 { g.codes[l as usize] } else { 0 };
            if v == 0 { ABSENT } else { v - 1 }
        } else {
            let r = rank_in(g, l);
            let v = if r < g.codes.len() { g.codes[r] } else { 0 };
            if v == 0 { ABSENT } else { v - 1 }
        }
    } else {
        proof { lemma_group_table(*s, *g, gi as int, f); }
        probe(g, k, Ghost(*s), Ghost(gi as int), Ghost(f))
    }
}

/// `f(k)`: the map's answer for key `k`.
#[inline(always)]
pub fn map_get(s: &MapShape, groups: &Vec<MapGroup>, k: i64, Ghost(m): Ghost<CodeMap>, Ghost(f): Ghost<spec_fn(i64) -> u32>) -> (c: u32)
    requires map_means(m, f), *s == m.shape, groups@ == m.groups@,
    ensures c == f(k),
    no_unwind
{
    let (ok, idx) = index_of(s, k);
    if !ok {
        return ABSENT;
    }
    let (gi, l) = split_index(s, idx);
    if gi >= groups.len() as u64 {
        return ABSENT;
    }
    let g = &groups[gi as usize];
    proof {
        assert(group_ok(m.shape, m.groups@[gi as int], gi as int, f));
        lemma_group_bits(m.shape, *g, gi as int, f, k);
    }
    let w = l / 64;
    if w >= g.bits.len() as u64 {
        return ABSENT;
    }
    if ((g.bits[w as usize] >> (l % 64)) & 1u64) != 1u64 {
        proof { assert(!bit_at(g.bits@, l as int)); }
        return ABSENT;
    }
    proof {
        assert(bit_at(g.bits@, l as int));
        if s.direct {
            lemma_group_direct(m.shape, *g, gi as int, f, k);
        }
    }
    group_get(s, g, gi, l, k, Ghost(f))
}

/// A map with no listed key.
pub fn empty_map() -> (m: CodeMap)
    ensures map_means(m, |k: i64| ABSENT),
{
    let mut groups: Vec<MapGroup> = Vec::new();
    groups.push(MapGroup { bits: vec![0u64; 8], dir: Vec::new(), codes: Vec::new(), codes8: Vec::new(), keys: Vec::new(), tbits: 0 });
    let m = CodeMap { shape: MapShape { direct: true, base: 0, span: 512, ibits: 9, gshift: 9, ngroups: 1, dense: false, narrow: false }, groups };
    proof {
        let s = m.shape;
        assert forall|k: i64| #[trigger] index_spec(s, k).0 implies gof(s, k) < s.ngroups by {
            let d = index_spec(s, k).1;
            assert(d < 512);
            assert((d >> 9u64) == 0) by (bit_vector) requires d < 512;
        }
        assert(gsize(s) == 512) by { assert((1u64 << 9u64) == 512) by (bit_vector); }
        let g = m.groups@[0];
        reveal(group_ok);
        assert forall|l: int| 0 <= l < gsize(s) && #[trigger] bit_at(g.bits@, l) implies
            exists|k: i64| listed(|k: i64| ABSENT, k) && gof(s, k) == 0 && loc(s, k) == l by {
            assert(g.bits@[l / 64] == 0);
            lemma_zero_bit(0, (l % 64) as u64);
        }
    }
    m
}

} // verus!
