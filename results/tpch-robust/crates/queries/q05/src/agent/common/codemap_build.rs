//! Building a `CodeMap` from lists of (key, code) pairs (one list per producer task, any order, any key values):
//! 1. the shape (`plan_shape`): direct indexes when the listed keys span at most `DIRECT_BITS_PER_ROW` indexes per
//!    row of the source table, else hashed indexes; codes per index when the span is at most `DENSE_PER_PAIR` per
//!    pair; one group per `GROUP_PAIRS` pairs, at most one per task;
//! 2. with several groups and at least `BUCKET_PAIRS` pairs, one task per list groups its pairs by group
//!    (`codemap_bucket`);
//! 3. one task per group (`GroupTask`; the calling thread for a single group) allocates the group's zeroed buffers
//!    (`fresh_group`), scans its slice of every grouped list (else every list, skipping whole lists whose key range
//!    lies outside the group), keeps the pairs of its group and fills the group's filter bits and code store
//!    (`add_pair`), then, for sparse direct stores, the superblock ranks and each code at its rank (`place_pair`). A
//!    store position already taken by another code, or a table without a free slot past a home slot, makes the build
//!    report failure (`None`; neither happens with the sizes chosen here).
//! The lists must list exactly the keys with `f(k) != ABSENT`, each with the code `f(k)` (`lists_ok`).
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::{Dispatch, fork_join, MAX_WORKERS, WorkerTask};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::gendb_entry::work::put;
use crate::agent::common::bitmap::*;
use crate::agent::common::codemap::*;
use crate::agent::common::zeroed::*;
use crate::agent::common::codemap_bucket::{bucketed, bucket_lists};

verus! {

/// Filter bits per row of the source table up to which indexes are direct (bitmap bytes <= 8 per row).
pub const DIRECT_BITS_PER_ROW: u64 = 64;
/// Direct maps whose indexes number at most this many per listed pair store their codes per index.
pub const DENSE_PER_PAIR: u64 = 8;
/// Hashed filter bits per listed pair (at least).
pub const HASH_BITS_PER_PAIR: u64 = 16;
/// Pairs per group (at least): smaller maps have fewer groups; one group is built by the calling thread.
pub const GROUP_PAIRS: usize = 0x1000;
/// Pairs from which a map of several groups first groups its lists (`codemap_bucket`).
pub const BUCKET_PAIRS: usize = 0x10000;

/// One producer's pairs `keys[0..n)`, `codes[0..n)`, with bounds `kmin <= key <= kmax` of its keys.
pub struct PairList {
    pub keys: Vec<i64>,
    pub codes: Vec<u32>,
    pub n: usize,
    pub kmin: i64,
    pub kmax: i64,
}

pub open spec fn list_wf(l: PairList) -> bool {
    &&& l.n <= l.keys@.len()
    &&& l.n <= l.codes@.len()
    &&& forall|i: int| 0 <= i < l.n ==> l.kmin <= #[trigger] l.keys@[i] <= l.kmax
}

/// The lists list exactly the keys `k` with `f(k) != ABSENT`, each with its code `f(k) <= cmax`.
pub open spec fn lists_ok(ls: Seq<PairList>, f: spec_fn(i64) -> u32, cmax: u32) -> bool {
    &&& cmax < ABSENT - 1
    &&& forall|t: int| 0 <= t < ls.len() ==> list_wf(#[trigger] ls[t])
    &&& forall|t: int, i: int| 0 <= t < ls.len() && 0 <= i < ls[t].n ==>
        listed(f, #[trigger] ls[t].keys@[i]) && f(ls[t].keys@[i]) == ls[t].codes@[i]
    &&& forall|k: i64| #[trigger] listed(f, k) ==> f(k) <= cmax
        && exists|t: int, i: int| 0 <= t < ls.len() && 0 <= i < ls[t].n && #[trigger] ls[t].keys@[i] == k
}

/// A pair of the lists: list `t`, position `i`.
pub open spec fn is_pair(ls: Seq<PairList>, t: int, i: int) -> bool {
    0 <= t < ls.len() && 0 <= i < ls[t].n
}

/// The pairs before position `(t, i)` of the lists, in list order.
pub open spec fn before(t2: int, i2: int, t: int, i: int) -> bool {
    t2 < t || (t2 == t && i2 < i)
}

// ------------------------------------------------------------------------------------------ the shape

/// The smallest `b <= 62` with `2^b >= x` (62 when there is none).
pub fn ceil_log2(x: u64) -> (b: u64)
    ensures b <= 62,
{
    let mut b: u64 = 0;
    while b < 62 && (1u64 << b) < x
        invariant b <= 62,
        decreases 62 - b,
    {
        b = b + 1;
    }
    b
}

/// The pair count and the key bounds of all lists.
fn list_bounds(lists: &Vec<PairList>, Ghost(f): Ghost<spec_fn(i64) -> u32>, Ghost(cmax): Ghost<u32>) -> (r: (usize, i64, i64))
    requires lists_ok(lists@, f, cmax),
    ensures forall|t: int, i: int| #[trigger] is_pair(lists@, t, i) ==> r.1 <= lists@[t].keys@[i] <= r.2,
{
    let nl = lists.len();
    let mut total: usize = 0;
    let mut kmin: i64 = i64::MAX;
    let mut kmax: i64 = i64::MIN;
    let mut t: usize = 0;
    while t < nl
        invariant
            nl == lists@.len(), t <= nl, lists_ok(lists@, f, cmax),
            forall|t2: int, i: int| #[trigger] is_pair(lists@, t2, i) && t2 < t ==> kmin <= lists@[t2].keys@[i] <= kmax,
        decreases nl - t,
    {
        let n = lists[t].n;
        let ghost (kmin0, kmax0) = (kmin, kmax);
        if n > 0 {
            if lists[t].kmin < kmin { kmin = lists[t].kmin; }
            if lists[t].kmax > kmax { kmax = lists[t].kmax; }
            total = if total <= usize::MAX - n { total + n } else { usize::MAX };
        }
        proof {
            assert(list_wf(lists@[t as int]));
            assert forall|t2: int, i: int| #[trigger] is_pair(lists@, t2, i) && t2 < t + 1 implies kmin <= lists@[t2].keys@[i] <= kmax by {
                if t2 < t {
                    assert(kmin0 <= lists@[t2].keys@[i] <= kmax0);
                } else {
                    assert(list_wf(lists@[t2]));
                }
            }
        }
        t = t + 1;
    }
    (total, kmin, kmax)
}

/// A direct shape over the keys `[kmin, kmax]` (`span <= 2^40`) with `2^pb` groups at most.
fn direct_shape(kmin: i64, kmax: i64, total: usize, pb: u64, narrow_ok: bool) -> (s: MapShape)
    requires kmin <= kmax, kmax as int - kmin as int + 1 <= 0x10_0000_0000, pb <= 20,
    ensures shape_ok(s), s.direct, forall|k: i64| kmin <= k <= kmax ==> #[trigger] index_spec(s, k).0,
        s.narrow ==> narrow_ok,
{
    let span = (kmax as i128 - kmin as i128 + 1) as u64;
    let sb0 = ceil_log2(span);
    let sb = if sb0 > 40 { 40 } else { sb0 };
    let g0 = if sb > pb + 9 { sb - pb } else { 9 };
    let gshift = if g0 > 31 { 31 } else { g0 };
    let ng = (span - 1) >> gshift;
    proof {
        assert(ng <= 0x7FF_FFFF) by (bit_vector) requires ng == ((span - 1) as u64) >> gshift, 9 <= gshift, 1 <= span <= 0x10_0000_0000u64;
    }
    let ngroups = ng as usize + 1;
    let dense = (span / DENSE_PER_PAIR) as u128 <= total as u128 + 64;
    let s = MapShape { direct: true, base: kmin, span, ibits: 0, gshift, ngroups, dense, narrow: dense && narrow_ok };
    proof {
        assert forall|k: i64| #[trigger] index_spec(s, k).0 implies gof(s, k) < s.ngroups by {
            let d = index_spec(s, k).1;
            assert((d >> gshift) <= (((span - 1) as u64) >> gshift)) by (bit_vector) requires d < span, gshift < 64;
        }
    }
    s
}

/// A hashed shape with `2^pb` groups for `total` pairs.
fn hashed_shape(total: usize, pb: u64) -> (s: MapShape)
    requires pb <= 20,
    ensures shape_ok(s), !s.direct, forall|k: i64| #[trigger] index_spec(s, k).0,
{
    let want_bits = if (total as u64) < 0x100_0000_0000u64 { HASH_BITS_PER_PAIR * total as u64 } else { 0x1000_0000_0000u64 };
    let ib0 = ceil_log2(want_bits);
    let ibits = if ib0 < pb + 9 { pb + 9 } else if ib0 > 31 { 31 } else { ib0 };
    let gshift = ibits - pb;
    proof { assert(1 <= (1u64 << pb) && (1u64 << pb) <= 0x10_0000) by (bit_vector) requires pb <= 20; }
    let s = MapShape { direct: false, base: 0, span: 0, ibits, gshift, ngroups: (1u64 << pb) as usize, dense: false, narrow: false };
    proof {
        assert forall|k: i64| #[trigger] index_spec(s, k).0 implies gof(s, k) < s.ngroups by {
            let x = mix_spec(k);
            assert(((x >> ((64 - ibits) as u64)) >> gshift) < (1u64 << pb)) by (bit_vector)
                requires gshift == ibits - pb, 9 <= ibits <= 31, pb <= 20, pb + 9 <= ibits;
        }
    }
    s
}

/// The shape of a map over `lists` (keys of a table of `nrows` rows, codes at most `cmax`) for `nt` tasks.
pub fn plan_shape(lists: &Vec<PairList>, nrows: usize, nt: usize, cmax: u32, Ghost(f): Ghost<spec_fn(i64) -> u32>) -> (s: MapShape)
    requires lists_ok(lists@, f, cmax), 1 <= nt,
    ensures shape_ok(s), forall|k: i64| #[trigger] listed(f, k) ==> index_spec(s, k).0, s.narrow ==> cmax < 255,
{
    let (total, kmin, kmax) = list_bounds(lists, Ghost(f), Ghost(cmax));
    // log2 of the group count: the largest power of two at most `nt` and at most `total / GROUP_PAIRS`
    let want = if total / GROUP_PAIRS < nt { total / GROUP_PAIRS } else { nt };
    let mut pb: u64 = 0;
    while pb < 6 && (2u64 << pb) <= want as u64
        invariant pb <= 6,
        decreases 6 - pb,
    {
        pb = pb + 1;
    }
    let rows: u64 = if nrows as u64 > total as u64 { nrows as u64 } else { total as u64 };
    let direct = kmin <= kmax && kmax as i128 - kmin as i128 + 1 <= 0x10_0000_0000i128
        && (kmax as i128 - kmin as i128 + 1) / (DIRECT_BITS_PER_ROW as i128) <= rows as i128 + 8;
    let s = if direct { direct_shape(kmin, kmax, total, pb, cmax < 255) } else { hashed_shape(total, pb) };
    proof {
        assert forall|k: i64| #[trigger] listed(f, k) implies index_spec(s, k).0 by {
            if s.direct {
                let (t, i) = choose|t: int, i: int| 0 <= t < lists@.len() && 0 <= i < lists@[t].n && #[trigger] lists@[t].keys@[i] == k;
                assert(is_pair(lists@, t, i));
            }
        }
    }
    s
}

// ------------------------------------------------------------------------------------------ pass 1

/// `table_ok` without its completeness clause.
#[verifier::opaque]
pub open spec fn table_part(g: MapGroup, f: spec_fn(i64) -> u32) -> bool {
    &&& g.keys@.len() >= g.codes@.len()
    &&& g.tbits < 63
    &&& forall|slot: int| 0 <= slot < g.codes@.len() && #[trigger] occupied(g, slot) ==> {
        &&& listed(f, g.keys@[slot])
        &&& g.codes@[slot] as int == f(g.keys@[slot]) as int + 1
        &&& home(g, g.keys@[slot]) <= slot
        &&& forall|t: int| home(g, g.keys@[slot]) <= t < slot ==> occupied(g, t)
    }
}

/// The facts of a group once the pairs before `(t, i)` are in: their filter bits are set (and every set bit of a
/// direct group belongs to a listed key of the group), and their dense or table stores hold their codes.
#[verifier::opaque]
pub open spec fn pass_ok(s: MapShape, g: MapGroup, gi: int, f: spec_fn(i64) -> u32, ls: Seq<PairList>, t: int, i: int) -> bool {
    &&& g.bits@.len() * 64 >= gsize(s)
    &&& forall|t2: int, i2: int| #[trigger] is_pair(ls, t2, i2) && before(t2, i2, t, i) && gof(s, ls[t2].keys@[i2]) == gi
        ==> bit_at(g.bits@, loc(s, ls[t2].keys@[i2]))
    &&& s.direct ==> forall|l: int| 0 <= l < gsize(s) && #[trigger] bit_at(g.bits@, l) ==>
        exists|k: i64| listed(f, k) && gof(s, k) == gi && loc(s, k) == l
    &&& s.narrow ==> g.codes8@.len() >= gsize(s) && forall|t2: int, i2: int| #[trigger] is_pair(ls, t2, i2) && before(t2, i2, t, i)
        && gof(s, ls[t2].keys@[i2]) == gi ==> g.codes8@[loc(s, ls[t2].keys@[i2])] as int == ls[t2].codes@[i2] as int + 1
    &&& s.dense && !s.narrow ==> g.codes@.len() >= gsize(s) && forall|t2: int, i2: int| #[trigger] is_pair(ls, t2, i2)
        && before(t2, i2, t, i) && gof(s, ls[t2].keys@[i2]) == gi ==> g.codes@[loc(s, ls[t2].keys@[i2])] as int == ls[t2].codes@[i2] as int + 1
    &&& s.direct && !s.dense ==> forall|j: int| 0 <= j < g.codes@.len() ==> #[trigger] g.codes@[j] == 0
    &&& !s.direct ==> table_part(g, f) && forall|t2: int, i2: int| #[trigger] is_pair(ls, t2, i2) && before(t2, i2, t, i)
        && gof(s, ls[t2].keys@[i2]) == gi ==> exists|slot: int| 0 <= slot < g.codes@.len() && occupied(g, slot) && g.keys@[slot] == ls[t2].keys@[i2]
}

/// The zeroed buffers of a group: a bitmap covering the group, and the store of its mode.
pub open spec fn group_fresh(s: MapShape, g: MapGroup) -> bool {
    &&& g.bits@.len() * 64 >= gsize(s)
    &&& forall|w: int| 0 <= w < g.bits@.len() ==> #[trigger] g.bits@[w] == 0
    &&& forall|i: int| 0 <= i < g.codes@.len() ==> #[trigger] g.codes@[i] == 0
    &&& s.narrow ==> g.codes8@.len() >= gsize(s) && forall|i: int| 0 <= i < g.codes8@.len() ==> #[trigger] g.codes8@[i] == 0
    &&& s.dense && !s.narrow ==> g.codes@.len() >= gsize(s)
    &&& !s.direct ==> g.keys@.len() >= g.codes@.len() && g.tbits < 63
}

/// A fresh group satisfies `pass_ok` before any pair.
proof fn lemma_pass_start(s: MapShape, g: MapGroup, gi: int, f: spec_fn(i64) -> u32, ls: Seq<PairList>)
    requires group_fresh(s, g),
    ensures pass_ok(s, g, gi, f, ls, 0, 0),
{
    reveal(pass_ok);
    reveal(table_part);
    assert forall|l: int| 0 <= l < gsize(s) && #[trigger] bit_at(g.bits@, l) implies
        exists|k: i64| listed(f, k) && gof(s, k) == gi && loc(s, k) == l by {
        assert(g.bits@[l / 64] == 0);
        lemma_zero_bit(0, (l % 64) as u64);
    }
    if !s.direct {
        assert forall|slot: int| 0 <= slot < g.codes@.len() implies !#[trigger] occupied(g, slot) by {}
    }
}

/// A pair of another group leaves `pass_ok` as it is; the end of a list moves on to the next.
proof fn lemma_pass_skip(s: MapShape, g: MapGroup, gi: int, f: spec_fn(i64) -> u32, ls: Seq<PairList>, t: int, i: int)
    requires pass_ok(s, g, gi, f, ls, t, i), is_pair(ls, t, i), gof(s, ls[t].keys@[i]) != gi,
    ensures pass_ok(s, g, gi, f, ls, t, i + 1),
{
    reveal(pass_ok);
}

proof fn lemma_pass_next(s: MapShape, g: MapGroup, gi: int, f: spec_fn(i64) -> u32, ls: Seq<PairList>, t: int)
    requires pass_ok(s, g, gi, f, ls, t, ls[t].n as int), 0 <= t < ls.len(),
    ensures pass_ok(s, g, gi, f, ls, t + 1, 0),
{
    reveal(pass_ok);
    assert forall|t2: int, i2: int| is_pair(ls, t2, i2) && before(t2, i2, t + 1, 0) implies before(t2, i2, t, ls[t].n as int) by {}
}

/// Whether no key in `[kmin, kmax]` with an index lies in group `gi` of a direct shape (`false` when not known):
/// a list whose keys lie in one key range then touches only the groups of that range.
fn list_outside(s: &MapShape, kmin: i64, kmax: i64, gi: u64) -> (r: bool)
    requires shape_ok(*s),
    ensures r ==> forall|k: i64| kmin <= k <= kmax && #[trigger] index_spec(*s, k).0 ==> gof(*s, k) != gi,
    no_unwind
{
    if !s.direct {
        return false;
    }
    if kmin > kmax {
        return true;
    }
    let base = s.base;
    let gs = s.gshift;
    if kmax < base {
        proof {
            assert forall|k: i64| kmin <= k <= kmax && #[trigger] index_spec(*s, k).0 implies gof(*s, k) != gi by {}
        }
        return true;
    }
    let lo: u64 = if kmin < base { 0 } else { (kmin as i128 - base as i128) as u64 };
    let hi: u64 = (kmax as i128 - base as i128) as u64;
    let glo = lo >> gs;
    let ghi = hi >> gs;
    let r = gi < glo || gi > ghi;
    proof {
        if r {
            assert forall|k: i64| kmin <= k <= kmax && #[trigger] index_spec(*s, k).0 implies gof(*s, k) != gi by {
                let d = index_spec(*s, k).1;
                assert(d as int == k as int - base as int);
                assert(lo <= d <= hi);
                assert((lo >> gs) <= (d >> gs) && (d >> gs) <= (hi >> gs)) by (bit_vector)
                    requires lo <= d, d <= hi, gs < 64;
            }
        }
    }
    r
}

/// The pairs `[i, j)` of list `t`, all of other groups, leave `pass_ok` as it is.
proof fn lemma_pass_skip_list(s: MapShape, g: MapGroup, gi: int, f: spec_fn(i64) -> u32, ls: Seq<PairList>, t: int, i: int, j: int)
    requires pass_ok(s, g, gi, f, ls, t, i), 0 <= t < ls.len(), 0 <= i <= j <= ls[t].n,
        forall|i2: int| i <= i2 < j ==> gof(s, #[trigger] ls[t].keys@[i2]) != gi,
    ensures pass_ok(s, g, gi, f, ls, t, j),
    decreases j - i,
{
    if i < j {
        lemma_pass_skip(s, g, gi, f, ls, t, i);
        lemma_pass_skip_list(s, g, gi, f, ls, t, i + 1, j);
    }
}

/// Sets filter bit `l` of group `g`.
#[inline(always)]
fn set_bit(g: &mut MapGroup, l: u64)
    requires (l / 64) < old(g).bits@.len(),
    ensures
        final(g).bits@.len() == old(g).bits@.len(), bit_at(final(g).bits@, l as int),
        forall|l2: int| 0 <= l2 < 64 * old(g).bits@.len() && l2 != l ==> #[trigger] bit_at(final(g).bits@, l2) == bit_at(old(g).bits@, l2),
        final(g).codes == old(g).codes, final(g).codes8 == old(g).codes8, final(g).keys == old(g).keys,
        final(g).dir == old(g).dir, final(g).tbits == old(g).tbits,
    no_unwind
{
    let nb = g.bits.len();
    let w = (l / 64) as usize;
    let b = l % 64;
    let word = g.bits[w];
    let ghost old_bits = g.bits@;
    put(&mut g.bits, w, word | (1u64 << b));
    proof {
        lemma_set_bit(word, b);
        assert(l as int / 64 == w as int && (l as int % 64) as u64 == b);
        assert(bit_at(g.bits@, l as int) == wbit(word | (1u64 << b), b as int));
        assert forall|l2: int| 0 <= l2 < 64 * old_bits.len() && l2 != l implies #[trigger] bit_at(g.bits@, l2) == bit_at(old_bits, l2) by {
            if l2 / 64 == w as int {
                let c = (l2 % 64) as u64;
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod(l2, 64);
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod(l as int, 64);
                assert(c != b);
                assert(wbit(word | (1u64 << b), c as int) == wbit(word, c as int));
                assert(bit_at(g.bits@, l2) == wbit(g.bits@[w as int], c as int));
                assert(bit_at(old_bits, l2) == wbit(old_bits[w as int], c as int));
            } else {
                assert(g.bits@[l2 / 64] == old_bits[l2 / 64]);
            }
        }
    }
}

/// `table_part` depends only on the keys, codes and table size of a group.
proof fn lemma_part_same(g0: MapGroup, g1: MapGroup, f: spec_fn(i64) -> u32)
    requires table_part(g0, f), g0.keys == g1.keys, g0.codes == g1.codes, g0.tbits == g1.tbits,
    ensures table_part(g1, f),
{
    reveal(table_part);
    assert forall|slot: int| 0 <= slot < g1.codes@.len() && #[trigger] occupied(g1, slot) implies {
        &&& listed(f, g1.keys@[slot])
        &&& g1.codes@[slot] as int == f(g1.keys@[slot]) as int + 1
        &&& home(g1, g1.keys@[slot]) <= slot
        &&& forall|t: int| home(g1, g1.keys@[slot]) <= t < slot ==> occupied(g1, t)
    } by {
        assert(occupied(g0, slot));
        assert forall|t: int| home(g1, g1.keys@[slot]) <= t < slot implies occupied(g1, t) by {
            assert(occupied(g0, t));
        }
    }
}

/// Writing key `k` with code `c + 1 = f(k) + 1` into the empty slot `e`, reached from `k`'s home slot through
/// occupied slots, keeps `table_part`.
proof fn lemma_part_insert(g0: MapGroup, g: MapGroup, f: spec_fn(i64) -> u32, k: i64, c: u32, e: int)
    requires
        table_part(g0, f), listed(f, k), f(k) == c, 0 <= e < g0.codes@.len(), !occupied(g0, e),
        home(g0, k) <= e, forall|t: int| home(g0, k) <= t < e ==> #[trigger] occupied(g0, t),
        g.keys@ == g0.keys@.update(e, k), g.codes@ == g0.codes@.update(e, (c + 1) as u32), g.tbits == g0.tbits,
        c < ABSENT - 1,
    ensures table_part(g, f),
        forall|slot: int| 0 <= slot < g0.codes@.len() && occupied(g0, slot) ==> #[trigger] occupied(g, slot) && g.keys@[slot] == g0.keys@[slot],
{
    reveal(table_part);
    assert forall|sl: int| 0 <= sl < g.codes@.len() && #[trigger] occupied(g, sl) implies {
        &&& listed(f, g.keys@[sl])
        &&& g.codes@[sl] as int == f(g.keys@[sl]) as int + 1
        &&& home(g, g.keys@[sl]) <= sl
        &&& forall|t: int| home(g, g.keys@[sl]) <= t < sl ==> occupied(g, t)
    } by {
        if sl != e {
            assert(occupied(g0, sl));
            assert forall|t: int| home(g, g.keys@[sl]) <= t < sl implies occupied(g, t) by {
                assert(occupied(g0, t));
            }
        } else {
            assert forall|t: int| home(g, g.keys@[sl]) <= t < sl implies occupied(g, t) by {
                assert(occupied(g0, t));
            }
        }
    }
}

/// An occupied slot of a table part keeps its facts.
proof fn lemma_part_slot(g: MapGroup, f: spec_fn(i64) -> u32, sl: int)
    requires table_part(g, f), 0 <= sl < g.codes@.len(), occupied(g, sl),
    ensures listed(f, g.keys@[sl]), home(g, g.keys@[sl]) <= sl,
        forall|t: int| home(g, g.keys@[sl]) <= t < sl ==> occupied(g, t),
{
    reveal(table_part);
}

/// Inserts listed key `k` with code `c = f(k)` into the table of group `g`; `false` when no slot is free past its
/// home slot.
fn table_insert(g: &mut MapGroup, k: i64, c: u32, Ghost(f): Ghost<spec_fn(i64) -> u32>) -> (ok: bool)
    requires table_part(*old(g), f), listed(f, k), f(k) == c, c < ABSENT - 1,
    ensures
        table_part(*final(g), f),
        final(g).bits == old(g).bits, final(g).codes8 == old(g).codes8, final(g).codes@.len() == old(g).codes@.len(),
        final(g).keys@.len() == old(g).keys@.len(), final(g).tbits == old(g).tbits,
        forall|slot: int| 0 <= slot < old(g).codes@.len() && occupied(*old(g), slot) ==>
            #[trigger] occupied(*final(g), slot) && final(g).keys@[slot] == old(g).keys@[slot],
        ok ==> exists|slot: int| 0 <= slot < final(g).codes@.len() && occupied(*final(g), slot) && final(g).keys@[slot] == k,
    no_unwind
{
    proof { reveal(table_part); }
    let n = g.codes.len() as u64;
    let tb = g.tbits;
    proof { assert(1u64 << tb >= 1) by (bit_vector) requires tb < 63; }
    let mask: u64 = (1u64 << tb) - 1;
    let h = mix(k) & mask;
    let mut slot = h;
    while slot < n
        invariant
            n == g.codes@.len(), n <= g.keys@.len(), g.codes@.len() <= usize::MAX, h as int == home(*g, k), h <= slot,
            *g == *old(g), table_part(*g, f), listed(f, k), f(k) == c, c < ABSENT - 1,
            forall|t: int| h <= t < slot ==> #[trigger] occupied(*g, t),
            forall|t: int| h <= t < slot ==> #[trigger] g.keys@[t] != k,
        decreases n - slot,
    {
        let v = g.codes[slot as usize];
        if v == 0 {
            let ghost g0 = *g;
            put(&mut g.keys, slot as usize, k);
            put(&mut g.codes, slot as usize, c + 1);
            proof {
                lemma_part_insert(g0, *g, f, k, c, slot as int);
                assert(occupied(*g, slot as int) && g.keys@[slot as int] == k);
            }
            return true;
        }
        let kk = g.keys[slot as usize];
        if kk == k {
            proof { assert(occupied(*g, slot as int)); }
            return true;
        }
        proof {
            assert(slot as usize as int == slot as int);
            assert(occupied(*g, slot as int) && g.keys@[slot as int] != k);
        }
        slot = slot + 1;
    }
    false
}

/// Adds pair `(t, i)` (key `k`, code `c`, of group `gi` at local index `li`) to group `g`; `false` when a table has
/// no free slot.
fn add_pair(shape: &MapShape, g: &mut MapGroup, k: i64, c: u32, li: u64, Ghost(gi): Ghost<int>, Ghost(f): Ghost<spec_fn(i64) -> u32>,
    Ghost(ls): Ghost<Seq<PairList>>, Ghost(t): Ghost<int>, Ghost(i): Ghost<int>, Ghost(cmax): Ghost<u32>) -> (ok: bool)
    requires
        shape_ok(*shape), lists_ok(ls, f, cmax), shape.narrow ==> cmax < 255,
        forall|k2: i64| #[trigger] listed(f, k2) ==> index_spec(*shape, k2).0,
        pass_ok(*shape, *old(g), gi, f, ls, t, i), is_pair(ls, t, i), ls[t].keys@[i] == k, ls[t].codes@[i] == c,
        gof(*shape, k) == gi, loc(*shape, k) == li,
    ensures ok ==> pass_ok(*shape, *final(g), gi, f, ls, t, i + 1),
    no_unwind
{
    let s = *shape;
    proof {
        reveal(pass_ok);
        lemma_loc_bound(s, k);
        assert(listed(f, k) && f(k) == c && c <= cmax);
    }
    let ghost g0 = *g;
    set_bit(g, li);
    if s.narrow {
        if li < g.codes8.len() as u64 {
            put(&mut g.codes8, li as usize, (c + 1) as u8);
        }
    } else if s.dense {
        if li < g.codes.len() as u64 {
            put(&mut g.codes, li as usize, c + 1);
        }
    } else if !s.direct {
        proof { lemma_part_same(g0, *g, f); }
        let ins = table_insert(g, k, c, Ghost(f));
        if !ins {
            return false;
        }
    }
    proof {
        reveal(pass_ok);
        assert forall|t2: int, i2: int| #[trigger] is_pair(ls, t2, i2) && before(t2, i2, t, i + 1) && gof(s, ls[t2].keys@[i2]) == gi
            implies bit_at(g.bits@, loc(s, ls[t2].keys@[i2])) by {
            lemma_loc_bound(s, ls[t2].keys@[i2]);
            if before(t2, i2, t, i) {
                assert(bit_at(g0.bits@, loc(s, ls[t2].keys@[i2])));
            }
        }
        if s.direct {
            assert forall|l2: int| 0 <= l2 < gsize(s) && #[trigger] bit_at(g.bits@, l2) implies
                exists|k2: i64| listed(f, k2) && gof(s, k2) == gi && loc(s, k2) == l2 by {
                if l2 != li as int {
                    assert(bit_at(g0.bits@, l2));
                }
            }
        }
        if s.narrow {
            assert forall|t2: int, i2: int| #[trigger] is_pair(ls, t2, i2) && before(t2, i2, t, i + 1) && gof(s, ls[t2].keys@[i2]) == gi
                implies g.codes8@[loc(s, ls[t2].keys@[i2])] as int == ls[t2].codes@[i2] as int + 1 by {
                let k2 = ls[t2].keys@[i2];
                lemma_loc_bound(s, k2);
                if loc(s, k2) == li as int {
                    lemma_direct_injective(s, k, k2);
                }
            }
        }
        if s.dense && !s.narrow {
            assert forall|t2: int, i2: int| #[trigger] is_pair(ls, t2, i2) && before(t2, i2, t, i + 1) && gof(s, ls[t2].keys@[i2]) == gi
                implies g.codes@[loc(s, ls[t2].keys@[i2])] as int == ls[t2].codes@[i2] as int + 1 by {
                let k2 = ls[t2].keys@[i2];
                lemma_loc_bound(s, k2);
                if loc(s, k2) == li as int {
                    lemma_direct_injective(s, k, k2);
                }
            }
        }
        if !s.direct {
            assert forall|t2: int, i2: int| #[trigger] is_pair(ls, t2, i2) && before(t2, i2, t, i + 1) && gof(s, ls[t2].keys@[i2]) == gi
                implies exists|slot: int| 0 <= slot < g.codes@.len() && occupied(*g, slot) && g.keys@[slot] == ls[t2].keys@[i2] by {
                if before(t2, i2, t, i) {
                    let sl = choose|sl: int| 0 <= sl < g0.codes@.len() && occupied(g0, sl) && g0.keys@[sl] == ls[t2].keys@[i2];
                    assert(occupied(*g, sl));
                }
            }
        }
    }
    true
}

// ------------------------------------------------------------------------------------------ ranks (sparse direct)

/// The superblock ranks of group `g` (`dir[s]`: the running population count before superblock `s`). Any values
/// are correct for `rank_spec`; these make the store positions distinct.
fn fill_dir(g: &mut MapGroup, nsb: usize)
    ensures final(g).bits == old(g).bits, final(g).codes == old(g).codes, final(g).codes8 == old(g).codes8,
        final(g).keys == old(g).keys, final(g).tbits == old(g).tbits, final(g).dir@.len() == old(g).dir@.len(),
    no_unwind
{
    let nb = g.bits.len();
    let nd = g.dir.len();
    let mut run: u64 = 0;
    let mut sb: usize = 0;
    while sb < nsb && sb < nd
        invariant g.bits == old(g).bits, g.codes == old(g).codes, g.codes8 == old(g).codes8, g.keys == old(g).keys,
            g.tbits == old(g).tbits, g.dir@.len() == nd, nb == g.bits@.len(),
        decreases nsb - sb,
    {
        put(&mut g.dir, sb, run);
        let mut u = if sb <= usize::MAX / 8 { sb * 8 } else { nb };
        let e = if u <= nb && nb - u > 8 { u + 8 } else { nb };
        while u < e
            invariant e <= nb, nb == g.bits@.len(),
            decreases e - u,
        {
            run = run.wrapping_add(popcount(g.bits[u]));
            u = u + 1;
        }
        sb = sb + 1;
    }
}

/// The store facts of the rank pass once the pairs before `(t, i)` are placed.
#[verifier::opaque]
pub open spec fn rank_ok(s: MapShape, g: MapGroup, gi: int, ls: Seq<PairList>, t: int, i: int) -> bool {
    &&& forall|t2: int, i2: int| #[trigger] is_pair(ls, t2, i2) && before(t2, i2, t, i) && gof(s, ls[t2].keys@[i2]) == gi ==>
        0 <= rank_spec(g.bits@, g.dir@, loc(s, ls[t2].keys@[i2])) < g.codes@.len()
        && g.codes@[rank_spec(g.bits@, g.dir@, loc(s, ls[t2].keys@[i2]))] as int == ls[t2].codes@[i2] as int + 1
    &&& forall|j: int| 0 <= j < g.codes@.len() && #[trigger] g.codes@[j] != 0 ==> exists|t2: int, i2: int| #[trigger] is_pair(ls, t2, i2)
        && before(t2, i2, t, i) && gof(s, ls[t2].keys@[i2]) == gi && rank_spec(g.bits@, g.dir@, loc(s, ls[t2].keys@[i2])) == j
}

proof fn lemma_rank_start(s: MapShape, g: MapGroup, gi: int, ls: Seq<PairList>)
    requires forall|j: int| 0 <= j < g.codes@.len() ==> #[trigger] g.codes@[j] == 0,
    ensures rank_ok(s, g, gi, ls, 0, 0),
{
    reveal(rank_ok);
}

proof fn lemma_rank_skip(s: MapShape, g: MapGroup, gi: int, ls: Seq<PairList>, t: int, i: int)
    requires rank_ok(s, g, gi, ls, t, i), is_pair(ls, t, i), gof(s, ls[t].keys@[i]) != gi,
    ensures rank_ok(s, g, gi, ls, t, i + 1),
{
    reveal(rank_ok);
    assert forall|j: int| 0 <= j < g.codes@.len() && #[trigger] g.codes@[j] != 0 implies exists|t2: int, i2: int| #[trigger] is_pair(ls, t2, i2)
        && before(t2, i2, t, i + 1) && gof(s, ls[t2].keys@[i2]) == gi && rank_spec(g.bits@, g.dir@, loc(s, ls[t2].keys@[i2])) == j by {
        let (t2, i2) = choose|t2: int, i2: int| #[trigger] is_pair(ls, t2, i2)
            && before(t2, i2, t, i) && gof(s, ls[t2].keys@[i2]) == gi && rank_spec(g.bits@, g.dir@, loc(s, ls[t2].keys@[i2])) == j;
        assert(before(t2, i2, t, i + 1));
    }
}

proof fn lemma_rank_next(s: MapShape, g: MapGroup, gi: int, ls: Seq<PairList>, t: int)
    requires rank_ok(s, g, gi, ls, t, ls[t].n as int), 0 <= t < ls.len(),
    ensures rank_ok(s, g, gi, ls, t + 1, 0),
{
    reveal(rank_ok);
    assert forall|j: int| 0 <= j < g.codes@.len() && #[trigger] g.codes@[j] != 0 implies exists|t2: int, i2: int| #[trigger] is_pair(ls, t2, i2)
        && before(t2, i2, t + 1, 0) && gof(s, ls[t2].keys@[i2]) == gi && rank_spec(g.bits@, g.dir@, loc(s, ls[t2].keys@[i2])) == j by {
        let (t2, i2) = choose|t2: int, i2: int| #[trigger] is_pair(ls, t2, i2)
            && before(t2, i2, t, ls[t].n as int) && gof(s, ls[t2].keys@[i2]) == gi && rank_spec(g.bits@, g.dir@, loc(s, ls[t2].keys@[i2])) == j;
        assert(before(t2, i2, t + 1, 0));
    }
}

/// The pairs `[i, j)` of list `t`, all of other groups, leave `rank_ok` as it is.
proof fn lemma_rank_skip_list(s: MapShape, g: MapGroup, gi: int, ls: Seq<PairList>, t: int, i: int, j: int)
    requires rank_ok(s, g, gi, ls, t, i), 0 <= t < ls.len(), 0 <= i <= j <= ls[t].n,
        forall|i2: int| i <= i2 < j ==> gof(s, #[trigger] ls[t].keys@[i2]) != gi,
    ensures rank_ok(s, g, gi, ls, t, j),
    decreases j - i,
{
    if i < j {
        lemma_rank_skip(s, g, gi, ls, t, i);
        lemma_rank_skip_list(s, g, gi, ls, t, i + 1, j);
    }
}

/// The slice of group `gi` in list `l` (all of the list when it is not grouped), and the facts that the pairs before
/// and after it belong to other groups.
fn group_slice(s: &MapShape, l: &PairList, bk: bool, offs: &Vec<Vec<usize>>, t: usize, gi: usize) -> (r: (usize, usize))
    requires shape_ok(*s), list_wf(*l), gi < s.ngroups,
        bk ==> t < offs@.len() && bucketed(*s, l.keys@, l.n as int, offs@[t as int]@),
    ensures
        r.0 <= r.1 <= l.n,
        forall|i2: int| 0 <= i2 < r.0 ==> gof(*s, #[trigger] l.keys@[i2]) != gi,
        forall|i2: int| r.1 <= i2 < l.n ==> gof(*s, #[trigger] l.keys@[i2]) != gi,
    no_unwind
{
    let n = l.n;
    if !bk {
        return (0, n);
    }
    let o = &offs[t];
    let h0 = o[gi + 1];
    let hi = if h0 < n { h0 } else { n };
    let l0 = o[gi];
    let lo = if l0 < hi { l0 } else { hi };
    (lo, hi)
}

/// Places the code `c + 1` of pair `(t, i)` (key `k` of group `gi` at local index `li`) at its rank; `false` when the
/// rank is out of the store or taken by another code.
fn place_pair(g: &mut MapGroup, c: u32, li: u64, Ghost(s): Ghost<MapShape>, Ghost(gi): Ghost<int>, Ghost(ls): Ghost<Seq<PairList>>,
    Ghost(t): Ghost<int>, Ghost(i): Ghost<int>, Ghost(k): Ghost<i64>) -> (ok: bool)
    requires rank_ok(s, *old(g), gi, ls, t, i), is_pair(ls, t, i), ls[t].keys@[i] == k, ls[t].codes@[i] == c, c < ABSENT - 1,
        gof(s, k) == gi, loc(s, k) == li,
    ensures ok ==> rank_ok(s, *final(g), gi, ls, t, i + 1),
        final(g).bits == old(g).bits, final(g).dir == old(g).dir, final(g).codes@.len() == old(g).codes@.len(),
        final(g).codes8 == old(g).codes8, final(g).keys == old(g).keys, final(g).tbits == old(g).tbits,
    no_unwind
{
    let r = rank_in(g, li);
    let ncodes = g.codes.len();
    if r >= ncodes {
        return false;
    }
    let v = g.codes[r];
    let ghost g0 = *g;
    if v == 0 {
        put(&mut g.codes, r, c + 1);
    } else if v != c + 1 {
        return false;
    }
    proof {
        reveal(rank_ok);
        assert forall|t2: int, i2: int| #[trigger] is_pair(ls, t2, i2) && before(t2, i2, t, i + 1) && gof(s, ls[t2].keys@[i2]) == gi implies
            0 <= rank_spec(g.bits@, g.dir@, loc(s, ls[t2].keys@[i2])) < g.codes@.len()
            && g.codes@[rank_spec(g.bits@, g.dir@, loc(s, ls[t2].keys@[i2]))] as int == ls[t2].codes@[i2] as int + 1 by {
            if before(t2, i2, t, i) {
                let j = rank_spec(g.bits@, g.dir@, loc(s, ls[t2].keys@[i2]));
                if j == r as int {
                    assert(g0.codes@[j] != 0);
                }
            }
        }
        assert forall|j: int| 0 <= j < g.codes@.len() && #[trigger] g.codes@[j] != 0 implies exists|t2: int, i2: int| #[trigger] is_pair(ls, t2, i2)
            && before(t2, i2, t, i + 1) && gof(s, ls[t2].keys@[i2]) == gi && rank_spec(g.bits@, g.dir@, loc(s, ls[t2].keys@[i2])) == j by {
            if j == r as int {
                assert(is_pair(ls, t, i) && before(t, i, t, i + 1));
            } else {
                assert(g0.codes@[j] != 0);
                let (t2, i2) = choose|t2: int, i2: int| #[trigger] is_pair(ls, t2, i2)
                    && before(t2, i2, t, i) && gof(s, ls[t2].keys@[i2]) == gi && rank_spec(g0.bits@, g0.dir@, loc(s, ls[t2].keys@[i2])) == j;
                assert(before(t2, i2, t, i + 1));
            }
        }
    }
    true
}

// ------------------------------------------------------------------------------------------ the group task

/// One group `gi` of the map: the task allocates its zeroed buffers (`fresh_group`, `npairs` pairs in all) and fills
/// them from the pairs of every list that fall in the group.
pub struct GroupTask {
    pub shape: MapShape,
    pub lists: Arc<Vec<PairList>>,
    /// Grouped lists (`bk`): the slice of each list holding this group's pairs (`codemap_bucket`).
    pub bk: bool,
    pub offs: Arc<Vec<Vec<usize>>>,
    pub gi: usize,
    pub npairs: usize,
    pub cmax: u32,
    pub f: Ghost<spec_fn(i64) -> u32>,
}

pub struct GroupOut {
    pub group: MapGroup,
    pub ok: bool,
}

/// Every listed key of the group is a pair of the lists before the end.
proof fn lemma_key_pair(s: MapShape, gi: int, f: spec_fn(i64) -> u32, lv: Seq<PairList>, cmax: u32, k: i64) -> (r: (int, int))
    requires lists_ok(lv, f, cmax), listed(f, k),
    ensures is_pair(lv, r.0, r.1), lv[r.0].keys@[r.1] == k, lv[r.0].codes@[r.1] == f(k), before(r.0, r.1, lv.len() as int, 0),
{
    let (t, i) = choose|t: int, i: int| 0 <= t < lv.len() && 0 <= i < lv[t].n && #[trigger] lv[t].keys@[i] == k;
    (t, i)
}

proof fn lemma_done_bits(s: MapShape, gb: MapGroup, gi: int, f: spec_fn(i64) -> u32, lv: Seq<PairList>, cmax: u32)
    requires lists_ok(lv, f, cmax), pass_ok(s, gb, gi, f, lv, lv.len() as int, 0),
    ensures forall|k: i64| listed(f, k) && #[trigger] gof(s, k) == gi ==> bit_at(gb.bits@, loc(s, k)),
        gb.bits@.len() * 64 >= gsize(s),
        s.direct ==> forall|l: int| 0 <= l < gsize(s) && #[trigger] bit_at(gb.bits@, l) ==>
            exists|k: i64| listed(f, k) && gof(s, k) == gi && loc(s, k) == l,
{
    reveal(pass_ok);
    assert forall|k: i64| listed(f, k) && #[trigger] gof(s, k) == gi implies bit_at(gb.bits@, loc(s, k)) by {
        let (t, i) = lemma_key_pair(s, gi, f, lv, cmax, k);
    }
}

proof fn lemma_done_dense(s: MapShape, gb: MapGroup, gi: int, f: spec_fn(i64) -> u32, lv: Seq<PairList>, cmax: u32)
    requires lists_ok(lv, f, cmax), pass_ok(s, gb, gi, f, lv, lv.len() as int, 0),
    ensures
        s.narrow ==> gb.codes8@.len() >= gsize(s) && forall|k: i64| listed(f, k) && #[trigger] gof(s, k) == gi ==>
            gb.codes8@[loc(s, k)] as int == f(k) as int + 1,
        s.dense && !s.narrow ==> gb.codes@.len() >= gsize(s) && forall|k: i64| listed(f, k) && #[trigger] gof(s, k) == gi ==>
            gb.codes@[loc(s, k)] as int == f(k) as int + 1,
        !s.direct ==> table_part(gb, f) && forall|k: i64| listed(f, k) && gof(s, k) == gi ==>
            exists|slot: int| 0 <= slot < gb.codes@.len() && #[trigger] occupied(gb, slot) && gb.keys@[slot] == k,
{
    reveal(pass_ok);
    if s.narrow {
        assert forall|k: i64| listed(f, k) && #[trigger] gof(s, k) == gi implies gb.codes8@[loc(s, k)] as int == f(k) as int + 1 by {
            let (t, i) = lemma_key_pair(s, gi, f, lv, cmax, k);
        }
    }
    if s.dense && !s.narrow {
        assert forall|k: i64| listed(f, k) && #[trigger] gof(s, k) == gi implies gb.codes@[loc(s, k)] as int == f(k) as int + 1 by {
            let (t, i) = lemma_key_pair(s, gi, f, lv, cmax, k);
        }
    }
    if !s.direct {
        assert forall|k: i64| listed(f, k) && gof(s, k) == gi implies
            exists|slot: int| 0 <= slot < gb.codes@.len() && #[trigger] occupied(gb, slot) && gb.keys@[slot] == k by {
            let (t, i) = lemma_key_pair(s, gi, f, lv, cmax, k);
        }
    }
}

proof fn lemma_done_rank(s: MapShape, g: MapGroup, gi: int, f: spec_fn(i64) -> u32, lv: Seq<PairList>, cmax: u32)
    requires lists_ok(lv, f, cmax), rank_ok(s, g, gi, lv, lv.len() as int, 0),
    ensures forall|k: i64| listed(f, k) && #[trigger] gof(s, k) == gi ==>
        0 <= rank_spec(g.bits@, g.dir@, loc(s, k)) < g.codes@.len()
        && g.codes@[rank_spec(g.bits@, g.dir@, loc(s, k))] as int == f(k) as int + 1,
{
    reveal(rank_ok);
    assert forall|k: i64| listed(f, k) && #[trigger] gof(s, k) == gi implies
        0 <= rank_spec(g.bits@, g.dir@, loc(s, k)) < g.codes@.len()
        && g.codes@[rank_spec(g.bits@, g.dir@, loc(s, k))] as int == f(k) as int + 1 by {
        let (t, i) = lemma_key_pair(s, gi, f, lv, cmax, k);
    }
}

/// After every list is in, the group answers `f`.
proof fn lemma_group_done(s: MapShape, g: MapGroup, gb: MapGroup, gi: int, f: spec_fn(i64) -> u32, lv: Seq<PairList>, cmax: u32)
    requires
        shape_ok(s), lists_ok(lv, f, cmax), forall|k: i64| #[trigger] listed(f, k) ==> index_spec(s, k).0,
        pass_ok(s, gb, gi, f, lv, lv.len() as int, 0),
        g.bits == gb.bits, g.codes8 == gb.codes8, g.keys == gb.keys, g.tbits == gb.tbits,
        s.dense || !s.direct ==> g.codes == gb.codes,
        s.direct && !s.dense ==> rank_ok(s, g, gi, lv, lv.len() as int, 0),
    ensures group_ok(s, g, gi, f),
{
    lemma_done_bits(s, gb, gi, f, lv, cmax);
    lemma_done_dense(s, gb, gi, f, lv, cmax);
    if s.direct && !s.dense {
        lemma_done_rank(s, g, gi, f, lv, cmax);
    }
    if !s.direct {
        lemma_part_same(gb, g, f);
        reveal(table_part);
        reveal(table_ok);
        assert forall|k: i64| listed(f, k) && gof(s, k) == gi implies
            exists|slot: int| 0 <= slot < g.codes@.len() && #[trigger] occupied(g, slot) && g.keys@[slot] == k by {
            let slot = choose|slot: int| 0 <= slot < gb.codes@.len() && #[trigger] occupied(gb, slot) && gb.keys@[slot] == k;
            assert(occupied(g, slot));
        }
        assert(table_ok(s, g, gi, f));
    }
    reveal(group_ok);
}

impl WorkerTask for GroupTask {
    type Output = GroupOut;

    open spec fn pre(&self) -> bool {
        &&& shape_ok(self.shape)
        &&& lists_ok((*self.lists)@, self.f@, self.cmax)
        &&& forall|k: i64| #[trigger] listed(self.f@, k) ==> index_spec(self.shape, k).0
        &&& self.shape.narrow ==> self.cmax < 255
        &&& self.gi < self.shape.ngroups
        &&& self.bk ==> (*self.offs)@.len() == (*self.lists)@.len() && forall|t: int| 0 <= t < (*self.lists)@.len() ==>
            bucketed(self.shape, (#[trigger] (*self.lists)@[t]).keys@,
                (*self.lists)@[t].n as int, (*self.offs)@[t]@)
    }

    open spec fn post(&self, out: GroupOut) -> bool {
        out.ok ==> group_ok(self.shape, out.group, self.gi as int, self.f@)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.gi as u64, self.gi as u64)
    }

    fn run(self) -> (out: GroupOut) {
        let GroupTask { shape, lists, bk, offs, gi, npairs, cmax, f } = self;
        let ov: &Vec<Vec<usize>> = &*offs;
        let ghost fv = f@;
        let mut g = fresh_group(&shape, npairs);
        let ls: &Vec<PairList> = &*lists;
        let ghost lv = ls@;
        let nl = ls.len();
        proof { lemma_pass_start(shape, g, gi as int, fv, lv); }
        // Pass 1: the filter bits, and the dense or table stores.
        let mut t: usize = 0;
        while t < nl
            invariant
                nl == lv.len(), t <= nl, lv == ls@, lists_ok(lv, fv, cmax), shape_ok(shape),
                forall|k: i64| #[trigger] listed(fv, k) ==> index_spec(shape, k).0,
                shape.narrow ==> cmax < 255,
                bk ==> ov@.len() == lv.len() && forall|t2: int| 0 <= t2 < lv.len() ==>
                    bucketed(shape, (#[trigger] lv[t2]).keys@, lv[t2].n as int, ov@[t2]@),
                gi < shape.ngroups,
                pass_ok(shape, g, gi as int, fv, lv, t as int, 0),
            decreases nl - t,
        {
            let l = &ls[t];
            let n = l.n;
            proof { assert(list_wf(lv[t as int])); }
            let mut i: usize = 0;
            let mut hi: usize = n;
            if list_outside(&shape, l.kmin, l.kmax, gi as u64) {
                // No pair of this list belongs to the group.
                proof {
                    assert forall|i2: int| 0 <= i2 < lv[t as int].n implies gof(shape, #[trigger] lv[t as int].keys@[i2]) != gi by {
                        assert(is_pair(lv, t as int, i2));
                        assert(listed(fv, lv[t as int].keys@[i2]));
                    }
                    lemma_pass_skip_list(shape, g, gi as int, fv, lv, t as int, 0, n as int);
                }
                i = n;
            } else {
                // Only the group's slice of a grouped list.
                let (lo, h) = group_slice(&shape, l, bk, ov, t, gi);
                proof { lemma_pass_skip_list(shape, g, gi as int, fv, lv, t as int, 0, lo as int); }
                i = lo;
                hi = h;
            }
            while i < hi
                invariant
                    nl == lv.len(), t < nl, lv == ls@, lists_ok(lv, fv, cmax), shape_ok(shape), *l == lv[t as int],
                    n == l.n, n <= l.keys@.len(), n <= l.codes@.len(), i <= hi, hi <= n,
                    forall|i2: int| hi <= i2 < n ==> gof(shape, #[trigger] lv[t as int].keys@[i2]) != gi,
                    forall|k: i64| #[trigger] listed(fv, k) ==> index_spec(shape, k).0,
                    shape.narrow ==> cmax < 255,
                    pass_ok(shape, g, gi as int, fv, lv, t as int, i as int),
                decreases hi - i,
            {
                let k = l.keys[i];
                let c = l.codes[i];
                proof { assert(is_pair(lv, t as int, i as int)); assert(listed(fv, lv[t as int].keys@[i as int])); }
                let (_ok, idx) = index_of(&shape, k);
                let (g2, li) = split_index(&shape, idx);
                if g2 == gi as u64 {
                    let ok = add_pair(&shape, &mut g, k, c, li, Ghost(gi as int), Ghost(fv), Ghost(lv), Ghost(t as int), Ghost(i as int), Ghost(cmax));
                    if !ok {
                        return GroupOut { group: g, ok: false };
                    }
                } else {
                    proof { lemma_pass_skip(shape, g, gi as int, fv, lv, t as int, i as int); }
                }
                i = i + 1;
            }
            proof {
                lemma_pass_skip_list(shape, g, gi as int, fv, lv, t as int, i as int, n as int);
                lemma_pass_next(shape, g, gi as int, fv, lv, t as int);
            }
            t = t + 1;
        }
        let ghost gb = g;
        if shape.direct && !shape.dense {
            // Pass 2: the superblock ranks; pass 3: each code at its rank.
            let gs = shape.gshift;
            proof { assert((1u64 << gs) >= 512 && (1u64 << gs) <= 0x8000_0000) by (bit_vector) requires 9 <= gs <= 31; }
            let nsb = ((1u64 << gs) / 512) as usize;
            fill_dir(&mut g, nsb);
            proof {
                reveal(pass_ok);
                lemma_rank_start(shape, g, gi as int, lv);
            }
            t = 0;
            while t < nl
                invariant
                    nl == lv.len(), t <= nl, lv == ls@, lists_ok(lv, fv, cmax), shape_ok(shape), shape.direct, !shape.dense,
                    forall|k: i64| #[trigger] listed(fv, k) ==> index_spec(shape, k).0,
                    g.bits == gb.bits, g.codes8 == gb.codes8, g.keys == gb.keys, g.tbits == gb.tbits,
                    bk ==> ov@.len() == lv.len() && forall|t2: int| 0 <= t2 < lv.len() ==>
                    bucketed(shape, (#[trigger] lv[t2]).keys@, lv[t2].n as int, ov@[t2]@),
                gi < shape.ngroups,
                    rank_ok(shape, g, gi as int, lv, t as int, 0),
                decreases nl - t,
            {
                let l = &ls[t];
                let n = l.n;
                proof { assert(list_wf(lv[t as int])); }
                let mut i: usize = 0;
                let mut hi: usize = n;
                if list_outside(&shape, l.kmin, l.kmax, gi as u64) {
                    proof {
                        assert forall|i2: int| 0 <= i2 < lv[t as int].n implies gof(shape, #[trigger] lv[t as int].keys@[i2]) != gi by {
                            assert(is_pair(lv, t as int, i2));
                            assert(listed(fv, lv[t as int].keys@[i2]));
                        }
                        lemma_rank_skip_list(shape, g, gi as int, lv, t as int, 0, n as int);
                    }
                    i = n;
                } else {
                    let (lo, h) = group_slice(&shape, l, bk, ov, t, gi);
                    proof { lemma_rank_skip_list(shape, g, gi as int, lv, t as int, 0, lo as int); }
                    i = lo;
                    hi = h;
                }
                while i < hi
                    invariant
                        nl == lv.len(), t < nl, lv == ls@, lists_ok(lv, fv, cmax), shape_ok(shape), shape.direct, !shape.dense,
                        *l == lv[t as int], n == l.n, n <= l.keys@.len(), n <= l.codes@.len(), i <= hi, hi <= n,
                        forall|i2: int| hi <= i2 < n ==> gof(shape, #[trigger] lv[t as int].keys@[i2]) != gi,
                        forall|k: i64| #[trigger] listed(fv, k) ==> index_spec(shape, k).0,
                        g.bits == gb.bits, g.codes8 == gb.codes8, g.keys == gb.keys, g.tbits == gb.tbits,
                        rank_ok(shape, g, gi as int, lv, t as int, i as int),
                    decreases hi - i,
                {
                    let k = l.keys[i];
                    let c = l.codes[i];
                    proof {
                        assert(is_pair(lv, t as int, i as int));
                        assert(listed(fv, lv[t as int].keys@[i as int]) && fv(k) == c && c <= cmax);
                    }
                    let (_ok, idx) = index_of(&shape, k);
                    let (g2, li) = split_index(&shape, idx);
                    if g2 == gi as u64 {
                        let ok = place_pair(&mut g, c, li, Ghost(shape), Ghost(gi as int), Ghost(lv), Ghost(t as int), Ghost(i as int), Ghost(k));
                        if !ok {
                            return GroupOut { group: g, ok: false };
                        }
                    } else {
                        proof { lemma_rank_skip(shape, g, gi as int, lv, t as int, i as int); }
                    }
                    i = i + 1;
                }
                proof {
                    lemma_rank_skip_list(shape, g, gi as int, lv, t as int, i as int, n as int);
                    lemma_rank_next(shape, g, gi as int, lv, t as int);
                }
                t = t + 1;
            }
            proof { lemma_group_done(shape, g, gb, gi as int, fv, lv, cmax); }
        } else {
            proof { lemma_group_done(shape, g, gb, gi as int, fv, lv, cmax); }
        }
        GroupOut { group: g, ok: true }
    }
}

/// The zeroed buffers of a group of shape `s` (`npairs` pairs in all).
fn fresh_group(s: &MapShape, npairs: usize) -> (g: MapGroup)
    requires shape_ok(*s),
    ensures group_fresh(*s, g),
{
    let gs = s.gshift;
    let gw = 1u64 << gs;
    let nw = (gw >> 6u64) as usize;
    proof {
        assert(gw <= 0x8000_0000 && gw >= 512 && (gw >> 6u64) * 64 == gw) by (bit_vector)
            requires gw == 1u64 << gs, 9 <= gs <= 31;
    }
    let nidx = gw as usize;
    let bits = zeroed_u64(nw);
    if s.direct && s.narrow {
        MapGroup { bits, dir: Vec::new(), codes: Vec::new(), codes8: zeroed_u8(nidx), keys: Vec::new(), tbits: 0 }
    } else if s.direct && s.dense {
        MapGroup { bits, dir: Vec::new(), codes: zeroed_u32(nidx), codes8: Vec::new(), keys: Vec::new(), tbits: 0 }
    } else if s.direct {
        MapGroup { bits, dir: zeroed_u64(nw / 8), codes: zeroed_u32(if npairs < nidx { npairs } else { nidx }), codes8: Vec::new(), keys: Vec::new(), tbits: 0 }
    } else {
        let per = if npairs < 0x4000_0000 { npairs } else { 0x4000_0000 };
        let tb0 = ceil_log2(2 * per as u64 / s.ngroups as u64 + 16);
        let tb = if tb0 > 31 { 31 } else { tb0 };
        proof { assert((1u64 << tb) <= 0x8000_0000) by (bit_vector) requires tb <= 31; }
        let len = ((1u64 << tb) as usize) + per;
        let codes = zeroed_u32(len);
        let keys = zeroed_i64(codes.len());
        MapGroup { bits, dir: Vec::new(), codes, codes8: Vec::new(), keys, tbits: tb }
    }
}

/// Builds the map of `lists` (keys of a table with `nrows` rows, codes at most `cmax`) with at most `nt` tasks;
/// `None` when a store check failed.
pub fn build_map(lists: &Arc<Vec<PairList>>, nrows: usize, nt: usize, cmax: u32, Ghost(f): Ghost<spec_fn(i64) -> u32>,
    dispatch: &mut Dispatch) -> (r: Result<Option<CodeMap>, WorkerFailure>)
    requires 1 <= nt <= MAX_WORKERS, lists_ok((**lists)@, f, cmax),
    ensures r matches Ok(Some(m)) ==> map_means(m, f),
{
    let shape = plan_shape(&**lists, nrows, nt, cmax, Ghost(f));
    let ng = shape.ngroups;
    let nl = lists.len();
    let mut total: usize = 0;
    let mut t: usize = 0;
    while t < nl
        invariant nl == (**lists)@.len(), t <= nl,
        decreases nl - t,
    {
        let n = lists[t].n;
        total = if total <= usize::MAX - n { total + n } else { usize::MAX };
        t = t + 1;
    }
    if ng > MAX_WORKERS {
        return Ok(None);
    }
    // With several groups and many pairs, the pairs of each list are first grouped by group, so that each group
    // task reads only its own slices.
    let mut glists: Arc<Vec<PairList>> = lists.clone();
    let mut goffs: Arc<Vec<Vec<usize>>> = Arc::new(Vec::new());
    let mut bk = false;
    if ng > 1 && total >= BUCKET_PAIRS && 1 <= nl && nl <= MAX_WORKERS {
        match bucket_lists(lists, shape, cmax, Ghost(f), dispatch) {
            Err(e) => return Err(e),
            Ok(Some((bl, bo))) => {
                glists = Arc::new(bl);
                goffs = Arc::new(bo);
                bk = true;
            },
            Ok(None) => {},
        }
    }
    let mut tasks: Vec<GroupTask> = Vec::new();
    let mut gi: usize = 0;
    while gi < ng
        invariant
            gi <= ng, ng == shape.ngroups, ng <= MAX_WORKERS, shape_ok(shape), lists_ok((*glists)@, f, cmax),
            forall|k: i64| #[trigger] listed(f, k) ==> index_spec(shape, k).0, shape.narrow ==> cmax < 255,
            bk ==> (*goffs)@.len() == (*glists)@.len() && forall|t2: int| 0 <= t2 < (*glists)@.len() ==>
                bucketed(shape, (#[trigger] (*glists)@[t2]).keys@, (*glists)@[t2].n as int, (*goffs)@[t2]@),
            tasks@.len() == gi,
            forall|u: int| 0 <= u < gi ==> (#[trigger] tasks@[u]).pre() && tasks@[u].shape == shape && tasks@[u].gi == u
                && tasks@[u].f@ == f,
        decreases ng - gi,
    {
        tasks.push(GroupTask { shape, lists: glists.clone(), bk, offs: goffs.clone(), gi, npairs: total, cmax, f: Ghost(f) });
        gi = gi + 1;
    }
    let ghost tv = tasks@;
    // One group: built by the calling thread (no thread for a small map or a single worker).
    let outs = if ng == 1 {
        let mut tasks = tasks;
        let task = tasks.remove(0);
        proof { assert(task == tv[0]); }
        let o = task.run();
        let mut v: Vec<GroupOut> = Vec::new();
        v.push(o);
        v
    } else {
        match fork_join(dispatch, tasks) {
            Ok(o) => o,
            Err(e) => return Err(e),
        }
    };
    let mut outs = outs;
    let ghost ov = outs@;
    let mut groups: Vec<MapGroup> = Vec::new();
    let mut u: usize = 0;
    while u < ng
        invariant
            u <= ng, ng == shape.ngroups, ov.len() == ng, outs@ == ov.subrange(u as int, ng as int), tv.len() == ng,
            forall|w: int| 0 <= w < ng ==> #[trigger] tv[w].post(ov[w]),
            forall|w: int| 0 <= w < ng ==> (#[trigger] tv[w]).shape == shape && tv[w].gi == w && tv[w].f@ == f,
            groups@.len() == u,
            forall|w: int| 0 <= w < u ==> group_ok(shape, #[trigger] groups@[w], w, f),
        decreases ng - u,
    {
        let o = outs.remove(0);
        proof {
            assert(o == ov[u as int]);
            assert(outs@ =~= ov.subrange(u as int + 1, ng as int));
        }
        let GroupOut { group, ok } = o;
        if !ok {
            return Ok(None);
        }
        proof { assert(tv[u as int].post(ov[u as int])); }
        groups.push(group);
        u = u + 1;
    }
    let m = CodeMap { shape, groups };
    proof {
        assert forall|k: i64| #[trigger] listed(f, k) implies f(k) < ABSENT - 1 by {}
    }
    Ok(Some(m))
}

} // verus!
