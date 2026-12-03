//! A read-only set of `i64` keys for membership probes from worker threads: the keys in a vector (a key's slot is
//! its index), two bit filters that answer "certainly not in the set" for almost every other key, and an exact slot
//! lookup through open-addressing hash tables. No property of the key values is assumed: any order, any spread.
//!
//! Layout and invariant (`keyset_wf`), with `h = khash(k)` the 64-bit multiplicative hash of a key:
//! - the filters (only when `filtered`: at most `FILTER_MAX_KEYS` keys, so that they reject most probes), sized by
//!   the key count: `2^fb` words for `f1` with `fb` the smallest in `MIN_FILTER_BITS..=MAX_FILTER_BITS` that gives
//!   at least 32 bits per key up to 512 KiB (32 KiB, in L1, up to 8192 keys; 128 KiB for 20000 keys), then at
//!   least 16 bits per key (up to 32 MiB):
//!   `f1`, one bit per key: bit `h % 64` of word `h >> (64 - fb)` (`f1_has`), one `bt` per probe;
//!   `f2`, `2^(fb - 1)` words, two bits per key in one word: bits `(h >> 6) % 64` and `(h >> 12) % 64` of word
//!   `(h >> 20) % 2^(fb - 1)` (`f2_has`; hash bits that `f1` does not use, so the filters reject independently),
//!   probed only by keys that pass `f1`. Every key passes both (`may_have`).
//! - `2^jb` sub-tables (`subs`); key `k` belongs to sub-table `key_part(k)`, the top `jb` bits of `h`. Sub-table `j`
//!   has `tl` entries of two `i64`s each in `tab` (key, slot + 1; 0 marks an empty entry); a key's home entry is
//!   `(h << jb) >> hs` (below `2^(64 - hs) <= tl`); linear probing upward without wrap-around: every entry from a
//!   stored key's home up to its entry is occupied (`entry_ok`). A sub-table has at least twice as many home entries
//!   as keys of its partition (counted when it is built), so probe runs stay short for keys spread by the hash. A
//!   key whose run would pass the last entry goes to the sub-table's overflow list `ovf` (searched after the table;
//!   empty unless the hash clusters). Every key of partition `j` is stored in sub-table `j` (`sub_ok`).
//! - many keys: the sub-tables are built in parallel tasks, each reading all keys and inserting its partition's.
//! - dense keys (`dense::dense_fits`: the keys span fewer than 32 offsets per key): no filters and no sub-tables; a
//!   bitmap and a slot table over the key range (`dense`), exact for phase A and one entry per hit for the slot.
use vstd::prelude::*;
use std::sync::Arc;
use crate::agent::common::bits::bit;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::agent::common::dense::*;

verus! {

/// The first filter has `2^fb` words, `MIN_FILTER_BITS <= fb <= MAX_FILTER_BITS` (32 KiB to 32 MiB); the second
/// half as many.
pub const MIN_FILTER_BITS: u64 = 12;
pub const MAX_FILTER_BITS: u64 = 22;
/// Up to this size (512 KiB) the first filter gets 32 bits per key, beyond it 16.
pub const L2_FILTER_BITS: u64 = 16;
/// Multiplier of the key hash (a 64-bit odd constant).
pub const HMUL: u64 = 0x9E3779B97F4A7C15;
/// A sub-table has at least `2^MIN_TABLE_BITS` home entries.
pub const MIN_TABLE_BITS: u64 = 6;
/// At most `2^MAX_PART_BITS` sub-tables.
pub const MAX_PART_BITS: u64 = 6;
/// The filters are built up to this many keys (beyond it the largest would pass a large share of the probes: 32
/// bits per key in `f1` at the limit, fewer above).
pub const FILTER_MAX_KEYS: usize = 8388608;
/// The sub-tables are built in parallel from this many keys on.
pub const PAR_BUILD_KEYS: usize = 65536;

/// The 64-bit hash of a key.
pub open spec fn khash(k: i64) -> u64 { (k as u64).wrapping_mul(HMUL) }

/// The first filter's word of a hash (its top `fb` bits) and bit (its low 6 bits).
pub open spec fn f1_word(h: u64, fb: u64) -> u64 { h >> sub(64u64, fb) }
pub open spec fn f1_bit(h: u64) -> u64 { h & 63u64 }

/// Key `k`'s bit is set in the first filter.
pub open spec fn f1_has(f1: Seq<u64>, fb: u64, k: i64) -> bool {
    bit(f1[f1_word(khash(k), fb) as int], f1_bit(khash(k)))
}

/// The second filter's word of a hash (bits `20..20 + fb - 1`) and its two bits (positions `(h >> 6) % 64`,
/// `(h >> 12) % 64`).
pub open spec fn f2_word(h: u64, fb: u64) -> u64 { (h >> 20u64) & sub(1u64 << sub(fb, 1u64), 1u64) }
pub open spec fn f2_mask(h: u64) -> u64 { (1u64 << ((h >> 6u64) & 63u64)) | (1u64 << ((h >> 12u64) & 63u64)) }

/// Both of key `k`'s bits are set in the second filter.
pub open spec fn f2_has(f2: Seq<u64>, fb: u64, k: i64) -> bool {
    f2[f2_word(khash(k), fb) as int] & f2_mask(khash(k)) == f2_mask(khash(k))
}

/// Key `k` passes both filters.
pub open spec fn may_have(f1: Seq<u64>, f2: Seq<u64>, fb: u64, k: i64) -> bool {
    f1_has(f1, fb, k) && f2_has(f2, fb, k)
}

/// The home entry of key `k` in a table with shift `hs`.
pub open spec fn home(k: i64, jb: u64, hs: u64) -> int { ((khash(k) << jb) >> hs) as int }

/// Entry `p` of the table: its key and its slot code (slot + 1, or 0 when empty).
pub open spec fn ekey(tab: Seq<i64>, p: int) -> i64 { tab[2 * p] }
pub open spec fn ecode(tab: Seq<i64>, p: int) -> i64 { tab[2 * p + 1] }

/// Occupied entry `p` holds a slot whose key is the entry's key, at or above the key's home, and every entry from
/// the home up to `p` is occupied.
pub open spec fn entry_ok(keys: Seq<i64>, tab: Seq<i64>, jb: u64, hs: u64, p: int) -> bool {
    &&& 1 <= ecode(tab, p) <= keys.len()
    &&& keys[ecode(tab, p) - 1] == ekey(tab, p)
    &&& home(ekey(tab, p), jb, hs) <= p
    &&& forall|q: int| home(ekey(tab, p), jb, hs) <= q < p ==> #[trigger] ecode(tab, q) != 0
}

/// Slot `s` is in the table or in the overflow list.
pub open spec fn stored(keys: Seq<i64>, tab: Seq<i64>, tl: int, ovf: Seq<usize>, s: int) -> bool {
    ||| exists|p: int| 0 <= p < tl && #[trigger] ecode(tab, p) == s + 1 && ekey(tab, p) == keys[s]
    ||| exists|j: int| 0 <= j < ovf.len() && #[trigger] ovf[j] == s
}

/// The table's invariant over the keys `keys`.
pub open spec fn table_ok(keys: Seq<i64>, tab: Seq<i64>, tl: int, jb: u64, hs: u64, ovf: Seq<usize>) -> bool {
    &&& tab.len() == 2 * tl
    &&& hs < 64
    &&& (0xFFFF_FFFF_FFFF_FFFFu64 >> hs) < tl
    &&& forall|p: int| 0 <= p < tl && #[trigger] ecode(tab, p) != 0 ==> entry_ok(keys, tab, jb, hs, p)
    &&& forall|p: int| 0 <= p < tl ==> #[trigger] ecode(tab, p) >= 0
    &&& forall|j: int| 0 <= j < ovf.len() ==> #[trigger] ovf[j] < keys.len()
}

/// One sub-table: the keys of one partition (`key_part`), in a table of `tl` entries with home shift `hs`, and an
/// overflow list.
pub struct SubTable {
    /// Entry `p` is `tab[2p]` (key) and `tab[2p + 1]` (slot + 1, 0 when empty).
    pub tab: Vec<i64>,
    pub tl: usize,
    pub hs: u64,
    pub ovf: Vec<usize>,
}

/// A key set.
pub struct KeySet {
    pub keys: Arc<Vec<i64>>,
    pub n: usize,
    /// The filters hold every key (built only for at most `FILTER_MAX_KEYS` keys).
    pub filtered: bool,
    /// The first filter has `2^fb` words, the second `2^(fb - 1)`.
    pub fb: u64,
    pub f1: Vec<u64>,
    pub f2: Vec<u64>,
    /// `2^jb` sub-tables; a key's partition is the top `jb` bits of its hash.
    pub jb: u64,
    pub subs: Vec<SubTable>,
    /// Dense keys: the range `kmin..=kmax` in pieces of `2^ps` offsets (`dense::dense_ok`); then not `filtered` and
    /// no sub-tables.
    pub dense: bool,
    pub kmin: i64,
    pub kmax: i64,
    pub ps: u64,
    pub pcs: Vec<DPiece>,
}

/// The partition of key `k` among `2^jb` sub-tables: the top `jb` bits of its hash.
pub open spec fn key_part(k: i64, jb: u64) -> int {
    if jb == 0 { 0 } else { (khash(k) >> sub(64u64, jb)) as int }
}

/// Sub-table `st` is well formed and holds every key of partition `j`.
pub open spec fn sub_ok(keys: Seq<i64>, st: &SubTable, jb: u64, j: int) -> bool {
    &&& table_ok(keys, st.tab@, st.tl as int, jb, st.hs, st.ovf@)
    &&& 2 * st.tl <= usize::MAX
    &&& forall|s: int| 0 <= s < keys.len() && key_part(keys[s], jb) == j ==> #[trigger] stored(keys, st.tab@, st.tl as int, st.ovf@, s)
}

/// The filters hold every key.
pub open spec fn filters_ok(keys: Seq<i64>, f1: Seq<u64>, f2: Seq<u64>, fb: u64) -> bool {
    &&& MIN_FILTER_BITS <= fb <= MAX_FILTER_BITS
    &&& f1.len() == (1u64 << fb) as int && f2.len() == (1u64 << sub(fb, 1u64)) as int
    &&& forall|s: int| 0 <= s < keys.len() ==> may_have(f1, f2, fb, #[trigger] keys[s])
}

/// The key set's invariant.
pub open spec fn keyset_wf(ks: &KeySet) -> bool {
    &&& ks.n == ks.keys@.len()
    &&& ks.filtered ==> filters_ok(ks.keys@, ks.f1@, ks.f2@, ks.fb)
    &&& ks.dense ==> !ks.filtered && dense_ok(ks.keys@, ks.kmin, ks.kmax, ks.ps, ks.pcs@)
    &&& !ks.dense ==> ks.jb <= MAX_PART_BITS
    &&& !ks.dense ==> ks.subs@.len() == (1u64 << ks.jb) as int
    &&& !ks.dense ==> forall|j: int| 0 <= j < ks.subs@.len() ==> sub_ok(ks.keys@, #[trigger] &ks.subs@[j], ks.jb, j)
}

/// Key `k` is in the set.
pub open spec fn contains_key(keys: Seq<i64>, k: i64) -> bool {
    exists|s: int| 0 <= s < keys.len() && #[trigger] keys[s] == k
}

// ------------------------------------------------------------------------------------------------ bit facts

/// The filter word indexes are inside the filters.
pub proof fn lemma_words(h: u64, fb: u64)
    requires MIN_FILTER_BITS <= fb <= MAX_FILTER_BITS,
    ensures f1_word(h, fb) < (1u64 << fb), f2_word(h, fb) < (1u64 << sub(fb, 1u64)), f1_bit(h) < 64,
        (1u64 << fb) as int == 2 * (1u64 << sub(fb, 1u64)) as int, (1u64 << fb) <= 0x40_0000u64,
{
    assert((12u64 <= fb && fb <= 22u64) ==> h >> sub(64u64, fb) < (1u64 << fb)) by (bit_vector);
    assert((12u64 <= fb && fb <= 22u64) ==> (h >> 20u64) & sub(1u64 << sub(fb, 1u64), 1u64) < (1u64 << sub(fb, 1u64))) by (bit_vector);
    assert(h & 63u64 < 64u64) by (bit_vector);
    assert((12u64 <= fb && fb <= 22u64) ==> (1u64 << fb) == 2u64 * (1u64 << sub(fb, 1u64)) && (1u64 << fb) <= 0x40_0000u64) by (bit_vector);
}

/// The first filter's word masked by its length minus one is itself (the mask lets the compiler drop the bounds
/// check of the probe).
pub proof fn lemma_word_masked(h: u64, fb: u64)
    requires MIN_FILTER_BITS <= fb <= MAX_FILTER_BITS,
    ensures (h >> sub(64u64, fb)) & sub(1u64 << fb, 1u64) == f1_word(h, fb),
        (h >> 20u64) & sub(1u64 << sub(fb, 1u64), 1u64) == f2_word(h, fb),
{
    assert((12u64 <= fb && fb <= 22u64) ==> (h >> sub(64u64, fb)) & sub(1u64 << fb, 1u64) == h >> sub(64u64, fb)) by (bit_vector);
}

/// Setting bit `t` of a word: bit `t` is set and every set bit stays set.
pub proof fn lemma_or_bit(w: u64, t: u64, u: u64)
    requires t < 64, u < 64,
    ensures bit(w | (1u64 << t), t), bit(w, u) ==> bit(w | (1u64 << t), u),
{
    assert(t < 64 ==> ((w | (1u64 << t)) >> t) & 1u64 == 1u64) by (bit_vector);
    assert((u < 64 && (w >> u) & 1u64 == 1u64) ==> ((w | (1u64 << t)) >> u) & 1u64 == 1u64) by (bit_vector);
}

/// Setting a mask keeps every mask that was set.
pub proof fn lemma_or_keeps(w: u64, m: u64, m2: u64)
    requires w & m2 == m2,
    ensures (w | m) & m2 == m2,
{
    assert(w & m2 == m2 ==> (w | m) & m2 == m2) by (bit_vector);
}

/// A word with a mask set has it.
pub proof fn lemma_or_has(w: u64, m: u64)
    ensures (w | m) & m == m,
{
    assert((w | m) & m == m) by (bit_vector);
}

/// A shifted hash is at most the shifted largest word.
pub proof fn lemma_home_max(h: u64, hs: u64)
    ensures h >> hs <= 0xFFFF_FFFF_FFFF_FFFFu64 >> hs,
{
    assert(h >> hs <= 0xFFFF_FFFF_FFFF_FFFFu64 >> hs) by (bit_vector);
}

/// With `hs = 64 - b`, the largest home is `2^b - 1`.
pub proof fn lemma_home_bound(b: u64)
    requires 1 <= b <= 63,
    ensures (0xFFFF_FFFF_FFFF_FFFFu64 >> sub(64u64, b)) == sub(1u64 << b, 1),
{
    assert(1 <= b && b <= 63 ==> (0xFFFF_FFFF_FFFF_FFFFu64 >> sub(64u64, b)) == sub(1u64 << b, 1)) by (bit_vector);
}

// ------------------------------------------------------------------------------------------------ building

/// The filter positions of a key, as the specification computes them: first-filter word and bit, second-filter
/// word and mask.
#[inline(always)]
pub fn key_probe(k: i64, s1: u64, m2: u64, Ghost(fb): Ghost<u64>) -> (r: (usize, u64, usize, u64))
    requires MIN_FILTER_BITS <= fb <= MAX_FILTER_BITS, s1 == sub(64u64, fb), m2 == sub(1u64 << sub(fb, 1u64), 1u64),
    ensures
        r.0 as int == f1_word(khash(k), fb) as int, r.0 < (1u64 << fb), r.1 == f1_bit(khash(k)), r.1 < 64,
        r.2 as int == f2_word(khash(k), fb) as int, r.2 < (1u64 << sub(fb, 1u64)), r.3 == f2_mask(khash(k)),
    no_unwind
{
    let h = (k as u64).wrapping_mul(HMUL);
    proof { lemma_words(h, fb); }
    let b1 = h & 63u64;
    let b2 = (h >> 6u64) & 63u64;
    let b3 = (h >> 12u64) & 63u64;
    assert(b2 < 64u64) by (bit_vector) requires b2 == (h >> 6u64) & 63u64;
    assert(b3 < 64u64) by (bit_vector) requires b3 == (h >> 12u64) & 63u64;
    ((h >> s1) as usize, b1, ((h >> 20u64) & m2) as usize, (1u64 << b2) | (1u64 << b3))
}

/// The home entry of a key in a sub-table (`(khash(k) << jb) >> hs`).
#[inline(always)]
fn home_of(k: i64, jb: u64, hs: u64, tl: usize) -> (p: usize)
    requires jb < 64, hs < 64, (0xFFFF_FFFF_FFFF_FFFFu64 >> hs) < tl,
    ensures p as int == home(k, jb, hs), p < tl,
    no_unwind
{
    let h = (k as u64).wrapping_mul(HMUL) << jb;
    proof { lemma_home_max(h, hs); }
    let p = h >> hs;
    assert(p < tl as u64);
    p as usize
}

/// Writing entry `p` leaves every other entry as it was.
proof fn lemma_other_entries(t0: Seq<i64>, t1: Seq<i64>, tl: int, p: int, k: i64, c1: i64)
    requires t0.len() == 2 * tl, 0 <= p < tl, t1 == t0.update(2 * p, k).update(2 * p + 1, c1),
    ensures
        ekey(t1, p) == k && ecode(t1, p) == c1,
        forall|q: int| 0 <= q < tl && q != p ==> #[trigger] ekey(t1, q) == ekey(t0, q) && ecode(t1, q) == ecode(t0, q),
{
    assert forall|q: int| 0 <= q < tl && q != p implies #[trigger] ekey(t1, q) == ekey(t0, q) && ecode(t1, q) == ecode(t0, q) by {
        assert(2 * q != 2 * p && 2 * q != 2 * p + 1 && 2 * q + 1 != 2 * p && 2 * q + 1 != 2 * p + 1);
    }
}

/// Writing key `k` (slot `s`, code `c1 = s + 1`) into the empty entry `p`, the first empty entry from `k`'s home:
/// the table stays well formed.
proof fn lemma_set_entry(keys: Seq<i64>, t0: Seq<i64>, t1: Seq<i64>, tl: int, jb: u64, hs: u64, ovf: Seq<usize>, p: int, k: i64,
    s: int, c1: i64)
    requires
        table_ok(keys, t0, tl, jb, hs, ovf), 0 <= p < tl, ecode(t0, p) == 0,
        home(k, jb, hs) <= p, forall|q: int| home(k, jb, hs) <= q < p ==> #[trigger] ecode(t0, q) != 0,
        0 <= s < keys.len(), keys[s] == k, c1 as int == s + 1,
        t1 == t0.update(2 * p, k).update(2 * p + 1, c1),
    ensures
        table_ok(keys, t1, tl, jb, hs, ovf),
{
    lemma_other_entries(t0, t1, tl, p, k, c1);
    assert forall|q: int| 0 <= q < tl && #[trigger] ecode(t1, q) != 0 implies entry_ok(keys, t1, jb, hs, q) by {
        if q != p {
            assert(entry_ok(keys, t0, jb, hs, q));
            assert forall|u: int| home(ekey(t1, q), jb, hs) <= u < q implies #[trigger] ecode(t1, u) != 0 by {
                assert(ecode(t0, u) != 0);
            }
        } else {
            assert forall|u: int| home(ekey(t1, q), jb, hs) <= u < q implies #[trigger] ecode(t1, u) != 0 by {
                assert(ecode(t0, u) != 0);
            }
        }
    }
    assert forall|q: int| 0 <= q < tl implies #[trigger] ecode(t1, q) >= 0 by {}
}

/// After that write, slot `s` is stored and every stored slot stays stored.
proof fn lemma_set_stored(keys: Seq<i64>, t0: Seq<i64>, t1: Seq<i64>, tl: int, ovf: Seq<usize>, p: int, k: i64, s: int, c1: i64)
    requires
        t0.len() == 2 * tl, 0 <= p < tl, ecode(t0, p) == 0,
        0 <= s < keys.len(), keys[s] == k, c1 as int == s + 1,
        t1 == t0.update(2 * p, k).update(2 * p + 1, c1),
    ensures
        stored(keys, t1, tl, ovf, s),
        forall|t: int| 0 <= t && #[trigger] stored(keys, t0, tl, ovf, t) ==> stored(keys, t1, tl, ovf, t),
{
    lemma_other_entries(t0, t1, tl, p, k, c1);
    assert forall|t: int| 0 <= t && #[trigger] stored(keys, t0, tl, ovf, t) implies stored(keys, t1, tl, ovf, t) by {
        if exists|q: int| 0 <= q < tl && #[trigger] ecode(t0, q) == t + 1 && ekey(t0, q) == keys[t] {
            let q = choose|q: int| 0 <= q < tl && #[trigger] ecode(t0, q) == t + 1 && ekey(t0, q) == keys[t];
            assert(t + 1 != 0);
            assert(q != p);
            assert(ecode(t1, q) == t + 1 && ekey(t1, q) == keys[t]);
        }
    }
}

/// Insert slot `s` (key `keys[s]`) into the table: at the first empty entry from its home, or into the overflow
/// list when the run reaches the last entry.
fn table_insert(tab: &mut Vec<i64>, tl: usize, jb: u64, hs: u64, ovf: &mut Vec<usize>, k: i64, s: usize, Ghost(keys): Ghost<Seq<i64>>)
    requires
        table_ok(keys, old(tab)@, tl as int, jb, hs, old(ovf)@), s < keys.len(), keys[s as int] == k, 2 * tl <= usize::MAX,
        jb < 64,
    ensures
        table_ok(keys, final(tab)@, tl as int, jb, hs, final(ovf)@),
        stored(keys, final(tab)@, tl as int, final(ovf)@, s as int),
        forall|t: int| 0 <= t && #[trigger] stored(keys, old(tab)@, tl as int, old(ovf)@, t) ==> stored(keys, final(tab)@, tl as int, final(ovf)@, t),
{
    let ghost t0 = tab@;
    let ghost o0 = ovf@;
    let h0 = home_of(k, jb, hs, tl);
    let mut p = h0;
    while p < tl && tab[2 * p + 1] != 0
        invariant
            table_ok(keys, t0, tl as int, jb, hs, o0), tab@ == t0, ovf@ == o0, 2 * tl <= usize::MAX, jb < 64,
            h0 as int == home(k, jb, hs), h0 <= p, p <= tl,
            forall|q: int| h0 <= q < p ==> #[trigger] ecode(t0, q) != 0,
        decreases tl - p,
    {
        p = p + 1;
    }
    if p < tl && (s as u64) < 0x7FFF_FFFF_FFFF_FFFFu64 {
        let ghost c1 = ((s as u64) + 1) as i64;
        tab.set(2 * p, k);
        tab.set(2 * p + 1, ((s as u64) + 1) as i64);
        proof {
            assert(c1 as int == s + 1);
            assert(tab@ == t0.update(2 * p as int, k).update(2 * p + 1, c1));
            lemma_set_entry(keys, t0, tab@, tl as int, jb, hs, o0, p as int, k, s as int, c1);
            lemma_set_stored(keys, t0, tab@, tl as int, o0, p as int, k, s as int, c1);
        }
    } else {
        ovf.push(s);
        proof {
            let o1 = ovf@;
            assert(o1[o0.len() as int] == s);
            assert(stored(keys, t0, tl as int, o1, s as int));
            assert forall|t: int| 0 <= t && #[trigger] stored(keys, t0, tl as int, o0, t) implies stored(keys, t0, tl as int, o1, t) by {
                if exists|j: int| 0 <= j < o0.len() && #[trigger] o0[j] == t {
                    let j = choose|j: int| 0 <= j < o0.len() && #[trigger] o0[j] == t;
                    assert(o1[j] == t);
                }
            }
            assert forall|j: int| 0 <= j < o1.len() implies #[trigger] o1[j] < keys.len() by {
                if j < o0.len() { assert(o1[j] == o0[j]); }
            }
        }
    }
}
/// The partition of a key.
#[inline(always)]
fn part_index(k: i64, jb: u64) -> (j: usize)
    requires jb <= MAX_PART_BITS,
    ensures j as int == key_part(k, jb), (j as int) < (1u64 << jb) as int,
    no_unwind
{
    if jb == 0 {
        proof { assert(1u64 << 0u64 == 1u64) by (bit_vector); }
        return 0;
    }
    let h = (k as u64).wrapping_mul(HMUL);
    assert(h == khash(k));
    let sh = 64 - jb;
    assert(sh == sub(64u64, jb));
    let x = h >> sh;
    assert(1 <= jb <= 6 ==> h >> sub(64u64, jb) < (1u64 << jb)) by (bit_vector);
    assert(jb <= 6 ==> (1u64 << jb) <= 64u64) by (bit_vector);
    x as usize
}

// ------------------------------------------------------------------------------------------------ the filters

/// Both filters holding the keys `keys` (calling thread).
fn build_filters(keys: &Vec<i64>, fb: u64) -> (r: (Vec<u64>, Vec<u64>))
    requires MIN_FILTER_BITS <= fb <= MAX_FILTER_BITS,
    ensures filters_ok(keys@, r.0@, r.1@, fb),
{
    proof { lemma_words(0, fb); }
    let s1 = 64 - fb;
    let m2w = (1u64 << (fb - 1)) - 1;
    let mut f1 = vec![0u64; (1u64 << fb) as usize];
    let mut f2 = vec![0u64; (1u64 << (fb - 1)) as usize];
    let n = keys.len();
    let mut s: usize = 0;
    while s < n
        invariant
            MIN_FILTER_BITS <= fb <= MAX_FILTER_BITS, s1 == sub(64u64, fb), m2w == sub(1u64 << sub(fb, 1u64), 1u64),
            n == keys@.len(), s <= n, f1@.len() == (1u64 << fb) as int, f2@.len() == (1u64 << sub(fb, 1u64)) as int,
            forall|t: int| 0 <= t < s ==> may_have(f1@, f2@, fb, #[trigger] keys@[t]),
        decreases n - s,
    {
        let k = keys[s];
        let (w1, b1, w2, m2) = key_probe(k, s1, m2w, Ghost(fb));
        let ghost f10 = f1@;
        let ghost f20 = f2@;
        let old1 = f1[w1];
        f1.set(w1, old1 | (1u64 << b1));
        let old2 = f2[w2];
        f2.set(w2, old2 | m2);
        proof {
            lemma_or_bit(old1, b1, 0);
            lemma_or_has(old2, m2);
            assert forall|t: int| 0 <= t < s + 1 implies may_have(f1@, f2@, fb, #[trigger] keys@[t]) by {
                let kt = keys@[t];
                if t < s {
                    assert(may_have(f10, f20, fb, kt));
                    let h2 = khash(kt);
                    lemma_words(h2, fb);
                    if f1_word(h2, fb) as int == w1 as int {
                        lemma_or_bit(old1, b1, f1_bit(h2));
                    }
                    if f2_word(h2, fb) as int == w2 as int {
                        lemma_or_keeps(old2, m2, f2_mask(h2));
                    }
                }
            }
        }
        s = s + 1;
    }
    (f1, f2)
}

// ------------------------------------------------------------------------------------------------ the sub-tables

/// The sub-table of partition `j`: counts the partition's keys, sizes the table to `2^b > 2 * count` home entries
/// (`b >= MIN_TABLE_BITS`) plus `count` spare entries above them, then inserts them.
pub fn build_sub(keys: &Vec<i64>, jb: u64, j: usize) -> (st: SubTable)
    requires jb <= MAX_PART_BITS,
    ensures sub_ok(keys@, &st, jb, j as int),
{
    let n = keys.len();
    let mut cnt: usize = 0;
    let mut s: usize = 0;
    while s < n
        invariant n == keys@.len(), s <= n, cnt <= s, jb <= MAX_PART_BITS,
        decreases n - s,
    {
        if part_index(keys[s], jb) == j {
            cnt = cnt + 1;
        }
        s = s + 1;
    }
    // the home entries: the smallest power of two 2^b > 2 * cnt with b >= MIN_TABLE_BITS (b <= 62)
    let mut b: u64 = MIN_TABLE_BITS;
    let mut homes: usize = 64;
    proof { assert(1u64 << 6u64 == 64u64) by (bit_vector); }
    while homes / 2 <= cnt && b < 62 && homes <= usize::MAX / 4
        invariant MIN_TABLE_BITS <= b <= 62, homes as u64 == 1u64 << b, homes <= usize::MAX / 2,
        decreases 62 - b,
    {
        proof { assert(b < 62 ==> (1u64 << b) * 2u64 == 1u64 << add(b, 1u64)) by (bit_vector); }
        homes = homes * 2;
        b = b + 1;
    }
    let tl: usize = if cnt <= usize::MAX / 4 && homes <= usize::MAX / 4 { homes + cnt } else { homes };
    let hs: u64 = 64 - b;
    proof {
        lemma_home_bound(b);
        assert(1 <= b <= 62 ==> sub(1u64 << b, 1) < (1u64 << b)) by (bit_vector);
    }
    let mut tab: Vec<i64> = vec![0i64; 2 * tl];
    let mut ovf: Vec<usize> = Vec::new();
    let ghost ks = keys@;
    proof {
        assert forall|p: int| 0 <= p < tl implies #[trigger] ecode(tab@, p) == 0 by {
            assert(vstd::pervasive::cloned(0i64, tab@[2 * p + 1]));
        }
    }
    let mut s: usize = 0;
    while s < n
        invariant
            n == ks.len(), keys@ == ks, s <= n, jb <= MAX_PART_BITS,
            table_ok(ks, tab@, tl as int, jb, hs, ovf@), 2 * tl <= usize::MAX,
            forall|t: int| 0 <= t < s && key_part(ks[t], jb) == j ==> #[trigger] stored(ks, tab@, tl as int, ovf@, t),
        decreases n - s,
    {
        let k = keys[s];
        if part_index(k, jb) == j {
            let ghost t0 = tab@;
            let ghost o0 = ovf@;
            table_insert(&mut tab, tl, jb, hs, &mut ovf, k, s, Ghost(ks));
            proof {
                assert forall|t: int| 0 <= t < s + 1 && key_part(ks[t], jb) == j implies #[trigger] stored(ks, tab@, tl as int, ovf@, t) by {
                    if t < s { assert(stored(ks, t0, tl as int, o0, t)); }
                }
            }
        }
        s = s + 1;
    }
    SubTable { tab, tl, hs, ovf }
}

/// One task: the sub-table of partition `j`.
pub struct SubTask {
    pub keys: Arc<Vec<i64>>,
    pub jb: u64,
    pub j: usize,
}

impl WorkerTask for SubTask {
    type Output = SubTable;

    open spec fn pre(&self) -> bool {
        self.jb <= MAX_PART_BITS
    }

    open spec fn post(&self, out: SubTable) -> bool {
        sub_ok(self.keys@, &out, self.jb, self.j as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        let j = self.j as u64;
        (j, if j < 0xFFFF_FFFF_FFFF_FFFFu64 { j + 1 } else { j })
    }

    fn run(self) -> (out: SubTable) {
        build_sub(&*self.keys, self.jb, self.j)
    }
}

/// The key set of `keys`: the filters when there are at most `FILTER_MAX_KEYS` keys; one sub-table built on the
/// calling thread for fewer than `PAR_BUILD_KEYS` keys (or one worker), else one sub-table per partition (about one
/// per worker), built in parallel.
pub fn keyset_build(keys: Vec<i64>, workers: usize, dispatch: &mut Dispatch) -> (r: Result<KeySet, WorkerFailure>)
    requires 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(ks) ==> keyset_wf(&ks) && ks.keys@ == keys@,
{
    let n = keys.len();
    // dense keys: the bitmap and slot table over their range
    match dense_fits(&keys) {
        Some((kmin, kmax)) => {
            let keys = Arc::new(keys);
            let (ps, pcs) = match dense_build(&keys, kmin, kmax, workers, dispatch) {
                Ok(x) => x,
                Err(e) => { return Err(e); },
            };
            return Ok(KeySet { keys, n, filtered: false, fb: MIN_FILTER_BITS, f1: Vec::new(), f2: Vec::new(), jb: 0,
                subs: Vec::new(), dense: true, kmin, kmax, ps, pcs });
        },
        None => {},
    }
    let filtered = n <= FILTER_MAX_KEYS;
    // the filter size: at least 32 bits of `f1` per key (`n <= 2^(fb + 1)`) up to `L2_FILTER_BITS` (512 KiB, which
    // stays in L2 with the second filter); beyond, at least 16 bits per key (`n <= 2^(fb + 2)`), within the bounds
    let mut fb: u64 = MIN_FILTER_BITS;
    while fb < MAX_FILTER_BITS && n > (1usize << (if fb < L2_FILTER_BITS { fb + 1 } else { fb + 2 }))
        invariant MIN_FILTER_BITS <= fb <= MAX_FILTER_BITS,
        decreases MAX_FILTER_BITS - fb,
    {
        fb = fb + 1;
    }
    let (f1, f2) = if filtered { build_filters(&keys, fb) } else { (Vec::new(), Vec::new()) };
    // the partition bits: the largest jb <= MAX_PART_BITS with 2^jb <= workers
    let mut jb: u64 = 0;
    if n >= PAR_BUILD_KEYS {
        while jb < MAX_PART_BITS && (2usize << jb) <= workers
            invariant jb <= MAX_PART_BITS,
            decreases MAX_PART_BITS - jb,
        {
            jb = jb + 1;
        }
    }
    let keys = Arc::new(keys);
    let np: usize = 1usize << jb;
    proof { assert(jb <= 6 ==> (1usize << jb) as int == (1u64 << jb) as int) by (bit_vector); }
    let subs: Vec<SubTable> = if jb == 0 {
        let st = build_sub(&*keys, 0, 0);
        let mut v: Vec<SubTable> = Vec::new();
        v.push(st);
        proof {
            assert(1u64 << 0u64 == 1u64) by (bit_vector);
            assert(v@[0] == st);
        }
        v
    } else {
        let mut tasks: Vec<SubTask> = Vec::new();
        let mut j: usize = 0;
        while j < np
            invariant
                j <= np, np as int == (1u64 << jb) as int, jb <= MAX_PART_BITS, tasks@.len() == j,
                forall|t: int| 0 <= t < j ==> (#[trigger] tasks@[t]).pre() && tasks@[t].j == t && tasks@[t].jb == jb
                    && tasks@[t].keys@ == keys@,
            decreases np - j,
        {
            tasks.push(SubTask { keys: keys.clone(), jb, j });
            j = j + 1;
        }
        let ghost tasks0 = tasks@;
        let outs = match fork_join(dispatch, tasks) {
            Ok(o) => o,
            Err(e) => { return Err(e); },
        };
        proof {
            assert forall|t: int| 0 <= t < np implies sub_ok(keys@, #[trigger] &outs@[t], jb, t) by {
                assert(tasks0[t].post(outs@[t]));
            }
        }
        outs
    };
    Ok(KeySet { keys, n, filtered, fb, f1, f2, jb, subs, dense: false, kmin: 0, kmax: 0, ps: MIN_PIECE_BITS, pcs: Vec::new() })
}

// ------------------------------------------------------------------------------------------------ probes

/// The slot of key `k`: the index holding it, or `None` when it is not in the set. Probes the sub-table of `k`'s
/// partition from `k`'s home up to the first empty entry, then its overflow list.
#[inline(always)]
pub fn find_slot(ks: &KeySet, k: i64) -> (r: Option<usize>)
    requires keyset_wf(ks),
    ensures
        r matches Some(s) ==> s < ks.n && ks.keys@[s as int] == k,
        r is None ==> !contains_key(ks.keys@, k),
    no_unwind
{
    let ghost keys = ks.keys@;
    if ks.dense {
        let r = dense_slot(&ks.pcs, ks.kmin, ks.kmax, ks.ps, k, Ghost(keys));
        proof {
            if r is None {
                assert forall|s: int| 0 <= s < keys.len() implies #[trigger] keys[s] != k by {}
            }
        }
        return r;
    }
    let j = part_index(k, ks.jb);
    let st = &ks.subs[j];
    let ghost tab = st.tab@;
    let tl = st.tl;
    let jb = ks.jb;
    let hs = st.hs;
    proof { assert(sub_ok(keys, &ks.subs@[j as int], jb, j as int)); }
    let h0 = home_of(k, jb, hs, tl);
    let mut p = h0;
    while p < tl && st.tab[2 * p + 1] != 0 && st.tab[2 * p] != k
        invariant
            keyset_wf(ks), keys == ks.keys@, tab == st.tab@, tl == st.tl, hs == st.hs, jb == ks.jb, jb <= MAX_PART_BITS,
            table_ok(keys, tab, tl as int, jb, hs, st.ovf@), 2 * tl <= usize::MAX,
            h0 as int == home(k, jb, hs), h0 <= p, p <= tl,
            forall|q: int| h0 <= q < p ==> #[trigger] ecode(tab, q) != 0 && ekey(tab, q) != k,
        decreases tl - p,
    {
        p = p + 1;
    }
    if p < tl && st.tab[2 * p + 1] != 0 {
        // the loop stopped at an entry of k
        let c = st.tab[2 * p + 1];
        proof { assert(entry_ok(keys, tab, jb, hs, p as int)); }
        return Some((c - 1) as usize);
    }
    let ghost pe = p;
    // the sub-table holds no entry of k: an entry of k at q >= pe would need entry pe occupied (q > pe) or is entry pe
    proof {
        assert forall|q: int| 0 <= q < tl && #[trigger] ecode(tab, q) != 0 implies ekey(tab, q) != k by {
            if ekey(tab, q) == k {
                assert(entry_ok(keys, tab, jb, hs, q));
                if q >= pe {
                    assert(pe < tl);
                    assert(ecode(tab, pe as int) == 0);
                    if q > pe {
                        assert(ecode(tab, pe as int) != 0);
                    }
                }
            }
        }
    }
    let no = st.ovf.len();
    let mut i: usize = 0;
    while i < no
        invariant
            keyset_wf(ks), keys == ks.keys@, no == st.ovf@.len(), i <= no,
            table_ok(keys, tab, tl as int, jb, hs, st.ovf@),
            forall|u: int| 0 <= u < i ==> keys[#[trigger] st.ovf@[u] as int] != k,
        decreases no - i,
    {
        let s = st.ovf[i];
        if ks.keys[s] == k {
            return Some(s);
        }
        i = i + 1;
    }
    proof {
        assert forall|s: int| 0 <= s < keys.len() implies #[trigger] keys[s] != k by {
            if keys[s] == k {
                assert(key_part(keys[s], jb) == j);
                assert(stored(keys, tab, tl as int, st.ovf@, s));
                if exists|q: int| 0 <= q < tl && #[trigger] ecode(tab, q) == s + 1 && ekey(tab, q) == keys[s] {
                    let q = choose|q: int| 0 <= q < tl && #[trigger] ecode(tab, q) == s + 1 && ekey(tab, q) == keys[s];
                    assert(ecode(tab, q) != 0);
                } else {
                    let u = choose|u: int| 0 <= u < st.ovf@.len() && #[trigger] st.ovf@[u] == s;
                    assert(keys[st.ovf@[u] as int] != k);
                }
            }
        }
    }
    None
}

} // verus!
