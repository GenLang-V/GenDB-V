//! A probe map over a duplicate-free `i64` key column with one flag per row, built in parallel inside a call.
//!
//! `probe(m, k)` answers whether some row holds key `k` and, when one does, that row's flag (`probe_ok`), for every
//! key the map's filter passes (`passes`; a filter of all keys, or a bitmap of hashed keys the caller needs). A row's
//! flag comes from a `FlagSrc`: a bit of a bitmap by row, or whether the row's text value starts with the characters
//! of a literal (evaluated only for the rows the map needs). The layout (`KeyMap::mode`) is chosen from facts the
//! caller and `build_map_all` / `build_map_filtered` compute over the keys, never from constants of one data set:
//! - `POSITIONAL`: every row `a` holds `base + a` (checked over every row): the flag of row `k - base` from the source;
//! - `DENSE`: the keys span at most `DENSE_SPAN` values per row: the key offset `k - kmin` splits into a partition
//!   (`off >> sh`) and a place in it (`off & (2^sh - 1)`); each partition has a segment of word pairs (present bits,
//!   flag bits), 64 places per pair;
//! - `HASHED`: otherwise (or when only filtered keys are needed): the top bits of a 64-bit mix of the key pick a
//!   partition; each partition is a linear-probing table of (key, tag) slots without wrap-around (a probe walks up
//!   from its home slot; every occupied slot's walk from its home is occupied, `tab_sound`);
//! - `LINEAR`: a search over all keys for every probe; used only when a hash table could not be built or has no free
//!   slot: each table has as many slots past its home range as it has keys (up to 2^44 keys in one partition), and
//!   tables are built only where `usize` has 64 bits (`HashTask::run`).
//! DENSE and HASHED are built in two parallel steps: tasks over row ranges split the (key, flag) entries of the rows
//! whose key passes the filter by partition (`SplitTask`, which also checks the positional layout), then one task per
//! partition fills its segment (`DenseTask`) or its table (`HashTask`).
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::link::query::{TextView, text_wf, text_at};
use crate::spec::chars::is_cont;
use crate::agent::common::bits::*;
use crate::agent::common::like_prefix::starts_with_chars;
use crate::agent::common::tz::{tz64, tz_table_array, tz_table};

verus! {

pub const POSITIONAL: u8 = 1;
pub const DENSE: u8 = 2;
pub const HASHED: u8 = 3;
pub const LINEAR: u8 = 0;

/// Key values spanned per row up to which the keys use the DENSE layout (at most 2 * DENSE_SPAN bits per row); the
/// span is also at most 2^36 keys (segment indices stay below 2^31).
pub const DENSE_SPAN: u128 = 16;

// ------------------------------------------------------------------------------------------------ the meaning

/// The keys are pairwise distinct.
pub open spec fn keys_distinct(keys: Seq<i64>) -> bool {
    forall|i: int, j: int| 0 <= i < keys.len() && 0 <= j < keys.len() && i != j ==> keys[i] != keys[j]
}

/// Some row holds key `k`.
pub open spec fn has_key(keys: Seq<i64>, k: i64) -> bool {
    exists|a: int| 0 <= a < keys.len() && #[trigger] keys[a] == k
}

/// The flag of each row: bit `a` of `words`, or whether text value `a` (`offs`, `bytes`) starts with the characters
/// `lit` (`common::like_prefix::starts_with_chars`).
pub enum FlagSrc {
    Bits { words: Arc<Vec<u64>> },
    Prefix { offs: &'static [i64], bytes: &'static [u8], nb: usize, lit: Arc<Vec<u8>> },
}

pub open spec fn src_flag(src: FlagSrc, a: int) -> bool {
    match src {
        FlagSrc::Bits { words } => word_bit((*words)@, a),
        FlagSrc::Prefix { offs, bytes, nb, lit } => starts_with_chars(text_at(TextView { offsets: offs@, bytes: bytes@ }, a), (*lit)@),
    }
}

/// The source has a flag for each of `n` rows.
pub open spec fn src_wf(src: FlagSrc, n: int) -> bool {
    match src {
        FlagSrc::Bits { words } => n <= 64 * (*words)@.len(),
        FlagSrc::Prefix { offs, bytes, nb, lit } => text_wf(TextView { offsets: offs@, bytes: bytes@ }, n) && nb == bytes@.len(),
    }
}

/// A copy of the source (shares its words or literal).
pub fn src_copy(src: &FlagSrc) -> (r: FlagSrc)
    ensures r == *src,
{
    match src {
        FlagSrc::Bits { words } => FlagSrc::Bits { words: words.clone() },
        FlagSrc::Prefix { offs, bytes, nb, lit } => FlagSrc::Prefix { offs: *offs, bytes: *bytes, nb: *nb, lit: lit.clone() },
    }
}

/// The flag of row `a`.
#[inline(always)]
pub fn flag_of(src: &FlagSrc, a: usize, Ghost(n): Ghost<int>) -> (f: bool)
    requires src_wf(*src, n), a < n,
    ensures f == src_flag(*src, a as int),
    no_unwind
{
    match src {
        FlagSrc::Bits { words } => {
            (words[a / 64] >> ((a % 64) as u64)) & 1u64 == 1u64
        },
        FlagSrc::Prefix { offs, bytes, nb, lit } => text_starts(offs, bytes, *nb, a, &**lit, Ghost(n)),
    }
}

/// Whether text value `a` starts with the characters `lit`: its first bytes are `lit`, followed by its end or a byte
/// that is not a continuation byte.
fn text_starts(offs: &[i64], bytes: &[u8], nb: usize, a: usize, lit: &Vec<u8>, Ghost(n): Ghost<int>) -> (f: bool)
    requires text_wf(TextView { offsets: offs@, bytes: bytes@ }, n), a < n, nb == bytes@.len(),
    ensures f == starts_with_chars(text_at(TextView { offsets: offs@, bytes: bytes@ }, a as int), lit@),
    no_unwind
{
    let ghost t = TextView { offsets: offs@, bytes: bytes@ };
    proof { assert(0 <= t.offsets[a as int] <= t.offsets[a + 1] <= t.bytes.len()); assert(t.bytes.len() == nb); }
    let s = offs[a] as usize;
    let e = offs[a + 1] as usize;
    let ghost v = text_at(t, a as int);
    assert(v == bytes@.subrange(s as int, e as int));
    let m = lit.len();
    if e - s < m {
        return false;
    }
    let mut i: usize = 0;
    while i < m
        invariant
            i <= m, m == lit@.len(), s + m <= e, e <= bytes@.len(), v == bytes@.subrange(s as int, e as int),
            v == text_at(TextView { offsets: offs@, bytes: bytes@ }, a as int), v.len() == e - s,
            forall|q: int| 0 <= q < i ==> #[trigger] v[q] == lit@[q],
        decreases m - i,
    {
        if bytes[s + i] != lit[i] {
            proof {
                assert(v[i as int] != lit@[i as int]);
                assert(v.subrange(0, m as int)[i as int] == v[i as int]);
                if v.subrange(0, m as int) == lit@ {
                    assert(v.subrange(0, m as int)[i as int] == lit@[i as int]);
                }
                assert(!starts_with_chars(v, lit@));
            }
            return false;
        }
        i = i + 1;
    }
    proof { assert(v.subrange(0, m as int) =~= lit@); }
    if e - s == m {
        return true;
    }
    let x = bytes[s + m];
    assert(v[m as int] == x);
    !(0x80u8 <= x && x < 0xC0u8)
}

/// Whether the bytes `s..e` start with the characters `lit`, without a branch on the bytes (the loads of many
/// values overlap in a batch).
#[inline(always)]
fn span_starts(bytes: &[u8], s: usize, e: usize, lit: &Vec<u8>) -> (f: bool)
    requires s <= e <= bytes@.len(),
    ensures f == starts_with_chars(bytes@.subrange(s as int, e as int), lit@),
    no_unwind
{
    let ghost v = bytes@.subrange(s as int, e as int);
    let m = lit.len();
    if e - s < m {
        return false;
    }
    // the OR of the differences: zero exactly when every byte matches
    let mut acc: u8 = 0;
    let mut i: usize = 0;
    while i < m
        invariant
            i <= m, m == lit@.len(), s + m <= e, e <= bytes@.len(), v == bytes@.subrange(s as int, e as int),
            (acc == 0) == (forall|q: int| 0 <= q < i ==> #[trigger] v[q] == lit@[q]),
        decreases m - i,
    {
        let x = bytes[s + i];
        let y = lit[i];
        let acc2 = acc | (x ^ y);
        proof {
            assert(v[i as int] == bytes@[s + i]);
            assert((acc2 == 0) == (acc == 0 && x == y)) by (bit_vector) requires acc2 == acc | (x ^ y);
            if acc2 == 0 {
                assert forall|q: int| 0 <= q < i + 1 implies #[trigger] v[q] == lit@[q] by {}
            } else if acc == 0 {
                assert(!(forall|q: int| 0 <= q < i + 1 ==> #[trigger] v[q] == lit@[q])) by {
                    assert(v[i as int] != lit@[i as int]);
                }
            }
        }
        acc = acc2;
        i = i + 1;
    }
    let nx: u8 = if e - s > m { bytes[s + m] } else { 0u8 };
    let cont: u8 = if 0x80u8 <= nx && nx < 0xC0u8 { 1 } else { 0 };
    proof {
        if acc == 0 {
            assert(v.subrange(0, m as int) =~= lit@);
        } else {
            let q = choose|q: int| 0 <= q < m && !(#[trigger] v[q] == lit@[q]);
            assert(v.subrange(0, m as int)[q] == v[q]);
        }
        if e - s > m { assert(v[m as int] == nx); }
        assert(((acc | cont) == 0) == (acc == 0 && cont == 0)) by (bit_vector);
        assert((cont == 0) == !is_cont(nx));
    }
    (acc | cont) == 0
}

/// The flags of the rows `pr[0..cnt]` into `fl[0..cnt]`. For text, all start offsets are loaded first, then all
/// prefix tests run without a branch on the bytes, so that the cache misses of the rows overlap.
pub fn flags_into(src: &FlagSrc, pr: &Vec<usize>, cnt: usize, fl: &mut Vec<bool>, sb: &mut Vec<usize>, eb: &mut Vec<usize>,
    Ghost(n): Ghost<int>)
    requires
        src_wf(*src, n), cnt <= pr@.len(), cnt <= old(fl)@.len(), cnt <= old(sb)@.len(), cnt <= old(eb)@.len(),
        forall|j: int| 0 <= j < cnt ==> #[trigger] pr@[j] < n,
    ensures
        final(fl)@.len() == old(fl)@.len(), final(sb)@.len() == old(sb)@.len(), final(eb)@.len() == old(eb)@.len(),
        forall|j: int| 0 <= j < cnt ==> #[trigger] final(fl)@[j] == src_flag(*src, pr@[j] as int),
{
    match src {
        FlagSrc::Bits { words } => {
            let mut j: usize = 0;
            while j < cnt
                invariant
                    j <= cnt, cnt <= pr@.len(), cnt <= fl@.len(), fl@.len() == old(fl)@.len(),
                    sb@.len() == old(sb)@.len(), eb@.len() == old(eb)@.len(), *src == (FlagSrc::Bits { words: *words }),
                    src_wf(*src, n), forall|q: int| 0 <= q < cnt ==> #[trigger] pr@[q] < n,
                    forall|q: int| 0 <= q < j ==> #[trigger] fl@[q] == src_flag(*src, pr@[q] as int),
                decreases cnt - j,
            {
                let x = flag_of(src, pr[j], Ghost(n));
                fl[j] = x;
                j = j + 1;
            }
        },
        FlagSrc::Prefix { offs, bytes, nb, lit } => {
            let ghost t = TextView { offsets: offs@, bytes: bytes@ };
            let mut j: usize = 0;
            while j < cnt
                invariant
                    j <= cnt, cnt <= pr@.len(), cnt <= sb@.len(), cnt <= eb@.len(),
                    sb@.len() == old(sb)@.len(), eb@.len() == old(eb)@.len(),
                    text_wf(t, n), t == (TextView { offsets: offs@, bytes: bytes@ }), *nb == bytes@.len(),
                    forall|q: int| 0 <= q < cnt ==> #[trigger] pr@[q] < n,
                    forall|q: int| 0 <= q < j ==> #[trigger] sb@[q] == offs@[pr@[q] as int] && eb@[q] == offs@[pr@[q] + 1],
                decreases cnt - j,
            {
                let r = pr[j];
                proof { assert(0 <= t.offsets[r as int] <= t.offsets[r + 1] <= t.bytes.len()); }
                let x = offs[r] as usize;
                let y = offs[r + 1] as usize;
                sb[j] = x;
                eb[j] = y;
                j = j + 1;
            }
            let mut j: usize = 0;
            while j < cnt
                invariant
                    j <= cnt, cnt <= pr@.len(), cnt <= sb@.len(), cnt <= eb@.len(), cnt <= fl@.len(),
                    fl@.len() == old(fl)@.len(),
                    text_wf(t, n), t == (TextView { offsets: offs@, bytes: bytes@ }), *nb == bytes@.len(),
                    *src == (FlagSrc::Prefix { offs: *offs, bytes: *bytes, nb: *nb, lit: *lit }),
                    forall|q: int| 0 <= q < cnt ==> #[trigger] pr@[q] < n,
                    forall|q: int| 0 <= q < cnt ==> #[trigger] sb@[q] == offs@[pr@[q] as int] && eb@[q] == offs@[pr@[q] + 1],
                    forall|q: int| 0 <= q < j ==> #[trigger] fl@[q] == src_flag(*src, pr@[q] as int),
                decreases cnt - j,
            {
                let ghost r = pr@[j as int] as int;
                proof { assert(0 <= t.offsets[r] <= t.offsets[r + 1] <= t.bytes.len()); }
                let x = span_starts(bytes, sb[j], eb[j], &**lit);
                proof { assert(text_at(t, r) == bytes@.subrange(sb@[j as int] as int, eb@[j as int] as int)); }
                fl[j] = x;
                j = j + 1;
            }
        },
    }
}

/// `r` answers the probe of `k`: whether some row holds `k`, and the flag of every row that holds it.
pub open spec fn probe_ok(keys: Seq<i64>, src: FlagSrc, k: i64, r: (bool, bool)) -> bool {
    &&& r.0 == has_key(keys, k)
    &&& forall|a: int| 0 <= a < keys.len() && #[trigger] keys[a] == k ==> r.1 == src_flag(src, a)
}

/// Entry `e` is (key, flag) of some row.
pub open spec fn entry_ok(keys: Seq<i64>, src: FlagSrc, e: (i64, bool)) -> bool {
    exists|a: int| 0 <= a < keys.len() && #[trigger] keys[a] == e.0 && src_flag(src, a) == e.1
}

/// The keys a map must answer: all (`all`), or those whose filter bits are set in `words` (`fhas`): a main filter
/// of `mask + 1` bits (words `0..fmw(mask)`) and, behind it, a small pre-filter of `pmask + 1` bits (the words from
/// `fmw(mask)`) that a probe tests first: it stays in the core's cache, and only its few passing keys probe the main
/// filter.
pub struct Filter {
    pub all: bool,
    pub words: Vec<u64>,
    pub mask: u64,
    pub pmask: u64,
}

pub open spec fn passes(f: Filter, k: i64) -> bool {
    f.all || fhas(f.words@, f.mask, f.pmask, k)
}

/// The words of the main filter.
pub open spec fn fmw(mask: u64) -> int { (mask >> 6u64) as int + 1 }

/// The main filter bits of key `k`: bit `hkey(k) & mask`, and bit `(hkey(k) >> 30) & 63` of the same word (two
/// bits of one cache line per key).
pub open spec fn fpos(k: i64, mask: u64) -> int { (hkey(k) & mask) as int }
pub open spec fn fsub(k: i64) -> u64 { (hkey(k) >> 30u64) & 63u64 }
pub open spec fn fmain(words: Seq<u64>, mask: u64, k: i64) -> bool {
    word_bit(words, fpos(k, mask)) && bit(words[fpos(k, mask) / 64], fsub(k))
}

/// The pre-filter bits of key `k`: bit `(hkey(k) >> 42) & pmask` of the pre-filter, and bit `(hkey(k) >> 36) & 63`
/// of the same word.
pub open spec fn ppos(k: i64, pmask: u64) -> int { ((hkey(k) >> 42u64) & pmask) as int }
pub open spec fn psub(k: i64) -> u64 { (hkey(k) >> 36u64) & 63u64 }
pub open spec fn psub3(k: i64) -> u64 { (hkey(k) >> 24u64) & 63u64 }
pub open spec fn fpre(words: Seq<u64>, mask: u64, pmask: u64, k: i64) -> bool {
    &&& fmw(mask) + ppos(k, pmask) / 64 < words.len()
    &&& bit(words[fmw(mask) + ppos(k, pmask) / 64], (ppos(k, pmask) % 64) as u64)
    &&& bit(words[fmw(mask) + ppos(k, pmask) / 64], psub(k))
    &&& bit(words[fmw(mask) + ppos(k, pmask) / 64], psub3(k))
}

pub open spec fn fhas(words: Seq<u64>, mask: u64, pmask: u64, k: i64) -> bool {
    fmain(words, mask, k) && fpre(words, mask, pmask, k)
}

/// The filter bits' positions inside a word.
pub proof fn lemma_fsub(k: i64)
    ensures fsub(k) < 64, psub(k) < 64, psub3(k) < 64,
{
    let h = hkey(k);
    assert((h >> 30u64) & 63u64 < 64) by (bit_vector);
    assert((h >> 36u64) & 63u64 < 64) by (bit_vector);
    assert((h >> 24u64) & 63u64 < 64) by (bit_vector);
}

/// Filter words that keep every set bit keep every key.
pub proof fn lemma_fhas_keep(w0: Seq<u64>, w1: Seq<u64>, mask: u64, pmask: u64, k: i64)
    requires
        w1.len() == w0.len(),
        forall|j: int, u: u64| 0 <= j < w0.len() && u < 64 && #[trigger] bit(w0[j], u) ==> bit(w1[j], u),
        fhas(w0, mask, pmask, k),
    ensures fhas(w1, mask, pmask, k),
{
    lemma_fsub(k);
    let i = fpos(k, mask);
    assert(bit(w0[i / 64], (i % 64) as u64));
    assert(bit(w0[i / 64], fsub(k)));
    let j = fmw(mask) + ppos(k, pmask) / 64;
    assert(0 <= ppos(k, pmask) % 64 < 64);
    assert(bit(w0[j], (ppos(k, pmask) % 64) as u64));
    assert(bit(w0[j], psub(k)));
    assert(bit(w0[j], psub3(k)));
}

/// The words of a filter: the main filter's, then the pre-filter's.
pub open spec fn fwords(mask: u64, pmask: u64) -> int { fmw(mask) + (pmask >> 6u64) as int + 1 }

/// The filter sizes in words.
pub proof fn lemma_fwords(mask: u64, pmask: u64)
    requires mask < 0x8000_0000, mask & 63 == 63, pmask < 0x40_0000, pmask & 63 == 63,
    ensures
        fmw(mask) <= 0x200_0000, 64 * fmw(mask) == mask + 1, 64 * ((pmask >> 6u64) as int + 1) == pmask + 1,
        fwords(mask, pmask) <= 0x201_0000,
{
    assert(mask < 0x8000_0000 ==> (mask >> 6u64) < 0x200_0000) by (bit_vector);
    assert(mask < 0x8000_0000 && mask & 63 == 63 ==> mul(64, add(mask >> 6u64, 1)) == add(mask, 1)) by (bit_vector);
    assert(pmask < 0x40_0000 ==> (pmask >> 6u64) < 0x1_0000) by (bit_vector);
    assert(pmask < 0x40_0000 && pmask & 63 == 63 ==> mul(64, add(pmask >> 6u64, 1)) == add(pmask, 1)) by (bit_vector);
}

/// The filter shared by an `Arc`.
pub open spec fn fv(a: Arc<Filter>) -> Filter { *a }

/// The filter's bit positions stay below 2^31, the pre-filter's below 2^22; the words hold both.
pub open spec fn filter_wf(f: Filter) -> bool {
    &&& f.mask < 0x8000_0000
    &&& f.pmask < 0x40_0000
    &&& f.all || f.words@.len() == fwords(f.mask, f.pmask)
}

/// Rows per block of a split task.
pub const SPLIT_BLOCK: usize = 1024;

/// Whether the pre-filter passes key `k`, from its mix `h` (not `all`).
#[inline(always)]
pub fn passes_pre(f: &Filter, h: u64, Ghost(k): Ghost<i64>) -> (r: bool)
    requires filter_wf(*f), !f.all, h == hkey(k),
    ensures r == fpre(f.words@, f.mask, f.pmask, k),
    no_unwind
{
    let pm = f.pmask;
    let pi = (h >> 42u64) & pm;
    proof { assert(pi <= pm) by (bit_vector) requires pi == (h >> 42u64) & pm; }
    let pi = pi as usize;
    proof {
        let m = f.mask;
        assert(m < 0x8000_0000 ==> (m >> 6u64) < 0x200_0000) by (bit_vector);
    }
    let nw = ((f.mask >> 6u64) as usize) + 1;
    let s2 = (h >> 36u64) & 63u64;
    let s3 = (h >> 24u64) & 63u64;
    proof {
        assert(s2 < 64) by (bit_vector) requires s2 == (h >> 36u64) & 63u64;
        assert(s3 < 64) by (bit_vector) requires s3 == (h >> 24u64) & 63u64;
    }
    if nw + pi / 64 < f.words.len() {
        let wd = f.words[nw + pi / 64];
        let s1 = (pi % 64) as u64;
        let both = (wd >> s1) & (wd >> s2) & (wd >> s3) & 1u64;
        proof {
            assert(both == 1u64 <==> ((wd >> s1) & 1u64 == 1u64 && (wd >> s2) & 1u64 == 1u64 && (wd >> s3) & 1u64 == 1u64)) by (bit_vector)
                requires both == (wd >> s1) & (wd >> s2) & (wd >> s3) & 1u64;
        }
        both == 1u64
    } else {
        false
    }
}

/// Whether the main filter passes key `k`, from its mix `h` (not `all`).
#[inline(always)]
pub fn passes_main(f: &Filter, h: u64, Ghost(k): Ghost<i64>) -> (r: bool)
    requires filter_wf(*f), !f.all, h == hkey(k),
    ensures r == fmain(f.words@, f.mask, k),
    no_unwind
{
    let hm = h & f.mask;
    proof {
        let mask = f.mask;
        assert(h & mask <= mask) by (bit_vector);
    }
    let i = hm as usize;
    let s2 = (h >> 30u64) & 63u64;
    proof { assert(s2 < 64) by (bit_vector) requires s2 == (h >> 30u64) & 63u64; }
    if i / 64 < f.words.len() {
        let wd = f.words[i / 64];
        let s1 = (i % 64) as u64;
        let both = (wd >> s1) & (wd >> s2) & 1u64;
        proof {
            assert(both == 1u64 <==> ((wd >> s1) & 1u64 == 1u64 && (wd >> s2) & 1u64 == 1u64)) by (bit_vector)
                requires both == (wd >> s1) & (wd >> s2) & 1u64;
        }
        both == 1u64
    } else {
        false
    }
}

/// The words of the pre-filter that the vectorized test reads (2^22 bits).
pub const PRE_WORDS: usize = 0x1_0000;

/// Key `k` passes a pre-filter of 2^22 bits held in `pre`.
pub open spec fn pre_hit(pre: Seq<u64>, k: i64) -> bool {
    let h = hkey(k);
    let w = ((h >> 48u64) & 0xffffu64) as int;
    bit(pre[w], (h >> 42u64) & 63u64) && bit(pre[w], (h >> 36u64) & 63u64) && bit(pre[w], (h >> 24u64) & 63u64)
}

/// With 2^22 pre-filter bits held at `fmw(mask)`, the pre-filter test reads one word of them.
pub proof fn lemma_pre_hit(words: Seq<u64>, mask: u64, pmask: u64, pre: Seq<u64>, k: i64)
    requires
        pmask == 0x3f_ffff, fmw(mask) + PRE_WORDS <= words.len(),
        pre == words.subrange(fmw(mask), fmw(mask) + PRE_WORDS),
    ensures pre_hit(pre, k) == fpre(words, mask, pmask, k),
{
    let h = hkey(k);
    let x = (h >> 42u64) & 0x3f_ffffu64;
    assert(x / 64 == (h >> 48u64) & 0xffffu64) by (bit_vector) requires x == (h >> 42u64) & 0x3f_ffffu64;
    assert(x % 64 == (h >> 42u64) & 63u64) by (bit_vector) requires x == (h >> 42u64) & 0x3f_ffffu64;
    assert((h >> 48u64) & 0xffffu64 < 0x1_0000) by (bit_vector);
    assert(ppos(k, pmask) == x as int);
    let w = ((h >> 48u64) & 0xffffu64) as int;
    assert(pre[w] == words[fmw(mask) + w]);
}

/// The pre-filter test of 64 keys as a mask: bit `u` for `ks[u]` (branch-free, with lengths the compiler knows, so
/// that it vectorizes the mixes and gathers the words).
#[inline(always)]
fn pre_mask64(ks: &[i64], pre: &[u64]) -> (m: u64)
    requires ks@.len() == 64, pre@.len() == PRE_WORDS,
    ensures forall|u: u64| u < 64 ==> #[trigger] bit(m, u) == pre_hit(pre@, ks@[u as int]),
    no_unwind
{
    // slices of constant lengths: no bounds checks in the loop
    let (k2, _) = ks.split_at(64);
    let (p2, _) = pre.split_at(PRE_WORDS);
    proof { assert(k2@ =~= ks@); assert(p2@ =~= pre@); }
    let mut m: u64 = 0;
    let mut u: usize = 0;
    proof {
        assert forall|v: u64| v < 64 implies !#[trigger] bit(0u64, v) by { lemma_bit_zero(v); }
    }
    while u < 64
        invariant
            ks@.len() == 64, pre@.len() == PRE_WORDS, u <= 64, k2@ == ks@, p2@ == pre@,
            forall|v: u64| v < 64 ==> #[trigger] bit(m, v) == (v < u && pre_hit(pre@, ks@[v as int])),
        decreases 64 - u,
    {
        let h = mix_exec(k2[u] as u64);
        let wi = (h >> 48u64) & 0xffffu64;
        proof { assert(wi < 0x1_0000) by (bit_vector) requires wi == (h >> 48u64) & 0xffffu64; }
        let wd = p2[wi as usize];
        let s1 = (h >> 42u64) & 63u64;
        let s2 = (h >> 36u64) & 63u64;
        let s3 = (h >> 24u64) & 63u64;
        proof {
            assert(s1 < 64) by (bit_vector) requires s1 == (h >> 42u64) & 63u64;
            assert(s2 < 64) by (bit_vector) requires s2 == (h >> 36u64) & 63u64;
            assert(s3 < 64) by (bit_vector) requires s3 == (h >> 24u64) & 63u64;
        }
        let b = (wd >> s1) & (wd >> s2) & (wd >> s3) & 1u64;
        proof {
            assert(b <= 1 && (b == 1u64 <==> ((wd >> s1) & 1u64 == 1u64 && (wd >> s2) & 1u64 == 1u64 && (wd >> s3) & 1u64 == 1u64))) by (bit_vector)
                requires b == (wd >> s1) & (wd >> s2) & (wd >> s3) & 1u64;
            assert(!bit(m, u as u64));
        }
        let ghost m0 = m;
        m = m | (b << (u as u64));
        proof {
            assert forall|v: u64| v < 64 implies #[trigger] bit(m, v) == (v < u + 1 && pre_hit(pre@, ks@[v as int])) by {
                lemma_bit_set(m0, b, u as u64, v);
            }
        }
        u = u + 1;
    }
    m
}

/// Whether the filter passes key `k`, from its mix `h`.
#[inline(always)]
pub fn passes_h(f: &Filter, h: u64, Ghost(k): Ghost<i64>) -> (r: bool)
    requires filter_wf(*f), h == hkey(k),
    ensures r == passes(*f, k),
    no_unwind
{
    if f.all {
        return true;
    }
    passes_pre(f, h, Ghost(k)) && passes_main(f, h, Ghost(k))
}

/// Whether the filter passes key `k`.
#[inline(always)]
pub fn passes_exec(f: &Filter, k: i64) -> (r: bool)
    requires filter_wf(*f),
    ensures r == passes(*f, k),
    no_unwind
{
    let h = mix_exec(k as u64);
    passes_h(f, h, Ghost(k))
}

// ------------------------------------------------------------------------------------------------ partitions

/// How a key picks its partition: DENSE: `off >> sh` with `off = k - kmin`; HASHED: the top `pbits` bits of
/// `mix(k)`.
#[derive(Clone, Copy)]
pub struct Parter {
    pub hashed: bool,
    pub kmin: i64,
    pub sh: u64,
    pub pbits: u64,
}

/// MurmurHash3's 64-bit finalizer.
#[verifier::opaque]
pub open spec fn mix(x: u64) -> u64 {
    let a = x ^ (x >> 33u64);
    let b = a.wrapping_mul(0xff51_afd7_ed55_8ccdu64);
    let c = b ^ (b >> 33u64);
    let d = c.wrapping_mul(0xc4ce_b9fe_1a85_ec53u64);
    d ^ (d >> 33u64)
}

#[inline(always)]
pub fn mix_exec(x: u64) -> (r: u64)
    ensures r == mix(x),
    no_unwind
{
    proof { reveal(mix); }
    let a = x ^ (x >> 33u64);
    let b = a.wrapping_mul(0xff51_afd7_ed55_8ccdu64);
    let c = b ^ (b >> 33u64);
    let d = c.wrapping_mul(0xc4ce_b9fe_1a85_ec53u64);
    d ^ (d >> 33u64)
}

/// The mix of a key.
pub open spec fn hkey(k: i64) -> u64 { mix(k as u64) }

/// The key offset of DENSE (meaningful when `kmin <= k < kmin + 2^64`).
pub open spec fn off(p: Parter, k: i64) -> u64 { (k as int - p.kmin as int) as u64 }

/// The key lies in the offset range of DENSE.
pub open spec fn in_off(p: Parter, k: i64) -> bool { p.kmin <= k && k as int - p.kmin as int <= u64::MAX as int }

/// The partition of HASHED: the top `pbits` bits of the mix.
pub open spec fn hpart(h: u64, pbits: u64) -> u64 { (h >> 32u64) >> sub(32u64, pbits) }

/// The partition of key `k`.
pub open spec fn pid(p: Parter, k: i64) -> int {
    if p.hashed { hpart(hkey(k), p.pbits) as int } else { (off(p, k) >> p.sh) as int }
}

/// The place of key `k` inside its DENSE partition.
pub open spec fn loc(p: Parter, k: i64) -> u64 { off(p, k) & sub(1u64 << p.sh, 1) }

/// The partitioner is well formed.
pub open spec fn parter_wf(p: Parter) -> bool {
    if p.hashed { p.pbits <= 16 } else { 6 <= p.sh <= 36 }
}

/// Every key lies in a partition below `np` (and, for DENSE, in the offset range).
pub open spec fn keys_fit(p: Parter, keys: Seq<i64>, np: int) -> bool {
    forall|a: int| 0 <= a < keys.len() ==> (p.hashed || in_off(p, #[trigger] keys[a])) && 0 <= pid(p, keys[a]) < np
}

/// The HASHED partition is below `2^pbits`.
pub proof fn lemma_hpart_bound(h: u64, pbits: u64)
    requires pbits <= 16,
    ensures hpart(h, pbits) < (1u64 << pbits),
{
    assert(pbits <= 16 ==> (h >> 32u64) >> sub(32u64, pbits) < (1u64 << pbits)) by (bit_vector);
}

/// The partition of a key (`p` well formed; for DENSE the key in the offset range).
#[inline(always)]
fn pid_exec(p: &Parter, k: i64) -> (b: usize)
    requires parter_wf(*p), p.hashed || in_off(*p, k), p.hashed || pid(*p, k) < 0x1_0000,
    ensures b as int == pid(*p, k),
    no_unwind
{
    if p.hashed {
        let h = mix_exec(k as u64);
        proof { lemma_hpart_bound(h, p.pbits); }
        let b = (h >> 32u64) >> (32u64 - p.pbits);
        proof { let pb = p.pbits; assert((1u64 << pb) <= 0x1_0000) by (bit_vector) requires pb <= 16; }
        b as usize
    } else {
        let d = ((k as i128) - (p.kmin as i128)) as u64;
        proof { assert(d == off(*p, k)); }
        (d >> p.sh) as usize
    }
}

/// The partition of a key from its mix `h` (`p` well formed; for DENSE the key in the offset range).
#[inline(always)]
fn pid_h(p: &Parter, k: i64, h: u64) -> (b: usize)
    requires parter_wf(*p), p.hashed || in_off(*p, k), p.hashed || pid(*p, k) < 0x1_0000, h == hkey(k),
    ensures b as int == pid(*p, k),
    no_unwind
{
    if p.hashed {
        proof { lemma_hpart_bound(h, p.pbits); }
        let b = (h >> 32u64) >> (32u64 - p.pbits);
        proof { let pb = p.pbits; assert((1u64 << pb) <= 0x1_0000) by (bit_vector) requires pb <= 16; }
        b as usize
    } else {
        pid_exec(p, k)
    }
}

// ------------------------------------------------------------------------------------------------ split step

/// Key `k` has an entry in its partition's list.
pub open spec fn in_lists(lists: Seq<Vec<(i64, bool)>>, p: Parter, k: i64) -> bool {
    exists|i: int| 0 <= i < lists[pid(p, k)]@.len() && #[trigger] lists[pid(p, k)]@[i].0 == k
}

/// Key `k` has an entry in its partition's list of some split task.
pub open spec fn in_all(all: Seq<Vec<Vec<(i64, bool)>>>, p: Parter, k: i64) -> bool {
    exists|t: int, i: int| 0 <= t < all.len() && 0 <= i < all[t]@[pid(p, k)]@.len() && #[trigger] all[t]@[pid(p, k)]@[i].0 == k
}

/// Row `r` is among the first `cnt` entries of the row buffer.
pub open spec fn in_buf(buf: Seq<usize>, cnt: int, r: int) -> bool {
    exists|j: int| 0 <= j < cnt && #[trigger] buf[j] == r
}

/// The lists of one split task over rows `lo..hi`: `np` lists; each entry is valid and in its list's partition;
/// every row of the range whose key passes the filter has an entry with its key in its partition's list.
pub open spec fn split_ok(lists: Seq<Vec<(i64, bool)>>, p: Parter, np: int, keys: Seq<i64>, src: FlagSrc, f: Filter,
    lo: int, hi: int) -> bool
{
    &&& lists.len() == np
    &&& forall|b: int, i: int| 0 <= b < np && 0 <= i < lists[b]@.len() ==>
            entry_ok(keys, src, #[trigger] lists[b]@[i]) && pid(p, lists[b]@[i].0) == b
    &&& forall|a: int| lo <= a < hi && passes(f, keys[a]) ==> in_lists(lists, p, #[trigger] keys[a])
}

/// One split task: the rows `lo..hi`; also whether each of them holds `base + row`. `per_list`: the expected entries
/// of one list (it only sizes the lists).
pub struct SplitTask {
    pub keys: &'static [i64],
    pub src: FlagSrc,
    pub filt: Arc<Filter>,
    pub p: Parter,
    pub np: usize,
    pub base: i64,
    pub lo: usize,
    pub hi: usize,
    pub per_list: usize,
}

impl WorkerTask for SplitTask {
    type Output = (Vec<Vec<(i64, bool)>>, bool);

    open spec fn pre(&self) -> bool {
        &&& parter_wf(self.p)
        &&& keys_fit(self.p, self.keys@, self.np as int)
        &&& 1 <= self.np <= 0x1_0000
        &&& self.lo <= self.hi <= self.keys@.len()
        &&& src_wf(self.src, self.keys@.len() as int)
        &&& filter_wf(*self.filt)
    }

    open spec fn post(&self, out: (Vec<Vec<(i64, bool)>>, bool)) -> bool {
        &&& split_ok(out.0@, self.p, self.np as int, self.keys@, self.src, *self.filt, self.lo as int, self.hi as int)
        &&& out.1 ==> forall|a: int| self.lo <= a < self.hi ==> #[trigger] self.keys@[a] as int == self.base as int + a
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: (Vec<Vec<(i64, bool)>>, bool)) {
        let SplitTask { keys, src, filt, p, np, base, lo, hi, per_list } = self;
        let ghost ks = keys@;
        let ghost f = fv(filt);
        let per = if per_list < (hi - lo) / np { per_list } else { (hi - lo) / np };
        let cap = if per < 0x1000_0000 { per + per / 8 + 8 } else { per };
        let mut lists: Vec<Vec<(i64, bool)>> = Vec::new();
        let mut b: usize = 0;
        while b < np
            invariant
                b <= np, lists@.len() == b,
                forall|c: int| 0 <= c < b ==> (#[trigger] lists@[c])@.len() == 0,
            decreases np - b,
        {
            lists.push(Vec::with_capacity(cap));
            b = b + 1;
        }
        // blocks of SPLIT_BLOCK rows: the key mixes first (a loop the compiler vectorizes), then the filter tests
        // (independent loads) and the pushes
        let mut hb: Vec<u64> = vec![0u64; SPLIT_BLOCK];
        let mut pc: Vec<usize> = vec![0usize; SPLIT_BLOCK];
        let mut hp: Vec<u64> = vec![0u64; SPLIT_BLOCK];
        let mut pr: Vec<usize> = vec![0usize; SPLIT_BLOCK];
        let mut fb: Vec<bool> = vec![false; SPLIT_BLOCK];
        let mut sb: Vec<usize> = vec![0usize; SPLIT_BLOCK];
        let mut eb: Vec<usize> = vec![0usize; SPLIT_BLOCK];
        let mut positional = true;
        let table = tz_table_array();
        let fast = !filt.all && filt.pmask == 0x3f_ffff && (filt.mask >> 6u64) < 0x200_0000
            && ((filt.mask >> 6u64) as usize) + 1 + PRE_WORDS <= filt.words.len();
        let pre: &[u64] = if fast {
            let ws = filt.words.as_slice();
            let (_, wt) = ws.split_at(((filt.mask >> 6u64) as usize) + 1);
            let (p2, _) = wt.split_at(PRE_WORDS);
            p2
        } else {
            filt.words.as_slice()
        };
        proof {
            if fast {
                assert(pre@ =~= f.words@.subrange(fmw(f.mask), fmw(f.mask) + PRE_WORDS));
            }
        }
        let mut a = lo;
        while a < hi
            invariant
                parter_wf(p), keys_fit(p, ks, np as int), ks == keys@, f == *filt, filter_wf(f), 1 <= np <= 0x1_0000,
                lo <= a <= hi <= ks.len(), src_wf(src, ks.len() as int), hb@.len() == SPLIT_BLOCK, pr@.len() == SPLIT_BLOCK,
                pc@.len() == SPLIT_BLOCK, fb@.len() == SPLIT_BLOCK, sb@.len() == SPLIT_BLOCK, eb@.len() == SPLIT_BLOCK,
                hp@.len() == SPLIT_BLOCK, table@ == tz_table(),
                fast ==> !f.all && f.pmask == 0x3f_ffff && fmw(f.mask) + PRE_WORDS <= f.words@.len()
                    && pre@ == f.words@.subrange(fmw(f.mask), fmw(f.mask) + PRE_WORDS),
                split_ok(lists@, p, np as int, ks, src, f, lo as int, a as int),
                positional ==> forall|r: int| lo <= r < a ==> #[trigger] ks[r] as int == base as int + r,
            decreases hi - a,
        {
            let e = if hi - a > SPLIT_BLOCK { a + SPLIT_BLOCK } else { hi };
            // the positional check, while it holds
            let mut i = a;
            while positional && i < e
                invariant
                    ks == keys@, lo <= a <= i <= e <= hi <= ks.len(),
                    positional ==> forall|r: int| lo <= r < i ==> #[trigger] ks[r] as int == base as int + r,
                decreases e - i,
            {
                let pos_i = (keys[i] as i128) == (base as i128) + (i as i128);
                proof {
                    if pos_i {
                        assert forall|r: int| lo <= r < i + 1 implies #[trigger] ks[r] as int == base as int + r by {}
                    }
                }
                positional = pos_i;
                i = i + 1;
            }
            proof {
                if positional {
                    assert(i == e);
                }
            }
            // the rows of the block whose key passes the pre-filter, in order: by 64-key masks (vectorized) when the
            // pre-filter has its full size, else one key at a time
            let mut c1: usize = 0;
            if fast && e - a == SPLIT_BLOCK {
                let (_, kt) = keys.split_at(a);
                let mut g: usize = 0;
                while g < SPLIT_BLOCK / 64
                    invariant
                        ks == keys@, f == *filt, filter_wf(f), !f.all, f.pmask == 0x3f_ffff, lo <= a <= hi <= ks.len(),
                        e == a + SPLIT_BLOCK, e <= hi, kt@ == ks.subrange(a as int, ks.len() as int),
                        fmw(f.mask) + PRE_WORDS <= f.words@.len(),
                        pre@ == f.words@.subrange(fmw(f.mask), fmw(f.mask) + PRE_WORDS), table@ == tz_table(),
                        pc@.len() == SPLIT_BLOCK, g <= SPLIT_BLOCK / 64, c1 <= 64 * g,
                        forall|j: int| 0 <= j < c1 ==> a <= #[trigger] pc@[j] < a + 64 * g,
                        forall|r: int| a <= r < a + 64 * g && passes(f, ks[r]) ==> in_buf(pc@, c1 as int, r),
                    decreases SPLIT_BLOCK / 64 - g,
                {
                    let (_, kg) = kt.split_at(64 * g);
                    let (k64, _) = kg.split_at(64);
                    let mut m = pre_mask64(k64, pre);
                    let ghost m00 = m;
                    let g0 = a + 64 * g;
                    proof {
                        assert forall|u: u64| u < 64 implies #[trigger] bit(m00, u) == fpre(f.words@, f.mask, f.pmask, ks[g0 + u]) by {
                            assert(k64@[u as int] == ks[g0 + u]);
                            lemma_pre_hit(f.words@, f.mask, f.pmask, pre@, ks[g0 + u]);
                        }
                    }
                    let ghost mut q: int = 0;
                    while m != 0
                        invariant
                            ks == keys@, f == *filt, !f.all, g0 == a + 64 * g, g < SPLIT_BLOCK / 64, e == a + SPLIT_BLOCK,
                            pc@.len() == SPLIT_BLOCK, table@ == tz_table(), 0 <= q <= 64, c1 <= 64 * g + q,
                            forall|u: u64| u < 64 ==> #[trigger] bit(m00, u) == fpre(f.words@, f.mask, f.pmask, ks[g0 + u]),
                            forall|u: u64| u < 64 ==> #[trigger] bit(m, u) == (q <= u && bit(m00, u)),
                            forall|j: int| 0 <= j < c1 ==> a <= #[trigger] pc@[j] < g0 + q,
                            forall|r: int| a <= r < g0 + q && passes(f, ks[r]) ==> in_buf(pc@, c1 as int, r),
                        decreases 64 - q,
                    {
                        proof { lemma_first_bit(m); }
                        let t = tz64(m, &table) as u64;
                        let ghost m1 = m;
                        m = m & (m - 1);
                        proof {
                            assert(bit(m1, t));
                            assert(m1 - 1 == sub(m1, 1));
                            assert forall|u: u64| u < 64 implies #[trigger] bit(m, u) == (t + 1 <= u && bit(m00, u)) by {
                                lemma_clear_lowest(m1, t, u);
                            }
                        }
                        let r = g0 + t as usize;
                        let ghost p0 = pc@;
                        pc[c1] = r;
                        proof {
                            assert forall|j: int| 0 <= j < c1 + 1 implies a <= #[trigger] pc@[j] < g0 + t + 1 by {
                                if j < c1 { assert(pc@[j] == p0[j]); }
                            }
                            assert forall|rr: int| a <= rr < g0 + t + 1 && passes(f, ks[rr]) implies in_buf(pc@, c1 + 1, rr) by {
                                if rr == r {
                                    assert(pc@[c1 as int] == rr);
                                } else if rr < g0 + q {
                                    assert(in_buf(p0, c1 as int, rr));
                                    let j = choose|j: int| 0 <= j < c1 && #[trigger] p0[j] == rr;
                                    assert(pc@[j] == p0[j]);
                                } else {
                                    let u = (rr - g0) as u64;
                                    assert(bit(m1, u) == (q <= u && bit(m00, u)));
                                    assert(!bit(m1, u));
                                    assert(fpre(f.words@, f.mask, f.pmask, ks[rr]));
                                }
                            }
                            q = t + 1;
                        }
                        c1 = c1 + 1;
                    }
                    proof {
                        assert forall|rr: int| a <= rr < g0 + 64 && passes(f, ks[rr]) implies in_buf(pc@, c1 as int, rr) by {
                            if rr >= g0 + q {
                                let u = (rr - g0) as u64;
                                lemma_bit_zero(u);
                                assert(fpre(f.words@, f.mask, f.pmask, ks[rr]));
                            }
                        }
                    }
                    g = g + 1;
                }
            } else {
                // the key mixes first (a loop the compiler vectorizes)
                let mut i = a;
                while i < e
                    invariant
                        ks == keys@, lo <= a <= i <= e <= hi <= ks.len(), e - a <= SPLIT_BLOCK, hb@.len() == SPLIT_BLOCK,
                        forall|j: int| a <= j < i ==> #[trigger] hb@[j - a] == hkey(ks[j]),
                    decreases e - i,
                {
                    let ghost h0 = hb@;
                    hb[i - a] = mix_exec(keys[i] as u64);
                    proof {
                        assert forall|j: int| a <= j < i + 1 implies #[trigger] hb@[j - a] == hkey(ks[j]) by {
                            if j < i { assert(hb@[j - a] == h0[j - a]); }
                        }
                    }
                    i = i + 1;
                }
                let mut i = a;
                while i < e
                    invariant
                        ks == keys@, f == *filt, filter_wf(f), lo <= a <= i <= e <= hi <= ks.len(), e - a <= SPLIT_BLOCK,
                        hb@.len() == SPLIT_BLOCK, pc@.len() == SPLIT_BLOCK, c1 <= i - a,
                        forall|j: int| a <= j < e ==> #[trigger] hb@[j - a] == hkey(ks[j]),
                        forall|j: int| 0 <= j < c1 ==> a <= #[trigger] pc@[j] < i,
                        forall|r: int| a <= r < i && passes(f, ks[r]) ==> in_buf(pc@, c1 as int, r),
                    decreases e - i,
                {
                    let h = hb[i - a];
                    proof { assert(h == hkey(ks[i as int])); }
                    let ok = if filt.all { true } else { passes_pre(&*filt, h, Ghost(ks[i as int])) };
                    let ghost p0 = pc@;
                    pc[c1] = i;
                    proof {
                        assert forall|j: int| 0 <= j < c1 implies a <= #[trigger] pc@[j] < i + 1 by {
                            assert(pc@[j] == p0[j]);
                        }
                        assert forall|r: int| a <= r < i + 1 && passes(f, ks[r]) implies in_buf(pc@, c1 + if ok { 1int } else { 0int }, r) by {
                            if r == i {
                                assert(pc@[c1 as int] == r);
                            } else {
                                assert(in_buf(p0, c1 as int, r));
                                let j = choose|j: int| 0 <= j < c1 && #[trigger] p0[j] == r;
                                assert(pc@[j] == p0[j]);
                            }
                        }
                    }
                    c1 = c1 + if ok { 1usize } else { 0usize };
                    i = i + 1;
                }
            }
            // of them, the rows whose key passes the main filter (independent loads), in order
            let mut cnt: usize = 0;
            let mut j: usize = 0;
            while j < c1
                invariant
                    ks == keys@, f == *filt, filter_wf(f), lo <= a <= e <= hi <= ks.len(), e - a <= SPLIT_BLOCK,
                    hp@.len() == SPLIT_BLOCK, pc@.len() == SPLIT_BLOCK, pr@.len() == SPLIT_BLOCK, c1 <= e - a, j <= c1,
                    cnt <= j,
                    forall|q: int| 0 <= q < cnt ==> #[trigger] hp@[q] == hkey(ks[pr@[q] as int]),
                    forall|q: int| 0 <= q < c1 ==> a <= #[trigger] pc@[q] < e,
                    forall|q: int| 0 <= q < cnt ==> a <= #[trigger] pr@[q] < e,
                    forall|r: int| a <= r < e && passes(f, ks[r]) ==> in_buf(pc@, c1 as int, r),
                    forall|q: int| 0 <= q < j && passes(f, ks[#[trigger] pc@[q] as int]) ==> in_buf(pr@, cnt as int, pc@[q] as int),
                decreases c1 - j,
            {
                let r = pc[j];
                let h = mix_exec(keys[r] as u64);
                let ok = if filt.all { true } else { passes_main(&*filt, h, Ghost(ks[r as int])) };
                let ghost p0 = pr@;
                let ghost h0 = hp@;
                pr[cnt] = r;
                hp[cnt] = h;
                proof {
                    assert forall|q: int| 0 <= q < cnt implies a <= #[trigger] pr@[q] < e by {
                        assert(pr@[q] == p0[q]);
                    }
                    assert forall|q: int| 0 <= q < cnt implies #[trigger] hp@[q] == hkey(ks[pr@[q] as int]) by {
                        assert(pr@[q] == p0[q]);
                        assert(hp@[q] == h0[q]);
                    }
                    assert forall|q: int| 0 <= q < j + 1 && passes(f, ks[#[trigger] pc@[q] as int])
                        implies in_buf(pr@, cnt + if ok { 1int } else { 0int }, pc@[q] as int) by {
                        if q == j {
                            assert(pr@[cnt as int] == r);
                        } else {
                            assert(in_buf(p0, cnt as int, pc@[q] as int));
                            let jj = choose|jj: int| 0 <= jj < cnt && #[trigger] p0[jj] == pc@[q] as int;
                            assert(pr@[jj] == p0[jj]);
                        }
                    }
                }
                cnt = cnt + if ok { 1usize } else { 0usize };
                j = j + 1;
            }
            proof {
                assert forall|r: int| a <= r < e && passes(f, ks[r]) implies in_buf(pr@, cnt as int, r) by {
                    assert(in_buf(pc@, c1 as int, r));
                    let q = choose|q: int| 0 <= q < c1 && #[trigger] pc@[q] == r;
                    assert(pc@[q] as int == r);
                    assert(passes(f, ks[pc@[q] as int]));
                    assert(in_buf(pr@, cnt as int, pc@[q] as int));
                }
            }
            // their flags (the reads of different rows overlap), then their entries
            flags_into(&src, &pr, cnt, &mut fb, &mut sb, &mut eb, Ghost(ks.len() as int));
            let mut j: usize = 0;
            while j < cnt
                invariant
                    parter_wf(p), keys_fit(p, ks, np as int), ks == keys@, f == *filt, filter_wf(f), 1 <= np <= 0x1_0000,
                    lo <= a <= e <= hi <= ks.len(), e - a <= SPLIT_BLOCK, src_wf(src, ks.len() as int),
                    fb@.len() == SPLIT_BLOCK, sb@.len() == SPLIT_BLOCK, eb@.len() == SPLIT_BLOCK,
                    forall|q: int| 0 <= q < cnt ==> #[trigger] fb@[q] == src_flag(src, pr@[q] as int),
                    hp@.len() == SPLIT_BLOCK, pr@.len() == SPLIT_BLOCK, cnt <= e - a, j <= cnt,
                    forall|q: int| 0 <= q < cnt ==> #[trigger] hp@[q] == hkey(ks[pr@[q] as int]),
                    forall|q: int| 0 <= q < cnt ==> a <= #[trigger] pr@[q] < e,
                    forall|r: int| a <= r < e && passes(f, ks[r]) ==> in_buf(pr@, cnt as int, r),
                    split_ok(lists@, p, np as int, ks, src, f, lo as int, a as int),
                    forall|q: int| 0 <= q < j ==> in_lists(lists@, p, #[trigger] ks[pr@[q] as int]),
                decreases cnt - j,
            {
                let r = pr[j];
                let k = keys[r];
                let h = hp[j];
                let fl = fb[j];
                proof { assert(p.hashed || in_off(p, ks[r as int])); assert(0 <= pid(p, ks[r as int]) < np); }
                let b = pid_h(&p, k, h);
                let ghost old_lists = lists@;
                lists[b].push((k, fl));
                proof {
                    let e0 = (k, fl);
                    assert(lists@[b as int]@ == old_lists[b as int]@.push(e0));
                    assert(lists@.len() == np);
                    assert forall|c: int| 0 <= c < np && c != b implies #[trigger] lists@[c]@ == old_lists[c]@ by {}
                    assert(entry_ok(ks, src, e0)) by { assert(ks[r as int] == k && src_flag(src, r as int) == fl); }
                    assert forall|c: int, q: int| 0 <= c < np && 0 <= q < lists@[c]@.len() implies
                        entry_ok(ks, src, #[trigger] lists@[c]@[q]) && pid(p, lists@[c]@[q].0) == c by {
                        if c == b && q == old_lists[c]@.len() {
                        } else {
                            assert(lists@[c]@[q] == old_lists[c]@[q]);
                        }
                    }
                    // entries already listed stay listed
                    assert forall|kk: i64| in_lists(old_lists, p, kk) implies in_lists(lists@, p, kk) by {
                        let c = pid(p, kk);
                        let q = choose|q: int| 0 <= q < old_lists[c]@.len() && #[trigger] old_lists[c]@[q].0 == kk;
                        if c == b { assert(lists@[c]@[q] == old_lists[c]@[q]); } else { assert(lists@[c]@[q] == old_lists[c]@[q]); }
                    }
                    assert forall|rr: int| lo <= rr < a && passes(f, ks[rr]) implies in_lists(lists@, p, #[trigger] ks[rr]) by {
                        assert(in_lists(old_lists, p, ks[rr]));
                    }
                    assert forall|q: int| 0 <= q < j + 1 implies in_lists(lists@, p, #[trigger] ks[pr@[q] as int]) by {
                        if q == j {
                            assert(lists@[pid(p, k) as int]@[old_lists[pid(p, k)]@.len() as int].0 == k);
                        } else {
                            assert(in_lists(old_lists, p, ks[pr@[q] as int]));
                        }
                    }
                }
                j = j + 1;
            }
            proof {
                assert(j == cnt);
                assert forall|r: int| lo <= r < e && passes(f, ks[r]) implies in_lists(lists@, p, #[trigger] ks[r]) by {
                    if r >= a {
                        assert(in_buf(pr@, cnt as int, r));
                        let q = choose|q: int| 0 <= q < cnt && #[trigger] pr@[q] == r;
                        assert(in_lists(lists@, p, ks[pr@[q] as int]));
                        assert(pr@[q] as int == r);
                    } else {
                        assert(split_ok(lists@, p, np as int, ks, src, f, lo as int, a as int));
                    }
                }
            }
            a = e;
        }
        (lists, positional)
    }
}

/// The entries of all split tasks: list `b` of task `t` is `all[t][b]`; each entry valid and in its partition;
/// every key passing the filter has an entry in its partition's list of some task.
pub open spec fn all_ok(all: Seq<Vec<Vec<(i64, bool)>>>, p: Parter, np: int, keys: Seq<i64>, src: FlagSrc, f: Filter) -> bool {
    &&& forall|t: int| 0 <= t < all.len() ==> (#[trigger] all[t])@.len() == np
    &&& forall|t: int, b: int, i: int| 0 <= t < all.len() && 0 <= b < np && 0 <= i < all[t]@[b]@.len() ==>
            entry_ok(keys, src, #[trigger] all[t]@[b]@[i]) && pid(p, all[t]@[b]@[i].0) == b
    &&& forall|a: int| 0 <= a < keys.len() && passes(f, keys[a]) ==> in_all(all, p, #[trigger] keys[a])
}

/// Start of part `k` when `n` items are split into `w` parts: `k * (n / w) + min(k, n % w)`.
pub open spec fn split_at(n: int, w: int, k: int) -> int {
    k * (n / w) + if k < n % w { k } else { n % w }
}

/// The part boundaries are non-decreasing and end at `n`.
pub proof fn lemma_split(n: int, w: int, k: int)
    requires 0 <= n, 1 <= w, 0 <= k < w,
    ensures
        split_at(n, w, k + 1) == split_at(n, w, k) + n / w + if k < n % w { 1int } else { 0int },
        0 <= split_at(n, w, k) <= split_at(n, w, k + 1) <= n,
        split_at(n, w, 0) == 0,
        split_at(n, w, w) == n,
{
    let (q, r) = (n / w, n % w);
    assert(n == w * q + r && 0 <= r < w && 0 <= q) by (nonlinear_arith) requires q == n / w, r == n % w, 0 <= n, 1 <= w;
    assert((k + 1) * q == k * q + q) by (nonlinear_arith);
    assert(w * q == q * w) by (nonlinear_arith);
    assert(0 <= k * q) by (nonlinear_arith) requires 0 <= k, 0 <= q;
    assert((k + 1) * q <= w * q) by (nonlinear_arith) requires k + 1 <= w, 0 <= q;
    assert(0 * q == 0);
}

/// Every item lies in some part.
pub proof fn lemma_split_find(n: int, w: int, a: int, k: int) -> (t: int)
    requires 0 <= n, 1 <= w, 0 <= k < w, split_at(n, w, k) <= a < n,
    ensures 0 <= t < w, split_at(n, w, t) <= a < split_at(n, w, t + 1),
    decreases w - k,
{
    lemma_split(n, w, k);
    if a < split_at(n, w, k + 1) {
        k
    } else {
        if k + 1 == w {
            assert(false);
        }
        lemma_split_find(n, w, a, k + 1)
    }
}

/// Splits the entries of the rows whose key passes the filter by partition: `nt` tasks over even row ranges; also
/// whether every row `a` holds `keys[0] + a`.
fn split_all(keys: &'static [i64], src: &FlagSrc, filt: &Arc<Filter>, p: Parter, np: usize, nt: usize, expect: usize,
    dispatch: &mut Dispatch) -> (r: (Vec<Vec<Vec<(i64, bool)>>>, bool))
    requires
        parter_wf(p), keys_fit(p, keys@, np as int), 1 <= np <= 0x1_0000, 1 <= nt <= 2 * MAX_WORKERS,
        src_wf(*src, keys@.len() as int), filter_wf(**filt),
    ensures
        all_ok(r.0@, p, np as int, keys@, *src, **filt),
        r.1 && keys@.len() > 0 ==> forall|a: int| 0 <= a < keys@.len() ==> #[trigger] keys@[a] as int == keys@[0] as int + a,
{
    let n = keys.len();
    let base: i64 = if n > 0 { keys[0] } else { 0 };
    let per_list = expect / nt / np;
    let q = n / nt;
    let rm = n % nt;
    let ghost ks = keys@;
    let ghost sc = *src;
    let ghost f = fv(*filt);
    let mut tasks: Vec<SplitTask> = Vec::new();
    let mut lo: usize = 0;
    let mut k: usize = 0;
    while k < nt
        invariant
            parter_wf(p), keys_fit(p, ks, np as int), 1 <= np <= 0x1_0000, 1 <= nt <= 2 * MAX_WORKERS, k <= nt,
            ks == keys@, sc == *src, f == **filt, src_wf(sc, ks.len() as int), filter_wf(f),
            n == ks.len(), q == n / nt, rm == n % nt,
            tasks@.len() == k,
            lo == split_at(n as int, nt as int, k as int),
            forall|t: int| 0 <= t < k ==> (#[trigger] tasks@[t]).pre()
                && tasks@[t].keys@ == ks && tasks@[t].src == sc && *tasks@[t].filt == f && tasks@[t].p == p
                && tasks@[t].np == np && tasks@[t].base == base
                && tasks@[t].lo == split_at(n as int, nt as int, t)
                && tasks@[t].hi == split_at(n as int, nt as int, t + 1),
        decreases nt - k,
    {
        proof { lemma_split(n as int, nt as int, k as int); }
        let hi = lo + q + if k < rm { 1 } else { 0 };
        tasks.push(SplitTask { keys, src: src_copy(src), filt: filt.clone(), p, np, base, lo, hi, per_list });
        lo = hi;
        k = k + 1;
    }
    let ghost tasks0 = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { proof { assert(false); } Vec::new() },
    };
    let ghost outs0 = outs@;
    proof {
        assert forall|t: int| 0 <= t < nt implies split_ok(#[trigger] outs0[t].0@, p, np as int, ks, sc, f,
            split_at(n as int, nt as int, t), split_at(n as int, nt as int, t + 1)) by {
            assert(tasks0[t].post(outs0[t]));
        }
    }
    // the lists in task order, and the positional flags
    let mut outs = outs;
    let mut all: Vec<Vec<Vec<(i64, bool)>>> = Vec::new();
    let mut positional = true;
    let mut t: usize = 0;
    while t < nt
        invariant
            t <= nt, outs0.len() == nt, outs@ == outs0.subrange(t as int, nt as int), all@.len() == t,
            forall|u: int| 0 <= u < t ==> (#[trigger] all@[u])@ == outs0[u].0@,
            forall|u: int| 0 <= u < nt ==> tasks0[u].post(#[trigger] outs0[u]) && tasks0[u].keys@ == ks
                && tasks0[u].base == base && tasks0[u].lo == split_at(n as int, nt as int, u)
                && tasks0[u].hi == split_at(n as int, nt as int, u + 1),
            positional ==> forall|a: int| 0 <= a < split_at(n as int, nt as int, t as int) ==> #[trigger] ks[a] as int == base as int + a,
            n == ks.len(), 1 <= nt,
        decreases nt - t,
    {
        proof { lemma_split(n as int, nt as int, t as int); }
        let (lists, pos) = outs.remove(0);
        proof {
            assert(outs0[t as int] == (lists, pos));
            assert(outs@ == outs0.subrange(t + 1, nt as int));
            if positional && pos {
                assert forall|a: int| 0 <= a < split_at(n as int, nt as int, t + 1) implies #[trigger] ks[a] as int == base as int + a by {
                    if a >= split_at(n as int, nt as int, t as int) {
                        assert(tasks0[t as int].post(outs0[t as int]));
                    }
                }
            }
        }
        all.push(lists);
        positional = positional && pos;
        t = t + 1;
    }
    proof {
        let al = all@;
        lemma_split(n as int, nt as int, (nt - 1) as int);
        assert forall|t: int| 0 <= t < al.len() implies (#[trigger] al[t])@.len() == np by {
            assert(split_ok(outs0[t].0@, p, np as int, ks, sc, f, split_at(n as int, nt as int, t), split_at(n as int, nt as int, t + 1)));
        }
        assert forall|t: int, b: int, i: int| 0 <= t < al.len() && 0 <= b < np && 0 <= i < al[t]@[b]@.len() implies
            entry_ok(ks, sc, #[trigger] al[t]@[b]@[i]) && pid(p, al[t]@[b]@[i].0) == b by {
            assert(split_ok(outs0[t].0@, p, np as int, ks, sc, f, split_at(n as int, nt as int, t), split_at(n as int, nt as int, t + 1)));
        }
        assert forall|a: int| 0 <= a < ks.len() && passes(f, ks[a]) implies in_all(al, p, #[trigger] ks[a]) by {
            lemma_split(n as int, nt as int, 0);
            let t = lemma_split_find(n as int, nt as int, a, 0);
            assert(split_ok(outs0[t].0@, p, np as int, ks, sc, f, split_at(n as int, nt as int, t), split_at(n as int, nt as int, t + 1)));
            assert(in_lists(al[t]@, p, ks[a]));
            let i = choose|i: int| 0 <= i < al[t]@[pid(p, ks[a])]@.len() && #[trigger] al[t]@[pid(p, ks[a])]@[i].0 == ks[a];
            assert(al[t]@[pid(p, ks[a])]@[i].0 == ks[a]);
        }
        if n > 0 {
            assert(base == ks[0]);
        }
    }
    (all, positional)
}

// ------------------------------------------------------------------------------------------------ DENSE segments

/// Present and flag bits of place `l` of a segment (word pair `l / 64`, bit `l % 64`).
pub open spec fn seg_pres(seg: Seq<u64>, l: u64) -> bool { bit(seg[2 * (l >> 6u64) as int], l & 63u64) }
pub open spec fn seg_flag(seg: Seq<u64>, l: u64) -> bool { bit(seg[2 * (l >> 6u64) as int + 1], l & 63u64) }

/// Some row's key is at place `l` of partition `b`.
pub open spec fn at_place(p: Parter, keys: Seq<i64>, b: int, l: u64) -> bool {
    exists|a: int| 0 <= a < keys.len() && pid(p, #[trigger] keys[a]) == b && loc(p, keys[a]) == l
}

/// Segment `seg` of partition `b`: a present bit set only at places holding a key, and at the place of each key
/// passing the filter; at a present place, that key's row's flag.
pub open spec fn seg_ok(seg: Seq<u64>, p: Parter, b: int, keys: Seq<i64>, src: FlagSrc, f: Filter) -> bool {
    &&& seg.len() == 2 * (1u64 << sub(p.sh, 6)) as int
    &&& forall|l: u64| l <= sub(1u64 << p.sh, 1) && #[trigger] seg_pres(seg, l) ==> at_place(p, keys, b, l)
    &&& forall|a: int| 0 <= a < keys.len() && passes(f, keys[a]) && pid(p, #[trigger] keys[a]) == b ==>
            seg_pres(seg, loc(p, keys[a]))
    &&& forall|l: u64, a: int| l <= sub(1u64 << p.sh, 1) && 0 <= a < keys.len() && pid(p, #[trigger] keys[a]) == b
            && loc(p, keys[a]) == l && seg_pres(seg, l) ==> #[trigger] seg_flag(seg, l) == src_flag(src, a)
}

/// A place's word pair lies inside the segment.
proof fn lemma_place_word(l: u64, sh: u64)
    requires 6 <= sh <= 36, l <= sub(1u64 << sh, 1),
    ensures (l >> 6u64) < (1u64 << sub(sh, 6)), (l & 63u64) < 64, (l >> 6u64) < 0x4000_0000u64,
        (1u64 << sub(sh, 6)) <= 0x4000_0000u64,
{
    assert(6 <= sh && sh <= 36 && l <= sub(1u64 << sh, 1) ==> (l >> 6u64) < (1u64 << sub(sh, 6))) by (bit_vector);
    assert(6 <= sh && sh <= 36 ==> (1u64 << sub(sh, 6)) <= 0x4000_0000u64) by (bit_vector);
    assert(l & 63u64 < 64) by (bit_vector);
}

/// Two places with the same word pair and bit are the same place.
proof fn lemma_place_eq(l: u64, m: u64)
    requires (l >> 6u64) == (m >> 6u64), (l & 63u64) == (m & 63u64),
    ensures l == m,
{
    assert(((l >> 6u64) == (m >> 6u64) && (l & 63u64) == (m & 63u64)) ==> l == m) by (bit_vector);
}

/// Setting bit `s` (to `x`) by OR.
pub proof fn lemma_bit_or(m: u64, x: u64, s: u64, u: u64)
    requires s < 64, u < 64, x <= 1,
    ensures bit(m | (x << s), u) == (bit(m, u) || (u == s && x == 1)),
{
    assert((s < 64 && u < 64 && x <= 1) ==>
        ((((m | (x << s)) >> u) & 1u64 == 1u64) == (((m >> u) & 1u64 == 1u64) || (u == s && x == 1)))) by (bit_vector);
}

/// The empty segment: no bit set.
proof fn lemma_seg_zero(seg: Seq<u64>, l: u64)
    requires forall|i: int| 0 <= i < seg.len() ==> seg[i] == 0u64, 2 * (l >> 6u64) as int + 1 < seg.len(), (l & 63u64) < 64,
    ensures !seg_pres(seg, l), !seg_flag(seg, l),
{
    lemma_bit_zero(l & 63u64);
}

/// The invariant of a segment being filled: every set present bit has a key whose row's flag is the flag bit; a
/// clear present bit has a clear flag bit.
pub open spec fn seg_sound(seg: Seq<u64>, p: Parter, b: int, keys: Seq<i64>, src: FlagSrc) -> bool {
    &&& seg.len() == 2 * (1u64 << sub(p.sh, 6)) as int
    &&& forall|l: u64| l <= sub(1u64 << p.sh, 1) && #[trigger] seg_pres(seg, l) ==> at_place(p, keys, b, l)
    &&& forall|l: u64| l <= sub(1u64 << p.sh, 1) && !#[trigger] seg_pres(seg, l) ==> !seg_flag(seg, l)
    &&& forall|l: u64, a: int| l <= sub(1u64 << p.sh, 1) && 0 <= a < keys.len() && pid(p, #[trigger] keys[a]) == b
            && loc(p, keys[a]) == l && seg_pres(seg, l) ==> #[trigger] seg_flag(seg, l) == src_flag(src, a)
}

/// Marks entry `e` (key in partition `b`) in the segment.
fn seg_mark(seg: &mut Vec<u64>, p: &Parter, e: (i64, bool), Ghost(b): Ghost<int>, Ghost(keys): Ghost<Seq<i64>>,
    Ghost(src): Ghost<FlagSrc>)
    requires
        !p.hashed, parter_wf(*p), keys_distinct(keys), keys_fit(*p, keys, 0x1_0000_0000_0000_0000),
        seg_sound(old(seg)@, *p, b, keys, src),
        entry_ok(keys, src, e), pid(*p, e.0) == b,
    ensures
        seg_sound(final(seg)@, *p, b, keys, src),
        seg_pres(final(seg)@, loc(*p, e.0)),
        forall|l: u64| l <= sub(1u64 << p.sh, 1) && #[trigger] seg_pres(old(seg)@, l) ==> seg_pres(final(seg)@, l),
    no_unwind
{
    let ghost a0 = choose|a: int| 0 <= a < keys.len() && #[trigger] keys[a] == e.0 && src_flag(src, a) == e.1;
    proof { assert(in_off(*p, keys[a0])); }
    let d = ((e.0 as i128) - (p.kmin as i128)) as u64;
    proof {
        let sh = p.sh;
        assert(1u64 << sh >= 1) by (bit_vector) requires sh <= 36;
    }
    let mask = (1u64 << p.sh) - 1;
    let l = d & mask;
    proof {
        assert(d == off(*p, e.0));
        let ghost sh = p.sh;
        assert(l == loc(*p, e.0));
        assert(l <= sub(1u64 << sh, 1)) by (bit_vector) requires l == d & mask, mask == sub(1u64 << sh, 1);
        lemma_place_word(l, p.sh);
    }
    let w = 2 * ((l >> 6u64) as usize);
    let s = l & 63u64;
    let x: u64 = if e.1 { 1 } else { 0 };
    let ghost s0 = seg@;
    let pw = seg[w];
    seg[w] = pw | (1u64 << s);
    let fw = seg[w + 1];
    seg[w + 1] = fw | (x << s);
    proof {
        let s1 = seg@;
        assert forall|m: u64| m <= sub(1u64 << p.sh, 1) implies
            #[trigger] seg_pres(s1, m) == (seg_pres(s0, m) || m == l)
            && seg_flag(s1, m) == (seg_flag(s0, m) || (m == l && e.1)) by {
            lemma_place_word(m, p.sh);
            let mw = 2 * (m >> 6u64) as int;
            if mw == w {
                lemma_bit_or(pw, 1, s, m & 63u64);
                lemma_bit_or(fw, x, s, m & 63u64);
                if (m & 63u64) == s { lemma_place_eq(m, l); }
            } else {
                assert(s1[mw] == s0[mw] && s1[mw + 1] == s0[mw + 1]);
                if m == l { assert(false); }
            }
        }
        assert forall|m: u64| m <= sub(1u64 << p.sh, 1) && #[trigger] seg_pres(s1, m) implies at_place(*p, keys, b, m) by {
            if m == l {
                assert(pid(*p, keys[a0]) == b && loc(*p, keys[a0]) == m);
            }
        }
        assert forall|m: u64, a: int| m <= sub(1u64 << p.sh, 1) && 0 <= a < keys.len() && pid(*p, #[trigger] keys[a]) == b
            && loc(*p, keys[a]) == m && seg_pres(s1, m) implies #[trigger] seg_flag(s1, m) == src_flag(src, a) by {
            if m == l {
                // the place holds one key: the entry's (the offset range splits into distinct (partition, place))
                lemma_dense_injective(*p, keys[a], e.0);
                assert(keys[a] == e.0);
                assert(a == a0);
                if seg_pres(s0, m) {
                    assert(seg_flag(s0, m) == src_flag(src, a));
                }
            }
        }
    }
}

/// In the offset range, the (partition, place) pair determines the key.
pub proof fn lemma_dense_injective(p: Parter, k1: i64, k2: i64)
    requires !p.hashed, parter_wf(p), in_off(p, k1), in_off(p, k2), pid(p, k1) == pid(p, k2), loc(p, k1) == loc(p, k2),
    ensures k1 == k2,
{
    let d1 = off(p, k1);
    let d2 = off(p, k2);
    let sh = p.sh;
    assert((d1 >> sh) == (d2 >> sh) && (d1 & sub(1u64 << sh, 1)) == (d2 & sub(1u64 << sh, 1)) && sh <= 36 ==> d1 == d2)
        by (bit_vector);
    assert(d1 as int == k1 as int - p.kmin as int);
    assert(d2 as int == k2 as int - p.kmin as int);
}

/// One DENSE task: the segment of partition `b`.
pub struct DenseTask {
    pub all: Arc<Vec<Vec<Vec<(i64, bool)>>>>,
    pub p: Parter,
    pub np: usize,
    pub b: usize,
    pub keys: Ghost<Seq<i64>>,
    pub src: Ghost<FlagSrc>,
    pub filt: Ghost<Filter>,
}

impl WorkerTask for DenseTask {
    type Output = Vec<u64>;

    open spec fn pre(&self) -> bool {
        &&& !self.p.hashed && parter_wf(self.p)
        &&& keys_distinct(self.keys@)
        &&& keys_fit(self.p, self.keys@, self.np as int)
        &&& self.np <= 0x1_0000
        &&& all_ok((*self.all)@, self.p, self.np as int, self.keys@, self.src@, self.filt@)
        &&& self.b < self.np
    }

    open spec fn post(&self, out: Vec<u64>) -> bool {
        seg_ok(out@, self.p, self.b as int, self.keys@, self.src@, self.filt@)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.b as u64, if (self.b as u64) < u64::MAX { self.b as u64 + 1 } else { self.b as u64 })
    }

    fn run(self) -> (out: Vec<u64>) {
        let DenseTask { all, p, np, b, keys, src, filt } = self;
        let ghost f = filt@;
        let ghost ks = keys@;
        let ghost sc = src@;
        let ghost bb = b as int;
        proof {
            let ghost sh = p.sh;
            assert(1u64 << sub(sh, 6) <= 0x4000_0000u64) by (bit_vector) requires 6 <= sh <= 36;
        }
        let nw = 2 * ((1u64 << (p.sh - 6)) as usize);
        let mut seg: Vec<u64> = vec![0u64; nw];
        proof {
            assert forall|l: u64| l <= sub(1u64 << p.sh, 1) implies !#[trigger] seg_pres(seg@, l) && !seg_flag(seg@, l) by {
                lemma_place_word(l, p.sh);
                lemma_seg_zero(seg@, l);
            }
            assert(keys_fit(p, ks, 0x1_0000_0000_0000_0000));
        }
        let nt = all.len();
        let mut t: usize = 0;
        while t < nt
            invariant
                !p.hashed, parter_wf(p), keys_distinct(ks), keys_fit(p, ks, np as int), np <= 0x1_0000,
                keys_fit(p, ks, 0x1_0000_0000_0000_0000),
                all_ok((*all)@, p, np as int, ks, sc, f), b < np, bb == b as int, nt == (*all)@.len(), t <= nt,
                seg_sound(seg@, p, bb, ks, sc),
                forall|u: int, i: int| 0 <= u < t && 0 <= i < (*all)@[u]@[bb]@.len() ==>
                    #[trigger] seg_pres(seg@, loc(p, (*all)@[u]@[bb]@[i].0)),
            decreases nt - t,
        {
            let list = &(*all)[t][b];
            let nl = list.len();
            let mut i: usize = 0;
            while i < nl
                invariant
                    !p.hashed, parter_wf(p), keys_distinct(ks), keys_fit(p, ks, np as int), np <= 0x1_0000,
                    keys_fit(p, ks, 0x1_0000_0000_0000_0000),
                    all_ok((*all)@, p, np as int, ks, sc, f), b < np, bb == b as int, nt == (*all)@.len(), t < nt,
                    list@ == (*all)@[t as int]@[bb]@, nl == list@.len(), i <= nl,
                    seg_sound(seg@, p, bb, ks, sc),
                    forall|u: int, j: int| 0 <= u < t && 0 <= j < (*all)@[u]@[bb]@.len() ==>
                        #[trigger] seg_pres(seg@, loc(p, (*all)@[u]@[bb]@[j].0)),
                    forall|j: int| 0 <= j < i ==> #[trigger] seg_pres(seg@, loc(p, list@[j].0)),
                decreases nl - i,
            {
                let e = list[i];
                proof {
                    assert(entry_ok(ks, sc, (*all)@[t as int]@[bb]@[i as int]));
                    assert(pid(p, (*all)@[t as int]@[bb]@[i as int].0) == bb);
                }
                let ghost s0 = seg@;
                seg_mark(&mut seg, &p, e, Ghost(bb), Ghost(ks), Ghost(sc));
                proof {
                    assert forall|u: int, j: int| 0 <= u < t && 0 <= j < (*all)@[u]@[bb]@.len() implies
                        #[trigger] seg_pres(seg@, loc(p, (*all)@[u]@[bb]@[j].0)) by {
                        lemma_loc_bound(p, (*all)@[u]@[bb]@[j].0);
                        assert(seg_pres(s0, loc(p, (*all)@[u]@[bb]@[j].0)));
                    }
                    assert forall|j: int| 0 <= j < i + 1 implies #[trigger] seg_pres(seg@, loc(p, list@[j].0)) by {
                        lemma_loc_bound(p, list@[j].0);
                        if j < i {
                            assert(seg_pres(s0, loc(p, list@[j].0)));
                        }
                    }
                }
                i = i + 1;
            }
            t = t + 1;
        }
        proof {
            assert forall|a: int| 0 <= a < ks.len() && passes(f, ks[a]) && pid(p, #[trigger] ks[a]) == bb implies
                seg_pres(seg@, loc(p, ks[a])) by {
                assert(in_all((*all)@, p, ks[a]));
                let (u, j) = choose|u: int, j: int| 0 <= u < (*all)@.len()
                    && 0 <= j < (*all)@[u]@[pid(p, ks[a])]@.len() && #[trigger] (*all)@[u]@[pid(p, ks[a])]@[j].0 == ks[a];
                assert(seg_pres(seg@, loc(p, (*all)@[u]@[bb]@[j].0)));
            }
        }
        seg
    }
}

/// A place is below the segment size.
proof fn lemma_loc_bound(p: Parter, k: i64)
    requires parter_wf(p), !p.hashed,
    ensures loc(p, k) <= sub(1u64 << p.sh, 1),
{
    let d = off(p, k);
    let sh = p.sh;
    assert(d & sub(1u64 << sh, 1) <= sub(1u64 << sh, 1)) by (bit_vector);
}

// ------------------------------------------------------------------------------------------------ HASHED tables

/// One slot: `tag` 0 empty, 1 a key whose row's flag is clear, 2 a key whose row's flag is set.
#[derive(Clone, Copy)]
pub struct Slot {
    pub key: i64,
    pub tag: u8,
}

/// One partition's table: home slot of key `k` is `hkey(k) & mask`, `mask < slots.len()`.
pub struct Table {
    pub slots: Vec<Slot>,
    pub mask: u64,
}

pub open spec fn home(k: i64, mask: u64) -> int { (hkey(k) & mask) as int }

/// The table of partition `b`: every occupied slot holds a valid entry of the partition, with its flag as tag, and the
/// slots from its key's home up to it are occupied.
pub open spec fn tab_sound(slots: Seq<Slot>, mask: u64, p: Parter, b: int, keys: Seq<i64>, src: FlagSrc) -> bool {
    &&& (mask as int) < slots.len()
    &&& forall|s: int| 0 <= s < slots.len() ==> (#[trigger] slots[s]).tag <= 2
    &&& forall|s: int| 0 <= s < slots.len() && (#[trigger] slots[s]).tag != 0 ==>
            entry_ok(keys, src, (slots[s].key, slots[s].tag == 2)) && pid(p, slots[s].key) == b
            && home(slots[s].key, mask) <= s
            && forall|j: int| home(slots[s].key, mask) <= j <= s ==> (#[trigger] slots[j]).tag != 0
}

/// Some occupied slot holds key `k`.
pub open spec fn in_tab(slots: Seq<Slot>, k: i64) -> bool {
    exists|s: int| 0 <= s < slots.len() && (#[trigger] slots[s]).tag != 0 && slots[s].key == k
}

/// Every key of the partition passing the filter is in the table.
pub open spec fn tab_complete(slots: Seq<Slot>, p: Parter, b: int, keys: Seq<i64>, f: Filter) -> bool {
    forall|a: int| 0 <= a < keys.len() && passes(f, keys[a]) && pid(p, #[trigger] keys[a]) == b ==> in_tab(slots, keys[a])
}

/// Keys stay in a table whose occupied slots stay.
proof fn lemma_in_tab_keep(s0: Seq<Slot>, s1: Seq<Slot>, k: i64)
    requires
        in_tab(s0, k), s1.len() == s0.len(),
        forall|s: int| 0 <= s < s0.len() && (#[trigger] s0[s]).tag != 0 ==> s1[s] == s0[s],
    ensures in_tab(s1, k),
{
    let s = choose|s: int| 0 <= s < s0.len() && (#[trigger] s0[s]).tag != 0 && s0[s].key == k;
    assert(s1[s] == s0[s]);
}

pub open spec fn tab_ok(t: Table, p: Parter, b: int, keys: Seq<i64>, src: FlagSrc, f: Filter) -> bool {
    tab_sound(t.slots@, t.mask, p, b, keys, src) && tab_complete(t.slots@, p, b, keys, f)
}

/// The slot holding key `k` in a sound table, if any: walks up from the home slot to the first empty slot.
fn tab_find(slots: &Vec<Slot>, mask: u64, k: i64, Ghost(p): Ghost<Parter>, Ghost(b): Ghost<int>,
    Ghost(keys): Ghost<Seq<i64>>, Ghost(src): Ghost<FlagSrc>) -> (r: Option<usize>)
    requires tab_sound(slots@, mask, p, b, keys, src),
    ensures
        r matches Some(s) ==> s < slots@.len() && slots@[s as int].tag != 0 && slots@[s as int].key == k,
        r is None ==> forall|s: int| 0 <= s < slots@.len() ==> (#[trigger] slots@[s]).tag == 0 || slots@[s].key != k,
    no_unwind
{
    let h = mix_exec(k as u64);
    let mut j = (h & mask) as usize;
    let ghost hm = home(k, mask);
    proof { assert(h & mask <= mask) by (bit_vector); }
    let n = slots.len();
    while j < n
        invariant
            tab_sound(slots@, mask, p, b, keys, src), n == slots@.len(), hm == home(k, mask), hm <= j <= n,
            forall|s: int| hm <= s < j ==> (#[trigger] slots@[s]).tag != 0 && slots@[s].key != k,
        decreases n - j,
    {
        let sl = slots[j];
        if sl.tag == 0 {
            proof {
                assert forall|s: int| 0 <= s < slots@.len() implies (#[trigger] slots@[s]).tag == 0 || slots@[s].key != k by {
                    if slots@[s].tag != 0 && slots@[s].key == k {
                        // the walk from k's home to s is occupied, and j is on it
                        if s > j {
                            assert(slots@[j as int].tag != 0);
                        }
                    }
                }
            }
            return None;
        }
        if sl.key == k {
            return Some(j);
        }
        j = j + 1;
    }
    proof {
        assert forall|s: int| 0 <= s < slots@.len() implies (#[trigger] slots@[s]).tag == 0 || slots@[s].key != k by {
            if slots@[s].tag != 0 && slots@[s].key == k {
                assert(home(k, mask) <= s);
            }
        }
    }
    None
}

/// Placing entry `e` in the empty slot `j`, whose walk from the key's home is occupied, keeps the table sound.
proof fn lemma_tab_place(s0: Seq<Slot>, s1: Seq<Slot>, mask: u64, j: int, e: (i64, bool), p: Parter, b: int,
    keys: Seq<i64>, src: FlagSrc)
    requires
        tab_sound(s0, mask, p, b, keys, src),
        0 <= j < s0.len(), s0[j].tag == 0,
        s1 == s0.update(j, Slot { key: e.0, tag: if e.1 { 2u8 } else { 1u8 } }),
        entry_ok(keys, src, e), pid(p, e.0) == b,
        home(e.0, mask) <= j,
        forall|i: int| home(e.0, mask) <= i < j ==> (#[trigger] s0[i]).tag != 0,
    ensures
        tab_sound(s1, mask, p, b, keys, src),
        forall|s: int| 0 <= s < s0.len() && (#[trigger] s0[s]).tag != 0 ==> s1[s] == s0[s],
        s1[j].tag != 0 && s1[j].key == e.0,
{
    assert forall|s: int| 0 <= s < s1.len() && (#[trigger] s1[s]).tag != 0 implies
        entry_ok(keys, src, (s1[s].key, s1[s].tag == 2)) && pid(p, s1[s].key) == b
        && home(s1[s].key, mask) <= s
        && forall|i: int| home(s1[s].key, mask) <= i <= s ==> (#[trigger] s1[i]).tag != 0 by {
        if s == j {
            assert((s1[s].key, s1[s].tag == 2) == e);
            assert forall|i: int| home(s1[s].key, mask) <= i <= s implies (#[trigger] s1[i]).tag != 0 by {
                if i < j { assert(s1[i] == s0[i]); }
            }
        } else {
            assert(s0[s] == s1[s]);
            assert forall|i: int| home(s1[s].key, mask) <= i <= s implies (#[trigger] s1[i]).tag != 0 by {
                if i != j { assert(s1[i] == s0[i]); }
            }
        }
    }
    assert forall|s: int| 0 <= s < s1.len() implies (#[trigger] s1[s]).tag <= 2 by {
        if s != j { assert(s1[s] == s0[s]); }
    }
}

/// Inserts entry `e` of partition `b`: the first empty slot from its home; `false` when none is left.
fn tab_insert(slots: &mut Vec<Slot>, mask: u64, e: (i64, bool), Ghost(p): Ghost<Parter>, Ghost(b): Ghost<int>,
    Ghost(keys): Ghost<Seq<i64>>, Ghost(src): Ghost<FlagSrc>) -> (ok: bool)
    requires
        tab_sound(old(slots)@, mask, p, b, keys, src),
        entry_ok(keys, src, e), pid(p, e.0) == b,
    ensures
        final(slots)@.len() == old(slots)@.len(),
        tab_sound(final(slots)@, mask, p, b, keys, src),
        forall|s: int| 0 <= s < old(slots)@.len() && (#[trigger] old(slots)@[s]).tag != 0 ==> final(slots)@[s] == old(slots)@[s],
        ok ==> in_tab(final(slots)@, e.0),
    no_unwind
{
    let h = mix_exec(e.0 as u64);
    let mut j = (h & mask) as usize;
    let ghost hm = home(e.0, mask);
    proof { assert(h & mask <= mask) by (bit_vector); }
    let n = slots.len();
    while j < n && slots[j].tag != 0
        invariant
            tab_sound(slots@, mask, p, b, keys, src), n == slots@.len(), hm == home(e.0, mask), hm <= j <= n,
            forall|s: int| hm <= s < j ==> (#[trigger] slots@[s]).tag != 0,
        decreases n - j,
    {
        j = j + 1;
    }
    if j == n {
        return false;
    }
    let ghost s0 = slots@;
    let tag: u8 = if e.1 { 2 } else { 1 };
    slots[j] = Slot { key: e.0, tag };
    proof {
        lemma_tab_place(s0, slots@, mask, j as int, e, p, b, keys, src);
        assert(slots@[j as int].tag != 0 && slots@[j as int].key == e.0);
    }
    true
}

/// Key `k` has an entry in one of the lists.
pub open spec fn in_part(lists: Seq<Vec<(i64, bool)>>, k: i64) -> bool {
    exists|u: int, i: int| 0 <= u < lists.len() && 0 <= i < lists[u]@.len() && #[trigger] lists[u]@[i].0 == k
}

/// The lists of partition `b` (one per split task): each entry valid and in partition `b`; every key of the partition
/// passing the filter has an entry.
pub open spec fn part_ok(lists: Seq<Vec<(i64, bool)>>, p: Parter, b: int, keys: Seq<i64>, src: FlagSrc, f: Filter) -> bool {
    &&& forall|u: int, i: int| 0 <= u < lists.len() && 0 <= i < lists[u]@.len() ==>
            entry_ok(keys, src, #[trigger] lists[u]@[i]) && pid(p, lists[u]@[i].0) == b
    &&& forall|a: int| 0 <= a < keys.len() && passes(f, keys[a]) && pid(p, #[trigger] keys[a]) == b ==> in_part(lists, keys[a])
}

/// The lists by partition: `r[b]` holds list `b` of every split task (moved, not copied), so that each table task owns
/// and frees its own lists.
fn by_partition(all: Vec<Vec<Vec<(i64, bool)>>>, np: usize, Ghost(p): Ghost<Parter>, Ghost(ks): Ghost<Seq<i64>>,
    Ghost(sc): Ghost<FlagSrc>, Ghost(f): Ghost<Filter>) -> (r: Vec<Vec<Vec<(i64, bool)>>>)
    requires all_ok(all@, p, np as int, ks, sc, f),
    ensures r@.len() == np, forall|b: int| 0 <= b < np ==> part_ok(#[trigger] r@[b]@, p, b, ks, sc, f),
{
    let ghost g = all@;
    let nt = all.len();
    let mut all = all;
    let mut r: Vec<Vec<Vec<(i64, bool)>>> = Vec::new();
    let mut b: usize = 0;
    while b < np
        invariant b <= np, r@.len() == b, forall|c: int| 0 <= c < b ==> (#[trigger] r@[c])@.len() == 0,
        decreases np - b,
    {
        r.push(Vec::new());
        b = b + 1;
    }
    let mut t: usize = nt;
    while t > 0
        invariant
            t <= nt, nt == g.len(), all@ == g.subrange(0, t as int), r@.len() == np,
            forall|u: int| 0 <= u < g.len() ==> (#[trigger] g[u])@.len() == np,
            forall|c: int| 0 <= c < np ==> (#[trigger] r@[c])@.len() == nt - t,
            forall|c: int, j: int| 0 <= c < np && 0 <= j < nt - t ==> (#[trigger] r@[c]@[j])@ == g[nt - 1 - j]@[c]@,
        decreases t,
    {
        proof { assert(all@.len() == t); }
        let lt0 = match all.pop() {
            Some(x) => x,
            None => { proof { assert(false); } Vec::new() },
        };
        proof { assert(lt0 == g[t - 1]); assert(all@ =~= g.subrange(0, t - 1)); }
        let ghost gt = g[t - 1]@;
        let mut lt = lt0;
        let mut c: usize = np;
        while c > 0
            invariant
                t > 0, t <= nt, nt == g.len(), r@.len() == np, gt == g[t - 1]@, gt.len() == np, c <= np,
                lt@ == gt.subrange(0, c as int),
                forall|d: int| 0 <= d < np ==> (#[trigger] r@[d])@.len() == if d >= c { nt - t + 1 } else { nt - t },
                forall|d: int, j: int| 0 <= d < np && 0 <= j < nt - t ==> (#[trigger] r@[d]@[j])@ == g[nt - 1 - j]@[d]@,
                forall|d: int| c <= d < np ==> (#[trigger] r@[d]@[nt - t])@ == gt[d]@,
            decreases c,
        {
            let l = match lt.pop() {
                Some(x) => x,
                None => { proof { assert(false); } Vec::new() },
            };
            proof { assert(l == gt[c - 1]); assert(lt@ =~= gt.subrange(0, c - 1)); }
            c = c - 1;
            let ghost r0 = r@;
            r[c].push(l);
            proof {
                assert forall|d: int| 0 <= d < np && d != c implies #[trigger] r@[d] == r0[d] by {}
                assert(r@[c as int]@ == r0[c as int]@.push(l));
                assert forall|d: int, j: int| 0 <= d < np && 0 <= j < nt - t implies (#[trigger] r@[d]@[j])@ == g[nt - 1 - j]@[d]@ by {
                    if d == c { assert(r@[d]@[j] == r0[d]@[j]); }
                }
                assert forall|d: int| c <= d < np implies (#[trigger] r@[d]@[nt - t])@ == gt[d]@ by {
                    if d == c { assert(r@[d]@[nt - t] == l); } else { assert(r@[d] == r0[d]); }
                }
            }
        }
        t = t - 1;
        proof {
            assert forall|d: int, j: int| 0 <= d < np && 0 <= j < nt - t implies (#[trigger] r@[d]@[j])@ == g[nt - 1 - j]@[d]@ by {
                if j == nt - t - 1 { assert(nt - 1 - j == t); }
            }
        }
    }
    proof {
        assert forall|b: int| 0 <= b < np implies part_ok(#[trigger] r@[b]@, p, b, ks, sc, f) by {
            assert forall|u: int, i: int| 0 <= u < r@[b]@.len() && 0 <= i < r@[b]@[u]@.len() implies
                entry_ok(ks, sc, #[trigger] r@[b]@[u]@[i]) && pid(p, r@[b]@[u]@[i].0) == b by {
                assert(r@[b]@[u]@ == g[nt - 1 - u]@[b]@);
                assert(r@[b]@[u]@[i] == g[nt - 1 - u]@[b]@[i]);
            }
            assert forall|a: int| 0 <= a < ks.len() && passes(f, ks[a]) && pid(p, #[trigger] ks[a]) == b implies
                in_part(r@[b]@, ks[a]) by {
                assert(in_all(g, p, ks[a]));
                let (u, i) = choose|u: int, i: int| 0 <= u < g.len() && 0 <= i < g[u]@[pid(p, ks[a])]@.len()
                    && #[trigger] g[u]@[pid(p, ks[a])]@[i].0 == ks[a];
                let v = nt - 1 - u;
                assert(r@[b]@[v]@ == g[u]@[b]@);
                assert(r@[b]@[v]@[i].0 == ks[a]);
            }
        }
    }
    r
}

/// One HASHED task: the table of partition `b`, sized from its entry count; `false` if an insert found no free slot.
pub struct HashTask {
    pub lists: Vec<Vec<(i64, bool)>>,
    pub p: Parter,
    pub np: usize,
    pub b: usize,
    pub keys: Ghost<Seq<i64>>,
    pub src: Ghost<FlagSrc>,
    pub filt: Ghost<Filter>,
}

impl WorkerTask for HashTask {
    type Output = (Table, bool);

    open spec fn pre(&self) -> bool {
        &&& self.p.hashed && parter_wf(self.p)
        &&& keys_fit(self.p, self.keys@, self.np as int)
        &&& part_ok(self.lists@, self.p, self.b as int, self.keys@, self.src@, self.filt@)
        &&& self.b < self.np
    }

    open spec fn post(&self, out: (Table, bool)) -> bool {
        &&& tab_sound(out.0.slots@, out.0.mask, self.p, self.b as int, self.keys@, self.src@)
        &&& out.1 ==> tab_complete(out.0.slots@, self.p, self.b as int, self.keys@, self.filt@)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.b as u64, if (self.b as u64) < u64::MAX { self.b as u64 + 1 } else { self.b as u64 })
    }

    fn run(self) -> (out: (Table, bool)) {
        let HashTask { lists, p, np, b, keys, src, filt } = self;
        let ghost f = filt@;
        let ghost ks = keys@;
        let ghost sc = src@;
        let ghost bb = b as int;
        let nt = lists.len();
        // the entry count of the partition
        let mut cnt: usize = 0;
        let mut t: usize = 0;
        while t < nt
            invariant nt == lists@.len(), t <= nt, b < np,
            decreases nt - t,
        {
            let c = lists[t].len();
            cnt = if cnt < usize::MAX - c { cnt + c } else { usize::MAX - 1 };
            t = t + 1;
        }
        // home slots: a power of two at least 1.5 times the entries; then as many overflow slots as entries
        let mut mask: u64 = 15;
        let want: u64 = if cnt as u64 > 0x1000_0000_0000 { 0x1800_0000_0000 } else { cnt as u64 + (cnt as u64) / 2 };
        while mask < want
            invariant mask <= 0x3fff_ffff_ffff, want <= 0x1800_0000_0000,
            decreases 0x4000_0000_0000 - mask,
        {
            mask = mask * 2 + 1;
        }
        let extra: u64 = if cnt as u64 > 0x1000_0000_0000 { 0x1000_0000_0000 } else { cnt as u64 };
        let ns: usize = (mask + 1 + extra) as usize;
        if !((mask as usize) as u64 == mask && (mask as usize) < ns) {
            // not on a 64-bit target: no table (the caller falls back to the linear search)
            let slots: Vec<Slot> = vec![Slot { key: 0, tag: 0 }; 1];
            return (Table { slots, mask: 0 }, false);
        }
        let mut slots: Vec<Slot> = vec![Slot { key: 0, tag: 0 }; ns];
        proof {
            assert forall|s: int| 0 <= s < slots@.len() implies (#[trigger] slots@[s]).tag == 0 by {}
        }
        let mut ok = true;
        let mut t: usize = 0;
        while t < nt
            invariant
                nt == lists@.len(), t <= nt, part_ok(lists@, p, bb, ks, sc, f), b < np, bb == b as int,
                tab_sound(slots@, mask, p, bb, ks, sc),
                ok ==> forall|u: int, i: int| 0 <= u < t && 0 <= i < lists@[u]@.len() ==>
                    in_tab(slots@, (#[trigger] lists@[u]@[i]).0),
            decreases nt - t,
        {
            let list = &lists[t];
            let nl = list.len();
            let mut i: usize = 0;
            while i < nl
                invariant
                    nt == lists@.len(), t < nt, part_ok(lists@, p, bb, ks, sc, f), b < np, bb == b as int,
                    list@ == lists@[t as int]@, nl == list@.len(), i <= nl,
                    tab_sound(slots@, mask, p, bb, ks, sc),
                    ok ==> forall|u: int, j: int| 0 <= u < t && 0 <= j < lists@[u]@.len() ==>
                        in_tab(slots@, (#[trigger] lists@[u]@[j]).0),
                    ok ==> forall|j: int| 0 <= j < i ==> in_tab(slots@, (#[trigger] list@[j]).0),
                decreases nl - i,
            {
                let e = list[i];
                proof {
                    assert(entry_ok(ks, sc, lists@[t as int]@[i as int]));
                    assert(pid(p, lists@[t as int]@[i as int].0) == bb);
                }
                let ghost s0 = slots@;
                let placed = tab_insert(&mut slots, mask, e, Ghost(p), Ghost(bb), Ghost(ks), Ghost(sc));
                proof {
                    // occupied slots keep their keys: earlier witnesses stay
                    assert forall|u: int, j: int| ok && placed && 0 <= u < t && 0 <= j < lists@[u]@.len() implies
                        in_tab(slots@, (#[trigger] lists@[u]@[j]).0) by {
                        lemma_in_tab_keep(s0, slots@, lists@[u]@[j].0);
                    }
                    assert forall|j: int| ok && placed && 0 <= j < i + 1 implies in_tab(slots@, (#[trigger] list@[j]).0) by {
                        if j < i {
                            lemma_in_tab_keep(s0, slots@, list@[j].0);
                        }
                    }
                }
                ok = ok && placed;
                i = i + 1;
            }
            t = t + 1;
        }
        proof {
            if ok {
                assert forall|a: int| 0 <= a < ks.len() && passes(f, ks[a]) && pid(p, #[trigger] ks[a]) == bb implies in_tab(slots@, ks[a]) by {
                    assert(in_part(lists@, ks[a]));
                    let (u, j) = choose|u: int, j: int| 0 <= u < lists@.len() && 0 <= j < lists@[u]@.len()
                        && #[trigger] lists@[u]@[j].0 == ks[a];
                    assert(lists@[u]@[j].0 == ks[a]);
                }
            }
        }
        (Table { slots, mask }, ok)
    }
}

// ------------------------------------------------------------------------------------------------ the map

/// The map (see the module header): `src` gives the flags of POSITIONAL and LINEAR; `segs`: DENSE; `tabs`: HASHED;
/// `p`: the partitioner of DENSE and HASHED; `filt`: the keys the map answers.
pub struct KeyMap {
    pub mode: u8,
    pub base: i64,
    pub n: usize,
    pub keys: &'static [i64],
    pub src: FlagSrc,
    pub filt: Arc<Filter>,
    pub p: Parter,
    pub segs: Vec<Vec<u64>>,
    pub tabs: Vec<Table>,
}

/// The DENSE part of `map_ok`.
pub open spec fn dense_ok(p: Parter, segs: Seq<Vec<u64>>, keys: Seq<i64>, src: FlagSrc, f: Filter) -> bool {
    &&& !p.hashed && parter_wf(p)
    &&& keys_fit(p, keys, segs.len() as int)
    &&& forall|b: int| 0 <= b < segs.len() ==> seg_ok((#[trigger] segs[b])@, p, b, keys, src, f)
}

/// The HASHED part of `map_ok`.
pub open spec fn hashed_ok(p: Parter, tabs: Seq<Table>, keys: Seq<i64>, src: FlagSrc, f: Filter) -> bool {
    &&& p.hashed && parter_wf(p)
    &&& tabs.len() == (1u64 << p.pbits) as int
    &&& forall|b: int| 0 <= b < tabs.len() ==> tab_ok(#[trigger] tabs[b], p, b, keys, src, f)
}

/// `m` answers probes for the key column `keys`, with the flags of `m.src`, for the keys `m.filt` passes.
pub open spec fn map_ok(m: KeyMap, keys: Seq<i64>) -> bool {
    &&& keys_distinct(keys)
    &&& m.n == keys.len()
    &&& m.keys@ == keys
    &&& src_wf(m.src, keys.len() as int)
    &&& m.mode == POSITIONAL ==> forall|a: int| 0 <= a < keys.len() ==> #[trigger] keys[a] as int == m.base as int + a
    &&& m.mode == DENSE ==> dense_ok(m.p, m.segs@, keys, m.src, *m.filt)
    &&& m.mode == HASHED ==> hashed_ok(m.p, m.tabs@, keys, m.src, *m.filt)
    &&& m.mode == POSITIONAL || m.mode == LINEAR || m.mode == DENSE || m.mode == HASHED
}

/// The probe of key `k` (answered for every key the map's filter passes).
#[inline(always)]
pub fn probe(m: &KeyMap, k: i64, Ghost(keys): Ghost<Seq<i64>>) -> (r: (bool, bool))
    requires map_ok(*m, keys),
    ensures passes(*m.filt, k) ==> probe_ok(keys, m.src, k, r),
    no_unwind
{
    if m.mode == POSITIONAL {
        probe_positional(&m.src, m.base, m.n, k, Ghost(keys))
    } else if m.mode == DENSE {
        probe_dense(&m.p, &m.segs, k, Ghost(keys), Ghost(m.src), Ghost(fv(m.filt)))
    } else if m.mode == HASHED {
        probe_hashed(&m.p, &m.tabs, k, Ghost(keys), Ghost(m.src), Ghost(fv(m.filt)))
    } else {
        probe_linear(m.keys, &m.src, m.n, k)
    }
}

/// POSITIONAL: row `k - base`.
#[inline(always)]
fn probe_positional(src: &FlagSrc, base: i64, n: usize, k: i64, Ghost(keys): Ghost<Seq<i64>>) -> (r: (bool, bool))
    requires
        src_wf(*src, keys.len() as int), n == keys.len(),
        forall|a: int| 0 <= a < keys.len() ==> #[trigger] keys[a] as int == base as int + a,
    ensures probe_ok(keys, *src, k, r),
    no_unwind
{
    let d = k as i128 - base as i128;
    if 0 <= d && d < n as i128 {
        let a = d as usize;
        proof { assert(keys[a as int] as int == base as int + a); }
        let f = flag_of(src, a, Ghost(keys.len() as int));
        proof {
            assert forall|x: int| 0 <= x < keys.len() && #[trigger] keys[x] == k implies f == src_flag(*src, x) by {
                assert(keys[x] as int == base as int + x);
            }
        }
        (true, f)
    } else {
        proof {
            assert forall|x: int| 0 <= x < keys.len() implies #[trigger] keys[x] != k by {
                assert(keys[x] as int == base as int + x);
            }
        }
        (false, false)
    }
}

/// DENSE: the present and flag bits of the key's place in its partition's segment.
#[inline(always)]
fn probe_dense(p: &Parter, segs: &Vec<Vec<u64>>, k: i64, Ghost(keys): Ghost<Seq<i64>>, Ghost(src): Ghost<FlagSrc>,
    Ghost(fi): Ghost<Filter>) -> (r: (bool, bool))
    requires keys_distinct(keys), dense_ok(*p, segs@, keys, src, fi),
    ensures passes(fi, k) ==> probe_ok(keys, src, k, r),
    no_unwind
{
    let d = k as i128 - p.kmin as i128;
    if d < 0 || d > u64::MAX as i128 {
        proof { assert forall|x: int| 0 <= x < keys.len() implies #[trigger] keys[x] != k by { assert(in_off(*p, keys[x])); } }
        return (false, false);
    }
    let du = d as u64;
    let bu = du >> p.sh;
    if bu >= segs.len() as u64 {
        proof {
            assert forall|x: int| 0 <= x < keys.len() implies #[trigger] keys[x] != k by {
                assert(pid(*p, keys[x]) < segs@.len());
            }
        }
        return (false, false);
    }
    let b = bu as usize;
    proof {
        let sh = p.sh;
        assert(1u64 << sh >= 1) by (bit_vector) requires sh <= 36;
    }
    let l = du & ((1u64 << p.sh) - 1);
    proof {
        assert(du == off(*p, k));
        assert(b as int == pid(*p, k));
        assert(l == loc(*p, k));
        lemma_loc_bound(*p, k);
        lemma_place_word(l, p.sh);
        assert(seg_ok(segs@[b as int]@, *p, b as int, keys, src, fi));
    }
    let seg = &segs[b];
    let w = 2 * ((l >> 6u64) as usize);
    let s = l & 63u64;
    let pres = (seg[w] >> s) & 1u64 == 1u64;
    let f = (seg[w + 1] >> s) & 1u64 == 1u64;
    proof {
        assert(pres == seg_pres(seg@, l));
        assert(f == seg_flag(seg@, l));
        if pres {
            let a = choose|a: int| 0 <= a < keys.len() && pid(*p, #[trigger] keys[a]) == b && loc(*p, keys[a]) == l;
            assert(in_off(*p, keys[a]));
            lemma_dense_injective(*p, keys[a], k);
            assert(has_key(keys, k));
        } else {
            if passes(fi, k) {
                assert forall|x: int| 0 <= x < keys.len() implies #[trigger] keys[x] != k by {
                    if keys[x] == k { assert(seg_pres(seg@, loc(*p, keys[x]))); }
                }
            }
        }
    }
    (pres, f)
}

/// HASHED: the walk from the key's home slot in its partition's table.
#[inline(always)]
fn probe_hashed(p: &Parter, tabs: &Vec<Table>, k: i64, Ghost(keys): Ghost<Seq<i64>>, Ghost(src): Ghost<FlagSrc>,
    Ghost(fi): Ghost<Filter>) -> (r: (bool, bool))
    requires keys_distinct(keys), hashed_ok(*p, tabs@, keys, src, fi),
    ensures passes(fi, k) ==> probe_ok(keys, src, k, r),
    no_unwind
{
    let h = mix_exec(k as u64);
    let b = ((h >> 32u64) >> (32u64 - p.pbits)) as usize;
    proof {
        lemma_hpart_bound(h, p.pbits);
        let pb = p.pbits;
        assert((1u64 << pb) <= 0x1_0000) by (bit_vector) requires pb <= 16;
        assert(b as int == pid(*p, k));
    }
    let t = &tabs[b];
    proof { assert(tab_ok(tabs@[b as int], *p, b as int, keys, src, fi)); }
    match tab_find(&t.slots, t.mask, k, Ghost(*p), Ghost(b as int), Ghost(keys), Ghost(src)) {
        Some(s) => {
            let f = t.slots[s].tag == 2;
            proof {
                let sl = t.slots@[s as int];
                assert(entry_ok(keys, src, (sl.key, sl.tag == 2)));
                let a0 = choose|a: int| 0 <= a < keys.len() && #[trigger] keys[a] == sl.key && src_flag(src, a) == (sl.tag == 2);
                assert(has_key(keys, k));
                assert forall|x: int| 0 <= x < keys.len() && #[trigger] keys[x] == k implies f == src_flag(src, x) by {
                    if x != a0 { assert(keys[x] != keys[a0]); }
                }
            }
            (true, f)
        },
        None => {
            proof {
                if passes(fi, k) {
                    assert forall|x: int| 0 <= x < keys.len() implies #[trigger] keys[x] != k by {
                        if keys[x] == k {
                            assert(pid(*p, keys[x]) == b);
                            assert(in_tab(t.slots@, keys[x]));
                        }
                    }
                }
            }
            (false, false)
        },
    }
}

/// LINEAR: a search over all keys.
fn probe_linear(keys_col: &[i64], src: &FlagSrc, n: usize, k: i64) -> (r: (bool, bool))
    requires keys_distinct(keys_col@), src_wf(*src, keys_col@.len() as int), n == keys_col@.len(),
    ensures probe_ok(keys_col@, *src, k, r),
    no_unwind
{
    let ghost keys = keys_col@;
    let mut a: usize = 0;
    while a < n
        invariant
            keys == keys_col@, n == keys.len(), a <= n, keys_distinct(keys), src_wf(*src, keys.len() as int),
            forall|x: int| 0 <= x < a ==> #[trigger] keys[x] != k,
        decreases n - a,
    {
        if keys_col[a] == k {
            let f = flag_of(src, a, Ghost(keys.len() as int));
            proof {
                assert forall|x: int| 0 <= x < keys.len() && #[trigger] keys[x] == k implies f == src_flag(*src, x) by {
                    if x != a { assert(keys[x] != keys[a as int]); }
                }
            }
            return (true, f);
        }
        a = a + 1;
    }
    (false, false)
}

// ------------------------------------------------------------------------------------------------ building

/// Partitions for `workers`: one for a single worker, else the power of two at least `8 * workers` (at most 512, so
/// that a split task's open lists stay few), enough to spread keys clustered in part of the DENSE range.
fn part_bits(workers: usize) -> (r: u64)
    requires workers <= MAX_WORKERS,
    ensures r <= 9,
{
    if workers <= 1 {
        return 0;
    }
    let mut pb: u64 = 0;
    while pb < 9 && (1usize << pb) < 8 * workers
        invariant pb <= 9, workers <= MAX_WORKERS,
        decreases 9 - pb,
    {
        pb = pb + 1;
    }
    pb
}

/// Partitions of HASHED: at least `part_bits(workers)`, and enough that a partition's table holds about 64K
/// entries at most (its inserts stay in cache), at most 512.
fn hash_bits(workers: usize, n: usize) -> (r: u64)
    requires workers <= MAX_WORKERS,
    ensures r <= 9,
{
    let mut pb = part_bits(workers);
    while pb < 9 && (n >> pb) > 65_536
        invariant pb <= 9,
        decreases 9 - pb,
    {
        pb = pb + 1;
    }
    pb
}

/// Partitions of the filtered map: about one per worker (their tables build in parallel; few lists per split task),
/// and enough that a partition's table holds about 64K entries at most, at most 512.
fn filtered_bits(workers: usize, n: usize) -> (r: u64)
    requires workers <= MAX_WORKERS,
    ensures r <= 9,
{
    let mut pb: u64 = 0;
    while pb < 9 && ((1usize << pb) < workers || (n >> pb) > 65_536)
        invariant pb <= 9, workers <= MAX_WORKERS,
        decreases 9 - pb,
    {
        pb = pb + 1;
    }
    pb
}

/// The map of every key (filter of all keys) when the caller knows the layout facts of all rows: `pos` (every row `a`
/// holds `keys[0] + a`), `kmin` and `kmax` (the least and greatest key, when there are rows).
pub fn build_map_all(keys: &'static [i64], src: FlagSrc, pos: bool, kmin: i64, kmax: i64, workers: usize,
    dispatch: &mut Dispatch) -> (m: KeyMap)
    requires
        keys_distinct(keys@),
        src_wf(src, keys@.len() as int),
        pos && keys@.len() > 0 ==> forall|a: int| 0 <= a < keys@.len() ==> #[trigger] keys@[a] as int == keys@[0] as int + a,
        forall|a: int| 0 <= a < keys@.len() ==> kmin <= #[trigger] keys@[a] <= kmax,
        1 <= workers <= MAX_WORKERS,
    ensures map_ok(m, keys@), m.src == src, (*m.filt).all,
{
    let n = keys.len();
    let filt = Arc::new(Filter { all: true, words: Vec::new(), mask: 0, pmask: 0 });
    let dummy = Parter { hashed: false, kmin: 0, sh: 6, pbits: 0 };
    if n == 0 || pos {
        let base = if n == 0 { 0 } else { keys[0] };
        return KeyMap { mode: POSITIONAL, base, n, keys, src, filt, p: dummy, segs: Vec::new(), tabs: Vec::new() };
    }
    proof { assert(kmin <= keys@[0] <= kmax); }
    let pb = part_bits(workers);
    let range: u128 = (kmax as i128 - kmin as i128) as u128 + 1;
    if range <= DENSE_SPAN * (n as u128) && range <= 0x10_0000_0000 {
        let (p, segs) = build_dense(keys, &src, &filt, kmin, range, pb, workers, dispatch);
        KeyMap { mode: DENSE, base: kmin, n, keys, src, filt, p, segs, tabs: Vec::new() }
    } else {
        let (p, tabs, ok, _) = build_hashed(keys, &src, &filt, hash_bits(workers, n), n, workers, dispatch);
        if ok {
            KeyMap { mode: HASHED, base: kmin, n, keys, src, filt, p, segs: Vec::new(), tabs }
        } else {
            KeyMap { mode: LINEAR, base: kmin, n, keys, src, filt, p, segs: Vec::new(), tabs: Vec::new() }
        }
    }
}

/// The map of the keys `filt` passes (the caller needs no other probe): hashed tables of the passing rows' entries
/// (about `expect` of them; it only sizes the partitions), or POSITIONAL when the split finds every row `a` holding
/// `keys[0] + a`.
pub fn build_map_filtered(keys: &'static [i64], src: FlagSrc, filt: Arc<Filter>, expect: usize, workers: usize,
    dispatch: &mut Dispatch) -> (m: KeyMap)
    requires
        keys_distinct(keys@), src_wf(src, keys@.len() as int), filter_wf(*filt),
        1 <= workers <= MAX_WORKERS,
    ensures map_ok(m, keys@), m.src == src, *m.filt == *filt,
{
    let n = keys.len();
    let pb = filtered_bits(workers, expect);
    let (p, tabs, ok, pos) = build_hashed(keys, &src, &filt, pb, expect, workers, dispatch);
    if pos {
        let base = if n == 0 { 0 } else { keys[0] };
        return KeyMap { mode: POSITIONAL, base, n, keys, src, filt, p, segs: Vec::new(), tabs: Vec::new() };
    }
    if ok {
        KeyMap { mode: HASHED, base: 0, n, keys, src, filt, p, segs: Vec::new(), tabs }
    } else {
        KeyMap { mode: LINEAR, base: 0, n, keys, src, filt, p, segs: Vec::new(), tabs: Vec::new() }
    }
}

/// The DENSE segments: `2^pb` partitions of the key offsets `0..range`.
fn build_dense(keys: &'static [i64], src: &FlagSrc, filt: &Arc<Filter>, kmin: i64, range: u128, pb: u64, workers: usize,
    dispatch: &mut Dispatch) -> (r: (Parter, Vec<Vec<u64>>))
    requires
        keys_distinct(keys@), src_wf(*src, keys@.len() as int), filter_wf(**filt),
        1 <= range <= 0x10_0000_0000,
        forall|a: int| 0 <= a < keys@.len() ==> kmin <= #[trigger] keys@[a] && keys@[a] as int - kmin as int <= range - 1,
        pb <= 9, 1 <= workers <= MAX_WORKERS,
    ensures dense_ok(r.0, r.1@, keys@, *src, **filt),
{
    let ghost ks = keys@;
    let ghost sc = *src;
    let ghost f = fv(*filt);
    proof { assert(1usize << pb <= 512) by (bit_vector) requires pb <= 9; assert(1usize << pb >= 1) by (bit_vector) requires pb <= 9; }
    let np: usize = 1usize << pb;
    // the least shift with every offset's partition below np
    let r1: u128 = range - 1;
    let mut sh: u64 = 6;
    while sh < 36 && (r1 >> sh) >= np as u128
        invariant 6 <= sh <= 36,
        decreases 36 - sh,
    {
        sh = sh + 1;
    }
    let p = Parter { hashed: false, kmin, sh, pbits: 0 };
    proof {
        assert((r1 >> sh) < np as u128) by {
            if sh == 36 {
                assert(r1 < 0x10_0000_0000u128 ==> (r1 >> 36u64) == 0u128) by (bit_vector);
            }
        }
        assert forall|a: int| 0 <= a < ks.len() implies (p.hashed || in_off(p, #[trigger] ks[a])) && 0 <= pid(p, ks[a]) < np by {
            let d = off(p, ks[a]);
            assert(d as int == ks[a] as int - kmin as int);
            assert(d as u128 <= r1);
            lemma_shr_mono(d, r1, sh);
        }
    }
    let (all0, _) = split_all(keys, src, filt, p, np, workers, keys.len(), dispatch);
    let all = Arc::new(all0);
    let mut tasks: Vec<DenseTask> = Vec::new();
    let mut b: usize = 0;
    while b < np
        invariant
            b <= np, np <= 512, !p.hashed, parter_wf(p), keys_distinct(ks), keys_fit(p, ks, np as int),
            all_ok((*all)@, p, np as int, ks, sc, f),
            tasks@.len() == b,
            forall|t: int| 0 <= t < b ==> (#[trigger] tasks@[t]).pre() && tasks@[t].b == t && tasks@[t].p == p
                && tasks@[t].keys@ == ks && tasks@[t].src@ == sc && tasks@[t].filt@ == f,
        decreases np - b,
    {
        tasks.push(DenseTask { all: all.clone(), p, np, b, keys: Ghost(ks), src: Ghost(sc), filt: Ghost(f) });
        b = b + 1;
    }
    let ghost tasks0 = tasks@;
    let segs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { proof { assert(false); } Vec::new() },
    };
    proof {
        assert forall|b: int| 0 <= b < segs@.len() implies seg_ok((#[trigger] segs@[b])@, p, b, ks, sc, f) by {
            assert(tasks0[b].post(segs@[b]));
        }
        assert(segs@.len() == np);
    }
    (p, segs)
}

/// The HASHED tables: `2^pb` partitions by the top bits of the key mix; `false` if a table had no free slot; and
/// whether every row `a` holds `keys[0] + a`.
fn build_hashed(keys: &'static [i64], src: &FlagSrc, filt: &Arc<Filter>, pb: u64, expect: usize, workers: usize,
    dispatch: &mut Dispatch) -> (r: (Parter, Vec<Table>, bool, bool))
    requires
        keys_distinct(keys@), src_wf(*src, keys@.len() as int), filter_wf(**filt),
        pb <= 9, 1 <= workers <= MAX_WORKERS,
    ensures
        r.2 ==> hashed_ok(r.0, r.1@, keys@, *src, **filt),
        r.3 && keys@.len() > 0 ==> forall|a: int| 0 <= a < keys@.len() ==> #[trigger] keys@[a] as int == keys@[0] as int + a,
{
    let ghost ks = keys@;
    let ghost sc = *src;
    let ghost f = fv(*filt);
    proof { assert(1usize << pb <= 512) by (bit_vector) requires pb <= 9; assert(1usize << pb >= 1) by (bit_vector) requires pb <= 9; }
    let np: usize = 1usize << pb;
    let p = Parter { hashed: true, kmin: 0, sh: 6, pbits: pb };
    proof {
        assert((1u64 << pb) as int == np as int) by {
            assert(pb <= 9 ==> (1u64 << pb) as int == (1usize << pb) as int) by (bit_vector);
        }
        assert forall|a: int| 0 <= a < ks.len() implies (p.hashed || in_off(p, #[trigger] ks[a])) && 0 <= pid(p, ks[a]) < np by {
            lemma_hpart_bound(hkey(ks[a]), pb);
        }
    }
    // two split tasks per worker (smaller tasks balance threads that run slower: far memory, shared cores)
    let (all0, pos) = split_all(keys, src, filt, p, np, if workers > 1 { 2 * workers } else { 1 }, expect, dispatch);
    if pos {
        return (p, Vec::new(), false, true);
    }
    let mut byb = by_partition(all0, np, Ghost(p), Ghost(ks), Ghost(sc), Ghost(f));
    // the tasks in partition order, each moving its partition's lists (taken from the back)
    let ghost byb0 = byb@;
    let mut rev: Vec<HashTask> = Vec::new();
    let mut b: usize = np;
    while b > 0
        invariant
            b <= np, np <= 512, p.hashed, parter_wf(p), keys_fit(p, ks, np as int),
            byb@ == byb0.subrange(0, b as int), byb0.len() == np,
            forall|c: int| 0 <= c < np ==> part_ok(#[trigger] byb0[c]@, p, c, ks, sc, f),
            rev@.len() == np - b,
            forall|t: int| 0 <= t < np - b ==> (#[trigger] rev@[t]).pre() && rev@[t].b == np - 1 - t && rev@[t].p == p
                && rev@[t].np == np && rev@[t].keys@ == ks && rev@[t].src@ == sc && rev@[t].filt@ == f,
        decreases b,
    {
        let lists = match byb.pop() {
            Some(x) => x,
            None => { proof { assert(false); } Vec::new() },
        };
        proof { assert(lists == byb0[b - 1]); assert(byb@ =~= byb0.subrange(0, b - 1)); }
        b = b - 1;
        rev.push(HashTask { lists, p, np, b, keys: Ghost(ks), src: Ghost(sc), filt: Ghost(f) });
    }
    let ghost rev0 = rev@;
    let mut tasks: Vec<HashTask> = Vec::new();
    while rev.len() > 0
        invariant
            rev@ == rev0.subrange(0, rev@.len() as int), rev0.len() == np, tasks@.len() + rev@.len() == np,
            forall|t: int| 0 <= t < np ==> (#[trigger] rev0[t]).pre() && rev0[t].b == np - 1 - t && rev0[t].p == p
                && rev0[t].np == np && rev0[t].keys@ == ks && rev0[t].src@ == sc && rev0[t].filt@ == f,
            forall|t: int| 0 <= t < tasks@.len() ==> (#[trigger] tasks@[t]).pre() && tasks@[t].b == t && tasks@[t].p == p
                && tasks@[t].keys@ == ks && tasks@[t].src@ == sc && tasks@[t].filt@ == f,
        decreases rev@.len(),
    {
        let ghost k = rev@.len() - 1;
        let tk = match rev.pop() {
            Some(x) => x,
            None => { proof { assert(false); } HashTask { lists: Vec::new(), p, np, b: 0, keys: Ghost(ks), src: Ghost(sc), filt: Ghost(f) } },
        };
        proof { assert(tk == rev0[k]); assert(rev@ =~= rev0.subrange(0, k)); assert(np - 1 - k == tasks@.len()); }
        tasks.push(tk);
    }
    let ghost tasks0 = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { proof { assert(false); } Vec::new() },
    };
    let ghost outs0 = outs@;
    proof {
        assert forall|b: int| 0 <= b < np implies tasks0[b].post(#[trigger] outs0[b]) by {}
    }
    let mut outs = outs;
    let mut tabs: Vec<Table> = Vec::new();
    let mut ok = true;
    let mut b: usize = 0;
    while b < np
        invariant
            b <= np, outs0.len() == np, outs@ == outs0.subrange(b as int, np as int),
            tabs@.len() == b,
            forall|c: int| 0 <= c < np ==> tasks0[c].post(#[trigger] outs0[c]) && tasks0[c].b == c && tasks0[c].p == p
                && tasks0[c].keys@ == ks && tasks0[c].src@ == sc && tasks0[c].filt@ == f,
            forall|c: int| 0 <= c < b ==> tab_sound((#[trigger] tabs@[c]).slots@, tabs@[c].mask, p, c, ks, sc),
            ok ==> forall|c: int| 0 <= c < b ==> tab_complete((#[trigger] tabs@[c]).slots@, p, c, ks, f),
        decreases np - b,
    {
        let (t, t_ok) = outs.remove(0);
        proof {
            assert(outs0[b as int] == (t, t_ok));
            assert(outs@ == outs0.subrange(b + 1, np as int));
        }
        tabs.push(t);
        ok = ok && t_ok;
        b = b + 1;
    }
    proof {
        if ok {
            assert forall|c: int| 0 <= c < tabs@.len() implies tab_ok(#[trigger] tabs@[c], p, c, ks, sc, f) by {}
        }
    }
    (p, tabs, ok, false)
}

/// Shifting keeps the order.
proof fn lemma_shr_mono(x: u64, y: u128, sh: u64)
    requires x as int <= y as int, y < 0x10_0000_0000, sh < 64,
    ensures (x >> sh) as int <= (y >> sh) as int,
{
    let yy = y as u64;
    assert(yy as int == y as int);
    assert(x <= yy ==> (x >> sh) <= (yy >> sh)) by (bit_vector);
    assert(((y as u64) >> sh) as int == (y >> sh) as int) by (bit_vector) requires y < 0x10_0000_0000u128, sh < 64;
}

} // verus!
