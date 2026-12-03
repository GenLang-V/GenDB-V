//! Key -> tag maps. A table with a duplicate-free key column `keys` and a 2-bit tag per row (`rt`: row `r` is field
//! `r % 32` of word `r / 32`) gives every key value a tag (`ktag`: its row's tag, 0 when no row holds the key). A
//! `TagMap` answers `ktag` for any key in a few instructions; a query call builds it from the stored columns.
//!
//! Layouts (`TagMap`, meaning `tm_ok(m, g)`: every key `k` maps to `g(k)`):
//! - flat (`hashed == false`): field `o % 32` of `words[o / 32]` is the tag of key `kmin + o` for `o < len`; keys
//!   outside `kmin .. kmin + len` have tag 0. For positional keys (`keys[r] == kmin + r`) the row tags are already
//!   this layout (`tm_flat`); for keys spread over at most `DENSE` values per row `tm_build` writes it.
//! - hashed: the keys with a non-zero tag, in `1 << pbits` parts by their hash (`hpart`). Part `p` is an
//!   open-addressing table (`slots[p]`; a slot holds `key * 4 + tag`, 0 is empty) probed from the key's home slot
//!   (`hhome`, below `1 << hbits[p]`) towards the end, without wrap-around (an overflow area follows the home slots).
//!   Invariant (`slot_ok`): the slots from a key's home to its slot are all full, so a probe that meets an empty slot
//!   or the end proves the key absent. A bit filter per part (`filters[p]`, `1 << fbits[p]` bits, about 8 per key)
//!   has the bit of every key of the part set (`filter_ok`), so most absent keys are answered by one bit test.
//!
//! `tm_build` runs three parallel passes: `CountTask` counts each word range's tagged rows per part, `ScatterTask`
//! copies them, grouped by part, into a buffer sized by those counts (a count that falls short makes the build
//! answer `None`), and `PartTask` writes one part's words or table from every range's group of that part.
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::agent::tables::keys_unique;
use crate::agent::lines::{has_key, key_row, lemma_key_row};
use crate::agent::plan::{split_at, lemma_split};
use crate::agent::common::bits::*;

verus! {

/// Keys spread over at most this many values per row (or over at most `1 << 22` values) get the flat layout.
pub const DENSE: usize = 8;

/// The multiplier of the key hash (an odd 64-bit constant: the golden ratio).
pub const HMUL: u64 = 0x9E37_79B9_7F4A_7C15;

/// The low 58 bits of the hash (the home slot is taken from them; the top 6 bits pick the part).
pub const LOW58: u64 = 0x03FF_FFFF_FFFF_FFFF;

// ------------------------------------------------------------------------------------------------ meaning

/// The tag of row `r`.
pub open spec fn rtag(rt: Seq<u64>, r: int) -> int { field2(rt[r / 32], (r % 32) as u64) as int }

/// The tag of key `k`: its row's tag, 0 when no row holds `k`.
pub open spec fn ktag(keys: Seq<i64>, rt: Seq<u64>, k: i64) -> int {
    if has_key(keys, k) { rtag(rt, key_row(keys, k)) } else { 0 }
}

/// Every tag is a 2-bit value.
pub open spec fn tags_bounded(g: spec_fn(i64) -> int) -> bool {
    forall|k: i64| 0 <= #[trigger] g(k) <= 3
}

/// The tag of row `r` (a field of its word).
#[inline(always)]
pub fn row_tag(rt: &Vec<u64>, r: usize) -> (t: u64)
    requires r / 32 < rt@.len(),
    ensures t as int == rtag(rt@, r as int), t <= 3,
    no_unwind
{
    let w = rt[r / 32];
    proof { lemma_field2_max(w, (r % 32) as u64); }
    (w >> (2 * ((r % 32) as u64))) & 3u64
}

// ------------------------------------------------------------------------------------------------ hashing and slots

pub open spec fn khash(k: i64) -> u64 { (k as u64).wrapping_mul(HMUL) }

/// The part of key `k` among `1 << pbits` parts: the top `pbits` bits of its hash.
pub open spec fn hpart(k: i64, pbits: u64) -> u64 { (khash(k) >> 58u64) >> sub(6u64, pbits) }

/// The home slot of key `k` in a table of `1 << hb` home slots: the top `hb` of the low 58 hash bits.
pub open spec fn hhome(k: i64, hb: u64) -> u64 { (khash(k) & LOW58) >> sub(58u64, hb) }

pub proof fn lemma_hash_bounds(h: u64, pbits: u64, hb: u64)
    requires pbits <= 6, hb <= 58,
    ensures
        (h >> 58u64) >> sub(6u64, pbits) < (1u64 << pbits),
        (h & LOW58) >> sub(58u64, hb) < (1u64 << hb),
        (1u64 << pbits) <= 64, 1 <= (1u64 << pbits),
{
    assert(pbits <= 6 ==> (h >> 58u64) >> sub(6u64, pbits) < (1u64 << pbits)) by (bit_vector);
    assert(hb <= 58 ==> (h & 0x03FF_FFFF_FFFF_FFFFu64) >> sub(58u64, hb) < (1u64 << hb)) by (bit_vector);
    assert(pbits <= 6 ==> (1u64 << pbits) <= 64 && 1 <= (1u64 << pbits)) by (bit_vector);
}

/// The key of a slot.
pub open spec fn skey(v: u128) -> i64 { ((v / 4) as u64) as i64 }

/// The tag of a slot (1..3 when full).
pub open spec fn stag(v: u128) -> int { (v % 4) as int }

/// The slot of key `k` with tag `t`.
pub open spec fn senc(k: i64, t: int) -> u128 { ((k as u64) as int * 4 + t) as u128 }

/// A key survives the trip through its 64-bit word, and a word through its key.
pub proof fn lemma_casts(k: i64, x: u64)
    ensures (k as u64) as i64 == k, (x as i64) as u64 == x,
{
    assert((k as u64) as i64 == k) by (bit_vector);
    assert((x as i64) as u64 == x) by (bit_vector);
}

pub proof fn lemma_senc(k: i64, t: int)
    requires 1 <= t <= 3,
    ensures senc(k, t) != 0, skey(senc(k, t)) == k, stag(senc(k, t)) == t,
{
    lemma_casts(k, 0);
    let u = (k as u64) as int;
    assert(0 <= u < 0x1_0000_0000_0000_0000);
    let v = u * 4 + t;
    assert(v / 4 == u && v % 4 == t);
    assert(senc(k, t) as int == v);
}

fn enc(k: i64, t: u64) -> (v: u128)
    requires 1 <= t <= 3,
    ensures v == senc(k, t as int),
    no_unwind
{
    ((k as u64) as u128) * 4 + (t as u128)
}

/// The key of slot `v` equals `k` (compared as 64-bit words).
#[inline(always)]
fn slot_key_is(v: u128, k: i64) -> (b: bool)
    ensures b == (skey(v) == k),
    no_unwind
{
    let x = (v / 4) as u64;
    proof { lemma_casts(k, x); }
    x == (k as u64)
}

// ------------------------------------------------------------------------------------------------ the map

pub struct TagMap {
    pub hashed: bool,
    pub kmin: i64,
    pub len: usize,
    pub words: Vec<u64>,
    pub pbits: u64,
    pub slots: Vec<Vec<u128>>,
    pub hbits: Vec<u64>,
    pub filters: Vec<Vec<u64>>,
    pub fbits: Vec<u64>,
}

pub open spec fn flat_ok(m: TagMap, g: spec_fn(i64) -> int) -> bool {
    &&& m.kmin as int + m.len as int <= i64::MAX as int + 1
    &&& m.len as int <= 32 * m.words@.len()
    &&& forall|o: int| 0 <= o < m.len ==> #[trigger] field2(m.words@[o / 32], (o % 32) as u64) as int == g((m.kmin + o) as i64)
    &&& forall|k: i64| #[trigger] g(k) != 0 ==> m.kmin <= k < m.kmin + m.len
}

/// Slot `i` of part `p` is full with a key of this part whose home is at most `i`, and every slot from the home to
/// `i` is full.
pub open spec fn slot_ok(s: Seq<u128>, i: int, hb: u64, p: int, pbits: u64, g: spec_fn(i64) -> int) -> bool {
    let k = skey(s[i]);
    &&& 1 <= stag(s[i]) && g(k) == stag(s[i])
    &&& hpart(k, pbits) as int == p
    &&& hhome(k, hb) as int <= i
    &&& forall|j: int| hhome(k, hb) as int <= j <= i ==> #[trigger] s[j] != 0
}

pub open spec fn table_ok(s: Seq<u128>, hb: u64, p: int, pbits: u64, g: spec_fn(i64) -> int) -> bool {
    &&& hb <= 40 && (1u64 << hb) as int <= s.len()
    &&& forall|i: int| 0 <= i < s.len() && #[trigger] s[i] != 0 ==> slot_ok(s, i, hb, p, pbits, g)
    &&& forall|k: i64| #[trigger] g(k) != 0 && hpart(k, pbits) as int == p ==>
        exists|i: int| 0 <= i < s.len() && s[i] != 0 && #[trigger] skey(s[i]) == k
}

/// Bit `i` of a bit filter.
pub open spec fn fbit(f: Seq<u64>, i: u64) -> bool { bit(f[(i / 64) as int], i % 64) }

/// Part `p`'s filter: `1 << fb` bits; the bit at `hhome(k, fb)` of every key `k` of the part is set.
pub open spec fn filter_ok(f: Seq<u64>, fb: u64, p: int, pbits: u64, g: spec_fn(i64) -> int) -> bool {
    &&& 6 <= fb <= 26 && f.len() * 64 == (1u64 << fb) as int
    &&& forall|k: i64| #[trigger] g(k) != 0 && hpart(k, pbits) as int == p ==> fbit(f, hhome(k, fb))
}

pub open spec fn hash_ok(m: TagMap, g: spec_fn(i64) -> int) -> bool {
    &&& m.pbits <= 6
    &&& m.slots@.len() == (1u64 << m.pbits) as int && m.hbits@.len() == m.slots@.len()
    &&& m.filters@.len() == m.slots@.len() && m.fbits@.len() == m.slots@.len()
    &&& forall|p: int| 0 <= p < m.slots@.len() ==> table_ok(#[trigger] m.slots@[p]@, m.hbits@[p], p, m.pbits, g)
    &&& forall|p: int| 0 <= p < m.slots@.len() ==> filter_ok(#[trigger] m.filters@[p]@, m.fbits@[p], p, m.pbits, g)
}

/// `m` maps every key `k` to `g(k)`.
pub open spec fn tm_ok(m: TagMap, g: spec_fn(i64) -> int) -> bool {
    &&& tags_bounded(g)
    &&& if m.hashed { hash_ok(m, g) } else { flat_ok(m, g) }
}

/// The tag of key `k`.
#[inline(always)]
pub fn tm_get(m: &TagMap, k: i64, Ghost(g): Ghost<spec_fn(i64) -> int>) -> (t: u64)
    requires tm_ok(*m, g),
    ensures t as int == g(k), t <= 3,
    no_unwind
{
    if !m.hashed {
        let o: u64 = if k >= m.kmin { (k as i128 - m.kmin as i128) as u64 } else { u64::MAX };
        if o < m.len as u64 {
            let ou = o as usize;
            proof {
                assert(ou / 32 < m.words@.len()) by (nonlinear_arith)
                    requires ou < m.len, m.len as int <= 32 * m.words@.len();
                assert(field2(m.words@[(ou / 32) as int], (ou % 32) as u64) as int == g((m.kmin + ou) as i64));
                assert((m.kmin + ou) as i64 == k);
            }
            let w = m.words[ou / 32];
            proof { lemma_field2_max(w, (ou % 32) as u64); }
            (w >> (2 * ((ou % 32) as u64))) & 3u64
        } else {
            proof {
                if g(k) != 0 {
                    assert(m.kmin <= k < m.kmin + m.len);
                }
            }
            0
        }
    } else {
        hash_get(m, k, Ghost(g))
    }
}

/// A probe of part `p` that passed only other keys' slots from `k`'s home to `i` and stopped at an empty slot or the
/// end proves `k` absent.
proof fn lemma_table_absent(s: Seq<u128>, hb: u64, p: int, pbits: u64, g: spec_fn(i64) -> int, k: i64, i: int)
    requires
        table_ok(s, hb, p, pbits, g), hpart(k, pbits) as int == p,
        hhome(k, hb) as int <= i <= s.len(),
        forall|j: int| hhome(k, hb) as int <= j < i ==> #[trigger] s[j] != 0 && skey(s[j]) != k,
        i == s.len() || s[i] == 0,
    ensures g(k) == 0,
{
    if g(k) != 0 {
        let i2 = choose|i2: int| 0 <= i2 < s.len() && s[i2] != 0 && #[trigger] skey(s[i2]) == k;
        assert(slot_ok(s, i2, hb, p, pbits, g));
        if i2 < i {
            assert(skey(s[i2]) != k);
        } else {
            assert(s[i] != 0);
        }
    }
}

#[inline(always)]
fn hash_get(m: &TagMap, k: i64, Ghost(g): Ghost<spec_fn(i64) -> int>) -> (t: u64)
    requires m.hashed, tm_ok(*m, g),
    ensures t as int == g(k), t <= 3,
    no_unwind
{
    let h = (k as u64).wrapping_mul(HMUL);
    let pb = m.pbits;
    proof { lemma_hash_bounds(h, pb, 0); }
    let p = ((h >> 58u64) >> (6 - pb)) as usize;
    assert(p as int == hpart(k, pb) as int);
    let f = &m.filters[p];
    let fb = m.fbits[p];
    proof {
        assert(filter_ok(m.filters@[p as int]@, fb, p as int, pb, g));
        lemma_hash_bounds(h, pb, fb);
    }
    let fi = (h & LOW58) >> (58 - fb);
    assert(fi == hhome(k, fb));
    let flen = f.len();
    assert(fi / 64 < flen);
    let fw = f[(fi / 64) as usize];
    if (fw >> (fi % 64)) & 1u64 == 0 {
        proof {
            assert(fw == f@[(fi / 64) as int]);
            assert(!bit(fw, fi % 64));
            assert(!fbit(f@, fi));
            if g(k) != 0 {
                assert(fbit(f@, hhome(k, fb)));
            }
        }
        return 0;
    }
    let s = &m.slots[p];
    let hb = m.hbits[p];
    proof {
        assert(table_ok(m.slots@[p as int]@, hb, p as int, pb, g));
        lemma_hash_bounds(h, pb, hb);
    }
    let n = s.len();
    let mut i = ((h & LOW58) >> (58 - hb)) as usize;
    let ghost home = i as int;
    assert(home == hhome(k, hb) as int);
    while i < n
        invariant
            m.hashed, tm_ok(*m, g), p < m.slots@.len(), *s == m.slots@[p as int], hb == m.hbits@[p as int],
            hpart(k, pb) as int == p, pb == m.pbits, n == s@.len(),
            home == hhome(k, hb) as int, home <= i <= n,
            forall|j: int| home <= j < i ==> #[trigger] s@[j] != 0 && skey(s@[j]) != k,
        decreases n - i,
    {
        let v = s[i];
        if v == 0 {
            proof { lemma_table_absent(s@, hb, p as int, pb, g, k, i as int); }
            return 0;
        }
        if slot_key_is(v, k) {
            proof { assert(slot_ok(s@, i as int, hb, p as int, pb, g)); }
            return (v % 4) as u64;
        }
        assert(s@[i as int] != 0 && skey(s@[i as int]) != k);
        let ghost i0 = i as int;
        i = i + 1;
        proof {
            assert forall|j: int| home <= j < i implies #[trigger] s@[j] != 0 && skey(s@[j]) != k by {
                if j == i0 { assert(skey(s@[i0]) != k); }
            }
        }
    }
    proof { lemma_table_absent(s@, hb, p as int, pb, g, k, i as int); }
    0
}

/// The flat map of positional keys: `words` are the row tags and key `kmin + r` is row `r`.
pub fn tm_flat(words: Vec<u64>, kmin: i64, len: usize, Ghost(keys): Ghost<Seq<i64>>, Ghost(g): Ghost<spec_fn(i64) -> int>) -> (m: TagMap)
    requires
        tags_bounded(g), keys.len() == len, len as int <= 32 * words@.len(),
        kmin as int + len as int <= i64::MAX as int + 1,
        forall|r: int| 0 <= r < len ==> #[trigger] keys[r] as int == kmin + r,
        forall|k: i64| #[trigger] g(k) == ktag(keys, words@, k),
    ensures tm_ok(m, g), !m.hashed,
{
    let m = TagMap { hashed: false, kmin, len, words, pbits: 0, slots: Vec::new(), hbits: Vec::new(), filters: Vec::new(), fbits: Vec::new() };
    proof {
        assert forall|o: int| 0 <= o < m.len implies #[trigger] field2(m.words@[o / 32], (o % 32) as u64) as int == g((m.kmin + o) as i64) by {
            let k = (kmin + o) as i64;
            assert(keys[o] == k);
            assert(has_key(keys, k));
            lemma_key_row(keys, k);
            let r = key_row(keys, k);
            assert(keys[r] as int == kmin + r);
        }
        assert forall|k: i64| #[trigger] g(k) != 0 implies m.kmin <= k < m.kmin + m.len by {
            lemma_key_row(keys, k);
            let r = key_row(keys, k);
            assert(keys[r] as int == kmin + r);
        }
    }
    m
}

/// The map of a table without rows: every key has tag 0.
pub fn tm_empty(Ghost(g): Ghost<spec_fn(i64) -> int>) -> (m: TagMap)
    requires forall|k: i64| #[trigger] g(k) == 0,
    ensures tm_ok(m, g), !m.hashed,
{
    let mut words: Vec<u64> = Vec::new();
    words.push(0);
    TagMap { hashed: false, kmin: 0, len: 0, words, pbits: 0, slots: Vec::new(), hbits: Vec::new(), filters: Vec::new(), fbits: Vec::new() }
}

// ------------------------------------------------------------------------------------------------ partitioning a build

/// How a build splits the keys into parts: by hash (`1 << pbits` parts) or by key range (`np` ranges of `width`
/// keys from `kmin`; every key of the table lies in `kmin ..= kmax`).
#[derive(Clone, Copy)]
pub struct Parting {
    pub hashed: bool,
    pub kmin: i64,
    pub kmax: i64,
    pub width: u64,
    pub pbits: u64,
    pub np: usize,
}

pub open spec fn parting_ok(pt: Parting) -> bool {
    &&& 1 <= pt.np <= MAX_WORKERS
    &&& pt.hashed ==> pt.pbits <= 6 && pt.np as int == (1u64 << pt.pbits) as int
    &&& !pt.hashed ==> {
        &&& pt.kmin <= pt.kmax && 32 <= pt.width && pt.width % 32 == 0
        &&& pt.kmax - pt.kmin < pt.width as int * pt.np as int
        &&& pt.width as int * pt.np as int <= 0x1_0000_0000_0000
    }
}

/// The part of key `k`.
pub open spec fn kpart(pt: Parting, k: i64) -> int {
    if pt.hashed { hpart(k, pt.pbits) as int } else if k < pt.kmin { -1 } else { (k - pt.kmin) / (pt.width as int) }
}

/// Every key of the column lies in `kmin ..= kmax`.
pub open spec fn keys_within(keys: Seq<i64>, kmin: i64, kmax: i64) -> bool {
    forall|r: int| 0 <= r < keys.len() ==> kmin <= #[trigger] keys[r] <= kmax
}

#[inline(always)]
pub fn part_of(pt: &Parting, k: i64) -> (p: usize)
    requires parting_ok(*pt), pt.hashed || (pt.kmin <= k <= pt.kmax),
    ensures p as int == kpart(*pt, k), p < pt.np,
    no_unwind
{
    if pt.hashed {
        let h = (k as u64).wrapping_mul(HMUL);
        proof { lemma_hash_bounds(h, pt.pbits, 0); }
        ((h >> 58u64) >> (6 - pt.pbits)) as usize
    } else {
        let o = (k as i128 - pt.kmin as i128) as u64;
        proof {
            assert((o as int) / (pt.width as int) < (pt.np as int)) by (nonlinear_arith)
                requires 0 <= o as int, o as int <= pt.kmax - pt.kmin, pt.kmax - pt.kmin < pt.width as int * pt.np as int, pt.width > 0;
        }
        (o / pt.width) as usize
    }
}

/// An entry of part `p`: a full slot value whose key is in part `p` and whose tag is the key's tag.
pub open spec fn entry_ok(v: u128, g: spec_fn(i64) -> int, pt: Parting, p: int) -> bool {
    &&& 1 <= stag(v) && g(skey(v)) == stag(v)
    &&& kpart(pt, skey(v)) == p
}

/// Group starts: `np + 1` non-decreasing offsets ending at the buffer length.
pub open spec fn offs_ok(offs: Seq<usize>, np: int, blen: int) -> bool {
    &&& offs.len() == np + 1 && offs[np] == blen
    &&& forall|a: int, b: int| 0 <= a <= b <= np ==> #[trigger] offs[a] <= #[trigger] offs[b]
}

/// A scatter's result: group `p` of `buf` is `offs[p] .. cur[p]`, holds entries of part `p`, and lists every tagged
/// row of words `wl..wh`.
pub open spec fn scatter_ok(buf: Seq<u128>, offs: Seq<usize>, cur: Seq<usize>, keys: Seq<i64>, rt: Seq<u64>,
    g: spec_fn(i64) -> int, pt: Parting, n: int, wl: int, wh: int) -> bool {
    &&& offs_ok(offs, pt.np as int, buf.len() as int) && cur.len() == pt.np
    &&& forall|p: int| 0 <= p < pt.np ==> offs[p] <= #[trigger] cur[p] <= offs[p + 1]
    &&& forall|p: int, j: int| 0 <= p < pt.np && offs[p] <= j < cur[p] ==> #[trigger] entry_ok(buf[j], g, pt, p)
    &&& forall|r: int| 32 * wl <= r < 32 * wh && r < n && #[trigger] rtag(rt, r) != 0 ==>
        exists|j: int| offs[kpart(pt, keys[r])] <= j < cur[kpart(pt, keys[r])] && #[trigger] skey(buf[j]) == keys[r]
}

/// The inputs of a count or scatter task: the key column, the row tags and the parting.
pub open spec fn rows_ok(keys: Seq<i64>, rt: Seq<u64>, n: int, pt: Parting) -> bool {
    &&& keys.len() == n && rt.len() == n / 32 + 1 && n < usize::MAX / 2
    &&& parting_ok(pt) && (!pt.hashed ==> keys_within(keys, pt.kmin, pt.kmax))
    &&& keys_unique(keys)
}

// ------------------------------------------------------------------------------------------------ pass 1: counts

pub struct CountTask {
    pub keys: &'static [i64],
    pub rt: Arc<Vec<u64>>,
    pub n: usize,
    pub pt: Parting,
    pub wl: usize,
    pub wh: usize,
    pub counts: Vec<usize>,
}

impl WorkerTask for CountTask {
    type Output = Vec<usize>;

    open spec fn pre(&self) -> bool {
        &&& rows_ok(self.keys@, self.rt@, self.n as int, self.pt)
        &&& self.wl <= self.wh <= self.rt@.len()
        &&& self.counts@.len() == self.pt.np
    }

    open spec fn post(&self, out: Vec<usize>) -> bool {
        out@.len() == self.pt.np
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.wl as u64, self.wh as u64)
    }

    fn run(self) -> (out: Vec<usize>) {
        let rt: &Vec<u64> = &*self.rt;
        let mut counts = self.counts;
        let n = self.n;
        let mut w = self.wl;
        while w < self.wh
            invariant
                rows_ok(self.keys@, rt@, n as int, self.pt), n == self.n, rt@ == self.rt@,
                self.wl <= w <= self.wh <= rt@.len(), counts@.len() == self.pt.np,
            decreases self.wh - w,
        {
            let word = rt[w];
            if word != 0 {
                let mut f: usize = 0;
                while f < 32
                    invariant
                        rows_ok(self.keys@, rt@, n as int, self.pt), n == self.n,
                        w < rt@.len(), f <= 32, counts@.len() == self.pt.np,
                    decreases 32 - f,
                {
                    let r = 32 * w + f;
                    let t = (word >> (2 * (f as u64))) & 3u64;
                    if t != 0 && r < n {
                        let k = self.keys[r];
                        let p = part_of(&self.pt, k);
                        let c = counts[p];
                        if c < usize::MAX {
                            counts[p] = c + 1;
                        }
                    }
                    f = f + 1;
                }
            }
            w = w + 1;
        }
        counts
    }
}

// ------------------------------------------------------------------------------------------------ pass 2: scatter

pub struct ScatterTask {
    pub keys: &'static [i64],
    pub rt: Arc<Vec<u64>>,
    pub n: usize,
    pub pt: Parting,
    pub wl: usize,
    pub wh: usize,
    pub offs: Vec<usize>,
    pub cur: Vec<usize>,
    pub buf: Vec<u128>,
    pub g: Ghost<spec_fn(i64) -> int>,
}

/// The state of a scatter after the rows before `rend` of words `wl..`.
pub open spec fn scatter_state(buf: Seq<u128>, offs: Seq<usize>, cur: Seq<usize>, keys: Seq<i64>, rt: Seq<u64>,
    g: spec_fn(i64) -> int, pt: Parting, n: int, wl: int, rend: int) -> bool {
    &&& offs_ok(offs, pt.np as int, buf.len() as int) && cur.len() == pt.np
    &&& forall|p: int| 0 <= p < pt.np ==> offs[p] <= #[trigger] cur[p] <= offs[p + 1]
    &&& forall|p: int, j: int| 0 <= p < pt.np && offs[p] <= j < cur[p] ==> #[trigger] entry_ok(buf[j], g, pt, p)
    &&& forall|r: int| 32 * wl <= r < rend && r < n && #[trigger] rtag(rt, r) != 0 ==>
        exists|j: int| offs[kpart(pt, keys[r])] <= j < cur[kpart(pt, keys[r])] && #[trigger] skey(buf[j]) == keys[r]
}

/// Add tagged row `r` (key `k`, tag `t`) to its group: `None` when the group is full.
fn scatter_row(buf: &mut Vec<u128>, cur: &mut Vec<usize>, offs: &Vec<usize>, pt: &Parting, k: i64, t: u64, r: usize,
    Ghost(keys): Ghost<Seq<i64>>, Ghost(rt): Ghost<Seq<u64>>, Ghost(g): Ghost<spec_fn(i64) -> int>, Ghost(n): Ghost<int>,
    Ghost(wl): Ghost<int>) -> (ok: bool)
    requires
        rows_ok(keys, rt, n, *pt), forall|kk: i64| #[trigger] g(kk) == ktag(keys, rt, kk),
        scatter_state(old(buf)@, offs@, old(cur)@, keys, rt, g, *pt, n, wl, r as int),
        0 <= wl, 32 * wl <= r < n, keys[r as int] == k, 1 <= t <= 3, t as int == rtag(rt, r as int),
    ensures
        ok ==> scatter_state(final(buf)@, offs@, final(cur)@, keys, rt, g, *pt, n, wl, r + 1),
        final(buf)@.len() == old(buf)@.len(),
    no_unwind
{
    proof { if !pt.hashed { assert(pt.kmin <= keys[r as int] <= pt.kmax); } }
    let p = part_of(pt, k);
    let c = cur[p];
    if c >= offs[p + 1] {
        return false;
    }
    let v = enc(k, t);
    let ghost (buf0, cur0) = (buf@, cur@);
    proof {
        lemma_senc(k, t as int);
        lemma_key_row(keys, k);
        assert(has_key(keys, k));
        assert(key_row(keys, k) == r as int);
        assert(offs@[p as int] <= offs@[pt.np as int]);
    }
    buf[c] = v;
    cur[p] = c + 1;
    proof {
        let bb = buf@;
        let cc = cur@;
        assert forall|q: int| 0 <= q < pt.np implies offs@[q] <= #[trigger] cc[q] <= offs@[q + 1] by {
            if q != p { assert(cc[q] == cur0[q]); }
        }
        assert forall|q: int, j: int| 0 <= q < pt.np && offs@[q] <= j < cc[q] implies #[trigger] entry_ok(bb[j], g, *pt, q) by {
            if j == c {
                if q != p {
                    if q < p { assert(offs@[q + 1] <= offs@[p as int]); } else { assert(offs@[p + 1] <= offs@[q]); }
                }
            } else {
                assert(bb[j] == buf0[j]);
                if q == p { assert(j < cur0[q]); } else { assert(cc[q] == cur0[q]); }
            }
        }
        assert forall|rr: int| 32 * wl <= rr < r + 1 && rr < n && #[trigger] rtag(rt, rr) != 0 implies
            exists|j: int| offs@[kpart(*pt, keys[rr])] <= j < cc[kpart(*pt, keys[rr])] && #[trigger] skey(bb[j]) == keys[rr] by {
            if rr == r {
                assert(skey(bb[c as int]) == keys[rr]);
            } else {
                let q = kpart(*pt, keys[rr]);
                if !pt.hashed { assert(pt.kmin <= keys[rr] <= pt.kmax); }
                assert(0 <= q < pt.np) by {
                    if pt.hashed {
                        lemma_hash_bounds(khash(keys[rr]), pt.pbits, 0);
                    } else {
                        assert((keys[rr] - pt.kmin) / (pt.width as int) < pt.np as int) by (nonlinear_arith)
                            requires 0 <= keys[rr] - pt.kmin, keys[rr] - pt.kmin < pt.width as int * pt.np as int, pt.width > 0;
                    }
                }
                let j = choose|j: int| offs@[q] <= j < cur0[q] && #[trigger] skey(buf0[j]) == keys[rr];
                assert(j != c) by {
                    if q == p { assert(j < cur0[q]); }
                    else if q < p { assert(cur0[q] <= offs@[q + 1] && offs@[q + 1] <= offs@[p as int]); }
                    else { assert(offs@[p + 1] <= offs@[q]); }
                }
                assert(bb[j] == buf0[j]);
                if q == p { assert(cc[q] == c + 1); } else { assert(cc[q] == cur0[q]); }
            }
        }
    }
    true
}

impl WorkerTask for ScatterTask {
    type Output = (Vec<u128>, Vec<usize>, Vec<usize>, bool);

    open spec fn pre(&self) -> bool {
        &&& rows_ok(self.keys@, self.rt@, self.n as int, self.pt)
        &&& forall|k: i64| #[trigger] (self.g@)(k) == ktag(self.keys@, self.rt@, k)
        &&& self.wl <= self.wh <= self.rt@.len()
        &&& offs_ok(self.offs@, self.pt.np as int, self.buf@.len() as int)
        &&& self.cur@.len() == self.pt.np
        &&& forall|p: int| 0 <= p < self.pt.np ==> #[trigger] self.cur@[p] == self.offs@[p]
    }

    open spec fn post(&self, out: (Vec<u128>, Vec<usize>, Vec<usize>, bool)) -> bool {
        &&& out.1@ == self.offs@
        &&& out.3 ==> scatter_ok(out.0@, out.1@, out.2@, self.keys@, self.rt@, self.g@, self.pt, self.n as int,
            self.wl as int, self.wh as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.wl as u64, self.wh as u64)
    }

    fn run(self) -> (out: (Vec<u128>, Vec<usize>, Vec<usize>, bool)) {
        let rt: &Vec<u64> = &*self.rt;
        let ghost g = self.g@;
        let ghost keys = self.keys@;
        let ghost wl = self.wl as int;
        let n = self.n;
        let offs = self.offs;
        let mut cur = self.cur;
        let mut buf = self.buf;
        let mut w = self.wl;
        proof {
            assert forall|p: int| 0 <= p < self.pt.np implies offs@[p] <= #[trigger] cur@[p] <= offs@[p + 1] by {
                assert(offs@[p] <= offs@[p + 1]);
            }
        }
        while w < self.wh
            invariant
                rows_ok(keys, rt@, n as int, self.pt), n == self.n, rt@ == self.rt@, keys == self.keys@,
                forall|k: i64| #[trigger] g(k) == ktag(keys, rt@, k),
                self.wl <= w <= self.wh <= rt@.len(), offs@ == self.offs@, wl == self.wl as int,
                scatter_state(buf@, offs@, cur@, keys, rt@, g, self.pt, n as int, wl, 32 * w),
            decreases self.wh - w,
        {
            let word = rt[w];
            let mut f: usize = 0;
            while f < 32
                invariant
                    rows_ok(keys, rt@, n as int, self.pt), n == self.n, keys == self.keys@,
                    forall|k: i64| #[trigger] g(k) == ktag(keys, rt@, k),
                    self.wl <= w < self.wh <= rt@.len(), word == rt@[w as int], f <= 32, offs@ == self.offs@, wl == self.wl as int,
                    scatter_state(buf@, offs@, cur@, keys, rt@, g, self.pt, n as int, wl, 32 * w + f),
                decreases 32 - f,
            {
                let r = 32 * w + f;
                let t = (word >> (2 * (f as u64))) & 3u64;
                proof {
                    assert(r / 32 == w && r % 32 == f);
                    assert(t as int == rtag(rt@, r as int));
                    lemma_field2_max(word, f as u64);
                }
                if t != 0 && r < n {
                    let k = self.keys[r];
                    if !scatter_row(&mut buf, &mut cur, &offs, &self.pt, k, t, r, Ghost(keys), Ghost(rt@), Ghost(g), Ghost(n as int), Ghost(wl)) {
                        return (buf, offs, cur, false);
                    }
                } else {
                    proof {
                        let bb = buf@;
                        let cc = cur@;
                        assert forall|rr: int| 32 * wl <= rr < r + 1 && rr < n && #[trigger] rtag(rt@, rr) != 0 implies
                            exists|j: int| offs@[kpart(self.pt, keys[rr])] <= j < cc[kpart(self.pt, keys[rr])] && #[trigger] skey(bb[j]) == keys[rr] by {
                            assert(rr < r);
                        }
                    }
                }
                f = f + 1;
            }
            w = w + 1;
        }
        (buf, offs, cur, true)
    }
}

// ------------------------------------------------------------------------------------------------ pass 3: parts

/// The groups of part `p` in every scatter output are entries of part `p`, and together they list every key of
/// part `p` with a non-zero tag.
pub open spec fn groups_ok(bufs: Seq<Vec<u128>>, offs: Seq<Vec<usize>>, curs: Seq<Vec<usize>>, nt: int,
    g: spec_fn(i64) -> int, pt: Parting, p: int) -> bool {
    &&& bufs.len() == nt && offs.len() == nt && curs.len() == nt && 0 <= p < pt.np
    &&& forall|t: int| 0 <= t < nt ==> {
        &&& (#[trigger] offs[t])@.len() == pt.np + 1 && curs[t]@.len() == pt.np
        &&& offs[t]@[p] <= curs[t]@[p] <= bufs[t]@.len()
    }
    &&& forall|t: int, j: int| 0 <= t < nt && offs[t]@[p] <= j < curs[t]@[p] ==> entry_ok(#[trigger] bufs[t]@[j], g, pt, p)
    &&& forall|k: i64| #[trigger] g(k) != 0 && kpart(pt, k) == p ==>
        exists|t: int, j: int| 0 <= t < nt && offs[t]@[p] <= j < curs[t]@[p] && #[trigger] skey(bufs[t]@[j]) == k
}

/// Entry `j` of range `t` comes before position `(tc, jc)` of the part's walk.
pub open spec fn walked(offs: Seq<Vec<usize>>, curs: Seq<Vec<usize>>, p: int, t: int, j: int, tc: int, jc: int) -> bool {
    offs[t]@[p] <= j < curs[t]@[p] && (t < tc || (t == tc && j < jc))
}

pub struct PartTask {
    pub hashed: bool,
    pub p: usize,
    pub pt: Parting,
    pub nt: usize,
    pub bufs: Arc<Vec<Vec<u128>>>,
    pub offs: Arc<Vec<Vec<usize>>>,
    pub curs: Arc<Vec<Vec<usize>>>,
    /// flat: the part's words (`width / 32`, zero)
    pub words: Vec<u64>,
    /// hashed: the part's table (zero) and its home bits; its bit filter (zero) and the filter's bits
    pub slots: Vec<u128>,
    pub hb: u64,
    pub filt: Vec<u64>,
    pub fb: u64,
    pub g: Ghost<spec_fn(i64) -> int>,
}

/// A flat part: field `o % 32` of `words[o / 32]` is the tag of key `kmin + p * width + o` for the keys up to `kmax`.
pub open spec fn flat_part_ok(words: Seq<u64>, pt: Parting, p: int, g: spec_fn(i64) -> int) -> bool {
    &&& words.len() == pt.width / 32
    &&& forall|o: int| 0 <= o < pt.width && p * pt.width + o <= pt.kmax - pt.kmin ==>
        #[trigger] field2(words[o / 32], (o % 32) as u64) as int == g((pt.kmin + p * pt.width + o) as i64)
}

pub open spec fn part_pre(x: PartTask) -> bool {
    &&& parting_ok(x.pt) && x.hashed == x.pt.hashed && x.p < x.pt.np && x.nt <= MAX_WORKERS
    &&& tags_bounded(x.g@)
    &&& groups_ok(x.bufs@, x.offs@, x.curs@, x.nt as int, x.g@, x.pt, x.p as int)
    &&& !x.hashed ==> x.words@ == Seq::new((x.pt.width / 32) as nat, |_i: int| 0u64)
    &&& x.hashed ==> x.hb <= 40 && (1u64 << x.hb) as int <= x.slots@.len() && forall|i: int| 0 <= i < x.slots@.len() ==> #[trigger] x.slots@[i] == 0
    &&& x.hashed ==> 6 <= x.fb <= 26 && x.filt@.len() * 64 == (1u64 << x.fb) as int
}

/// Setting bit `t` keeps every set bit and sets `t`.
proof fn lemma_bit_or(m: u64, t: u64, u: u64)
    requires t < 64, u < 64,
    ensures bit(m | (1u64 << t), u) == (u == t || bit(m, u)),
{
    assert((t < 64 && u < 64) ==> (((m | (1u64 << t)) >> u) & 1u64 == 1u64) == (u == t || (m >> u) & 1u64 == 1u64)) by (bit_vector);
}

/// The hashed part's filter while walking the groups: the bit of every walked entry's key is set.
pub open spec fn filt_walk_ok(filt: Seq<u64>, x: PartTask, tc: int, jc: int) -> bool {
    &&& filt.len() == x.filt@.len()
    &&& forall|t: int, j: int| 0 <= t < x.nt && #[trigger] walked(x.offs@, x.curs@, x.p as int, t, j, tc, jc) ==>
        fbit(filt, hhome(skey(x.bufs@[t]@[j]), x.fb))
}

/// Setting a field to `t` when it holds 0 or `t` leaves `t` there and the other fields unchanged.
proof fn lemma_field2_or(m: u64, t: u64, k: u64, j: u64)
    requires k < 32, j < 32, t <= 3, field2(m, k) == 0 || field2(m, k) == t,
    ensures field2(m | (t << (2 * k)), j) == if j == k { t } else { field2(m, j) },
{
    assert((k < 32 && j < 32 && t <= 3 && ((m >> (2 * k)) & 3u64 == 0u64 || (m >> (2 * k)) & 3u64 == t)) ==>
        ((m | (t << (2 * k))) >> (2 * j)) & 3u64 == if j == k { t } else { (m >> (2 * j)) & 3u64 }) by (bit_vector);
}

/// The flat part's invariant while walking the groups: every field is 0 or its key's tag, and every walked entry's
/// field is its tag.
pub open spec fn flat_walk_ok(words: Seq<u64>, x: PartTask, tc: int, jc: int) -> bool {
    &&& words.len() == x.pt.width / 32
    &&& forall|o: int| 0 <= o < x.pt.width ==>
        #[trigger] field2(words[o / 32], (o % 32) as u64) == 0u64
        || field2(words[o / 32], (o % 32) as u64) as int == (x.g@)((x.pt.kmin + (x.p as int) * x.pt.width + o) as i64)
    &&& forall|t: int, j: int| 0 <= t < x.nt && #[trigger] walked(x.offs@, x.curs@, x.p as int, t, j, tc, jc) ==> {
        let o = skey(x.bufs@[t]@[j]) - x.pt.kmin - (x.p as int) * x.pt.width;
        &&& 0 <= o < x.pt.width
        &&& field2(words[o / 32], (o % 32) as u64) as int == (x.g@)(skey(x.bufs@[t]@[j]))
    }
}

/// The hashed part's invariant while walking the groups: every full slot is sound, and every walked entry's key is
/// in a full slot.
pub open spec fn hash_walk_ok(slots: Seq<u128>, x: PartTask, tc: int, jc: int) -> bool {
    &&& slots.len() == x.slots@.len()
    &&& forall|i: int| 0 <= i < slots.len() && #[trigger] slots[i] != 0 ==> slot_ok(slots, i, x.hb, x.p as int, x.pt.pbits, x.g@)
    &&& forall|t: int, j: int| 0 <= t < x.nt && #[trigger] walked(x.offs@, x.curs@, x.p as int, t, j, tc, jc) ==>
        exists|i: int| 0 <= i < slots.len() && slots[i] != 0 && #[trigger] skey(slots[i]) == skey(x.bufs@[t]@[j])
}

/// A walked entry's offset lies in the part and its field holds its tag.
proof fn lemma_flat_walked(words: Seq<u64>, x: PartTask, tc: int, jc: int, t: int, j: int)
    requires flat_walk_ok(words, x, tc, jc), 0 <= t < x.nt, walked(x.offs@, x.curs@, x.p as int, t, j, tc, jc),
    ensures ({
        let o = skey(x.bufs@[t]@[j]) - x.pt.kmin - x.p * x.pt.width;
        &&& 0 <= o < x.pt.width
        &&& field2(words[o / 32], (o % 32) as u64) as int == (x.g@)(skey(x.bufs@[t]@[j]))
    }),
{
}

/// Write entry `v` (of the part) into the flat part's words.
fn flat_put(words: &mut Vec<u64>, pt: &Parting, pidx: usize, v: u128, Ghost(x): Ghost<PartTask>, Ghost(t): Ghost<int>,
    Ghost(j): Ghost<int>)
    requires
        part_pre(x), !x.hashed, *pt == x.pt, pidx == x.p, 0 <= t < x.nt, x.offs@[t]@[x.p as int] <= j < x.curs@[t]@[x.p as int], v == x.bufs@[t]@[j],
        flat_walk_ok(old(words)@, x, t, j),
    ensures flat_walk_ok(final(words)@, x, t, j + 1),
    no_unwind
{
    let ghost (p, g) = (x.p as int, x.g@);
    assert(entry_ok(v, g, *pt, p));
    let k = ((v / 4) as u64) as i64;
    let tg = (v % 4) as u64;
    assert(k == skey(v) && tg as int == stag(v));
    let ghost oo = k - pt.kmin - p * pt.width;
    proof {
        assert(k >= pt.kmin);
        assert(0 <= oo < pt.width) by (nonlinear_arith)
            requires (k - pt.kmin) / (pt.width as int) == p, k - pt.kmin >= 0, pt.width > 0, oo == k - pt.kmin - p * pt.width;
        assert(pt.width as int <= pt.width as int * pt.np as int) by (nonlinear_arith) requires pt.np >= 1;
        assert(p * pt.width <= 0x1_0000_0000_0000) by (nonlinear_arith)
            requires 0 <= p < pt.np, pt.width as int * pt.np as int <= 0x1_0000_0000_0000, pt.width >= 0;
    }
    let o128: i128 = k as i128 - pt.kmin as i128 - (pidx as i128) * (pt.width as i128);
    assert(o128 as int == oo);
    proof {
        assert(oo / 32 < words@.len()) by (nonlinear_arith)
            requires 0 <= oo < pt.width, pt.width % 32 == 0, words@.len() == pt.width / 32;
        assert((pt.kmin + p * pt.width + oo) as i64 == k);
    }
    let ou = o128 as u64;
    let nwords = words.len();
    assert(ou as int == oo && (ou / 32) < nwords);
    let ow = (ou / 32) as usize;
    let fi = ou % 32;
    let ghost o = oo;
    assert(ow as int == o / 32 && fi as int == o % 32);
    let w0 = words[ow];
    proof {
        lemma_field2_or(w0, tg, fi, 0);
    }
    let ghost words0 = words@;
    words[ow] = w0 | (tg << (2 * fi));
    proof {
        assert forall|o2: int| 0 <= o2 < pt.width implies
            #[trigger] field2(words@[o2 / 32], (o2 % 32) as u64) == 0u64
            || field2(words@[o2 / 32], (o2 % 32) as u64) as int == g((pt.kmin + p * pt.width + o2) as i64) by {
            if o2 / 32 == o / 32 {
                lemma_field2_or(w0, tg, fi, (o2 % 32) as u64);
                if o2 % 32 == o % 32 {
                    assert(o2 == o);
                }
            } else {
                assert(words@[o2 / 32] == words0[o2 / 32]);
            }
        }
        assert forall|t2: int, j2: int| 0 <= t2 < x.nt && #[trigger] walked(x.offs@, x.curs@, p, t2, j2, t, j + 1) implies {
            let o2 = skey(x.bufs@[t2]@[j2]) - pt.kmin - p * pt.width;
            &&& 0 <= o2 < pt.width
            &&& field2(words@[o2 / 32], (o2 % 32) as u64) as int == g(skey(x.bufs@[t2]@[j2]))
        } by {
            let v2 = x.bufs@[t2]@[j2];
            let o2 = skey(v2) - pt.kmin - p * pt.width;
            if t2 == t && j2 == j {
                assert(v2 == v && o2 == o);
                lemma_field2_or(w0, tg, fi, fi);
                assert(words@[o2 / 32] == w0 | (tg << (2 * fi)));
                assert(((o2 % 32) as u64) == fi);
                assert(field2(words@[o2 / 32], (o2 % 32) as u64) == tg);
                assert(g(skey(v2)) == tg as int);
            } else {
                assert(walked(x.offs@, x.curs@, p, t2, j2, t, j));
                lemma_flat_walked(words0, x, t, j, t2, j2);
                assert(0 <= o2 < pt.width);
                assert(field2(words0[o2 / 32], (o2 % 32) as u64) as int == g(skey(v2)));
                if o2 / 32 == o / 32 {
                    assert(words0[o2 / 32] == w0);
                    lemma_field2_or(w0, tg, fi, (o2 % 32) as u64);
                    if o2 % 32 == o % 32 {
                        assert(o2 == o);
                        assert(skey(v2) == k);
                    } else {
                        assert(((o2 % 32) as u64) != fi);
                    }
                    assert(words@[o2 / 32] == w0 | (tg << (2 * fi)));
                } else {
                    assert(words@[o2 / 32] == words0[o2 / 32]);
                }
            }
        }
    }
}

/// Set the filter bit `fi` of walked entry `(t, j)`'s key.
fn filt_put(filt: &mut Vec<u64>, fi: u64, Ghost(x): Ghost<PartTask>, Ghost(t): Ghost<int>, Ghost(j): Ghost<int>)
    requires
        part_pre(x), x.hashed, 0 <= t < x.nt, x.offs@[t]@[x.p as int] <= j < x.curs@[t]@[x.p as int],
        fi == hhome(skey(x.bufs@[t]@[j]), x.fb), fi < (1u64 << x.fb), filt_walk_ok(old(filt)@, x, t, j),
    ensures filt_walk_ok(final(filt)@, x, t, j + 1),
    no_unwind
{
    let ghost p = x.p as int;
    let flen = filt.len();
    assert(fi / 64 < flen);
    let ghost f0 = filt@;
    let w = (fi / 64) as usize;
    assert(w as int == (fi / 64) as int);
    let fw = filt[w];
    filt[w] = fw | (1u64 << (fi % 64));
    proof {
        let f1 = filt@;
        assert forall|t2: int, j2: int| 0 <= t2 < x.nt && #[trigger] walked(x.offs@, x.curs@, p, t2, j2, t, j + 1) implies
            fbit(f1, hhome(skey(x.bufs@[t2]@[j2]), x.fb)) by {
            let i2 = hhome(skey(x.bufs@[t2]@[j2]), x.fb);
            if t2 == t && j2 == j {
                assert(i2 == fi);
                lemma_bit_or(fw, fi % 64, fi % 64);
            } else {
                assert(walked(x.offs@, x.curs@, p, t2, j2, t, j));
                assert(fbit(f0, i2));
                if (i2 / 64) as int == w as int {
                    lemma_bit_or(fw, fi % 64, i2 % 64);
                } else {
                    assert(f1[(i2 / 64) as int] == f0[(i2 / 64) as int]);
                }
            }
        }
    }
}

/// Insert entry `v` (of the part) into the hashed part's table: `false` when the probe reaches the end.
fn hash_put(slots: &mut Vec<u128>, filt: &mut Vec<u64>, hb: u64, fb: u64, v: u128, Ghost(x): Ghost<PartTask>, Ghost(t): Ghost<int>,
    Ghost(j): Ghost<int>) -> (ok: bool)
    requires
        part_pre(x), x.hashed, hb == x.hb, fb == x.fb, 0 <= t < x.nt, x.offs@[t]@[x.p as int] <= j < x.curs@[t]@[x.p as int],
        v == x.bufs@[t]@[j],
        hash_walk_ok(old(slots)@, x, t, j), filt_walk_ok(old(filt)@, x, t, j),
    ensures ok ==> hash_walk_ok(final(slots)@, x, t, j + 1) && filt_walk_ok(final(filt)@, x, t, j + 1),
    no_unwind
{
    let ghost (pt, p, g) = (x.pt, x.p as int, x.g@);
    assert(entry_ok(v, g, pt, p));
    let k = ((v / 4) as u64) as i64;
    assert(k == skey(v));
    let h = (k as u64).wrapping_mul(HMUL);
    proof { lemma_hash_bounds(h, pt.pbits, hb); }
    let n = slots.len();
    let mut i = ((h & LOW58) >> (58 - hb)) as usize;
    let ghost home = i as int;
    assert(home == hhome(k, hb) as int);
    while i < n && slots[i] != 0
        invariant
            part_pre(x), x.hashed, n == slots@.len(), home <= i <= n, home == hhome(k, hb) as int,
            hash_walk_ok(slots@, x, t, j),
            forall|jj: int| home <= jj < i ==> #[trigger] slots@[jj] != 0,
        decreases n - i,
    {
        i = i + 1;
    }
    if i == n {
        return false;
    }
    // the filter bit of the key
    proof { lemma_hash_bounds(h, pt.pbits, fb); }
    let fi = (h & LOW58) >> (58 - fb);
    filt_put(filt, fi, Ghost(x), Ghost(t), Ghost(j));
    let ghost s0 = slots@;
    slots[i] = v;
    proof {
        let s1 = slots@;
        assert(v != 0);
        assert forall|i2: int| 0 <= i2 < s1.len() && #[trigger] s1[i2] != 0 implies slot_ok(s1, i2, hb, p, pt.pbits, g) by {
            if i2 == i {
                assert forall|jj: int| hhome(k, hb) as int <= jj <= i2 implies #[trigger] s1[jj] != 0 by {
                    if jj < i { assert(s1[jj] == s0[jj]); }
                }
            } else {
                assert(s1[i2] == s0[i2]);
                assert(slot_ok(s0, i2, hb, p, pt.pbits, g));
                let k2 = skey(s0[i2]);
                assert forall|jj: int| hhome(k2, hb) as int <= jj <= i2 implies #[trigger] s1[jj] != 0 by {
                    if jj != i { assert(s1[jj] == s0[jj]); }
                }
            }
        }
        assert forall|t2: int, j2: int| 0 <= t2 < x.nt && #[trigger] walked(x.offs@, x.curs@, p, t2, j2, t, j + 1) implies
            exists|i2: int| 0 <= i2 < s1.len() && s1[i2] != 0 && #[trigger] skey(s1[i2]) == skey(x.bufs@[t2]@[j2]) by {
            if t2 == t && j2 == j {
                assert(skey(s1[i as int]) == skey(v));
            } else {
                assert(walked(x.offs@, x.curs@, p, t2, j2, t, j));
                let i2 = choose|i2: int| 0 <= i2 < s0.len() && s0[i2] != 0 && #[trigger] skey(s0[i2]) == skey(x.bufs@[t2]@[j2]);
                assert(i2 != i);
                assert(s1[i2] == s0[i2]);
            }
        }
    }
    true
}

impl WorkerTask for PartTask {
    type Output = (Vec<u64>, Vec<u128>, Vec<u64>, bool);

    open spec fn pre(&self) -> bool {
        part_pre(*self)
    }

    open spec fn post(&self, out: (Vec<u64>, Vec<u128>, Vec<u64>, bool)) -> bool {
        &&& !self.hashed ==> flat_part_ok(out.0@, self.pt, self.p as int, self.g@)
        &&& self.hashed && out.3 ==> table_ok(out.1@, self.hb, self.p as int, self.pt.pbits, self.g@)
            && filter_ok(out.2@, self.fb, self.p as int, self.pt.pbits, self.g@)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.p as u64, self.p as u64)
    }

    fn run(self) -> (out: (Vec<u64>, Vec<u128>, Vec<u64>, bool)) {
        let ghost x = self;
        let PartTask { hashed, p, pt, nt, bufs, offs, curs, words, slots, hb, filt, fb, g: _ } = self;
        let bufs_r: &Vec<Vec<u128>> = &*bufs;
        let offs_r: &Vec<Vec<usize>> = &*offs;
        let curs_r: &Vec<Vec<usize>> = &*curs;
        let ghost g = x.g@;
        let mut words = words;
        let mut slots = slots;
        let mut filt = filt;
        proof {
            if !hashed {
                assert forall|o: int| 0 <= o < pt.width implies
                    #[trigger] field2(words@[o / 32], (o % 32) as u64) == 0u64
                    || field2(words@[o / 32], (o % 32) as u64) as int == g((pt.kmin + p * pt.width + o) as i64) by {
                    assert(o / 32 < pt.width / 32) by (nonlinear_arith) requires 0 <= o < pt.width, pt.width % 32 == 0;
                    assert(words@[o / 32] == 0u64);
                    lemma_field2_zero((o % 32) as u64);
                }
            }
        }
        let mut t: usize = 0;
        while t < nt
            invariant
                part_pre(x), t <= nt, nt == x.nt, hashed == x.hashed, pt == x.pt, hb == x.hb, fb == x.fb, p == x.p, x == self,
                bufs_r@ == x.bufs@, offs_r@ == x.offs@, curs_r@ == x.curs@,
                !hashed ==> flat_walk_ok(words@, x, t as int, 0),
                hashed ==> hash_walk_ok(slots@, x, t as int, 0) && filt_walk_ok(filt@, x, t as int, 0),
            decreases nt - t,
        {
            let ob = &offs_r[t];
            let cb = &curs_r[t];
            let bb = &bufs_r[t];
            let lo = ob[p];
            let hi = cb[p];
            let mut j = lo;
            proof {
                assert forall|t2: int, j2: int| 0 <= t2 < x.nt && #[trigger] walked(x.offs@, x.curs@, p as int, t2, j2, t as int, lo as int)
                    implies walked(x.offs@, x.curs@, p as int, t2, j2, t as int, 0) by {}
            }
            while j < hi
                invariant
                    part_pre(x), t < nt, nt == x.nt, hashed == x.hashed, pt == x.pt, hb == x.hb, fb == x.fb, p == x.p, x == self,
                    bufs_r@ == x.bufs@, offs_r@ == x.offs@, curs_r@ == x.curs@,
                    ob@ == x.offs@[t as int]@, cb@ == x.curs@[t as int]@, bb@ == x.bufs@[t as int]@,
                    lo == ob@[p as int], hi == cb@[p as int], lo <= j <= hi, hi <= bb@.len(),
                    !hashed ==> flat_walk_ok(words@, x, t as int, j as int),
                    hashed ==> hash_walk_ok(slots@, x, t as int, j as int) && filt_walk_ok(filt@, x, t as int, j as int),
                decreases hi - j,
            {
                let v = bb[j];
                if !hashed {
                    flat_put(&mut words, &pt, p, v, Ghost(x), Ghost(t as int), Ghost(j as int));
                } else {
                    if !hash_put(&mut slots, &mut filt, hb, fb, v, Ghost(x), Ghost(t as int), Ghost(j as int)) {
                        return (words, slots, filt, false);
                    }
                }
                j = j + 1;
            }
            proof {
                assert forall|t2: int, j2: int| 0 <= t2 < x.nt && #[trigger] walked(x.offs@, x.curs@, p as int, t2, j2, t + 1, 0)
                    implies walked(x.offs@, x.curs@, p as int, t2, j2, t as int, hi as int) by {}
            }
            t = t + 1;
        }
        proof {
            if !hashed {
                assert forall|o: int| 0 <= o < pt.width && p * pt.width + o <= pt.kmax - pt.kmin implies
                    #[trigger] field2(words@[o / 32], (o % 32) as u64) as int == g((pt.kmin + p * pt.width + o) as i64) by {
                    let k = (pt.kmin + p * pt.width + o) as i64;
                    assert(k as int == pt.kmin + p * pt.width + o);
                    if g(k) != 0 {
                        assert(kpart(pt, k) == p) by {
                            assert((p * pt.width + o) / (pt.width as int) == p) by (nonlinear_arith)
                                requires 0 <= o < pt.width, 0 <= p;
                        }
                        let (t2, j2) = choose|t2: int, j2: int| 0 <= t2 < x.nt && x.offs@[t2]@[p as int] <= j2 < x.curs@[t2]@[p as int]
                            && #[trigger] skey(x.bufs@[t2]@[j2]) == k;
                        assert(walked(x.offs@, x.curs@, p as int, t2, j2, x.nt as int, 0));
                    }
                }
            } else {
                assert forall|k: i64| #[trigger] g(k) != 0 && hpart(k, pt.pbits) as int == p implies
                    exists|i: int| 0 <= i < slots@.len() && slots@[i] != 0 && #[trigger] skey(slots@[i]) == k by {
                    let (t2, j2) = choose|t2: int, j2: int| 0 <= t2 < x.nt && x.offs@[t2]@[p as int] <= j2 < x.curs@[t2]@[p as int]
                        && #[trigger] skey(x.bufs@[t2]@[j2]) == k;
                    assert(walked(x.offs@, x.curs@, p as int, t2, j2, x.nt as int, 0));
                }
                assert forall|k: i64| #[trigger] g(k) != 0 && hpart(k, pt.pbits) as int == p implies fbit(filt@, hhome(k, fb)) by {
                    let (t2, j2) = choose|t2: int, j2: int| 0 <= t2 < x.nt && x.offs@[t2]@[p as int] <= j2 < x.curs@[t2]@[p as int]
                        && #[trigger] skey(x.bufs@[t2]@[j2]) == k;
                    assert(walked(x.offs@, x.curs@, p as int, t2, j2, x.nt as int, 0));
                }
            }
        }
        (words, slots, filt, true)
    }
}

// ------------------------------------------------------------------------------------------------ the build

/// The word range, among `w` equal ranges of `n` words, that holds word `x`.
pub proof fn lemma_cover(n: int, w: int, x: int, t0: int) -> (t: int)
    requires 0 <= x < n, 1 <= w, 0 <= t0 < w, split_at(n, w, t0) <= x,
    ensures 0 <= t < w, split_at(n, w, t) <= x < split_at(n, w, t + 1),
    decreases w - t0,
{
    lemma_split(n, w, t0);
    if x < split_at(n, w, t0 + 1) {
        t0
    } else {
        lemma_cover(n, w, x, t0 + 1)
    }
}

/// Every tag of a key column with 2-bit row tags is a 2-bit value.
pub proof fn lemma_ktag_bounded(keys: Seq<i64>, rt: Seq<u64>, g: spec_fn(i64) -> int)
    requires forall|k: i64| #[trigger] g(k) == ktag(keys, rt, k),
    ensures tags_bounded(g),
{
    assert forall|k: i64| 0 <= #[trigger] g(k) <= 3 by {
        if has_key(keys, k) {
            let r = key_row(keys, k);
            lemma_field2_max(rt[r / 32], (r % 32) as u64);
        }
    }
}

fn zero_u64s(n: usize) -> (v: Vec<u64>)
    ensures v@ == Seq::new(n as nat, |_i: int| 0u64),
{
    let v = vec![0u64; n];
    proof { assert(v@ =~= Seq::new(n as nat, |_i: int| 0u64)); }
    v
}

fn zero_u128s(n: usize) -> (v: Vec<u128>)
    ensures v@.len() == n, forall|i: int| 0 <= i < n ==> #[trigger] v@[i] == 0,
{
    vec![0u128; n]
}

fn zero_usizes(n: usize) -> (v: Vec<usize>)
    ensures v@.len() == n,
{
    vec![0usize; n]
}

/// Group starts from per-part counts (`None` when the total exceeds `usize::MAX / 4`).
fn group_offsets(counts: &Vec<usize>, np: usize) -> (r: Option<Vec<usize>>)
    requires counts@.len() == np,
    ensures r matches Some(o) ==> o@.len() == np + 1 && o@[np as int] <= usize::MAX / 4
        && forall|a: int, b: int| 0 <= a <= b <= np ==> #[trigger] o@[a] <= #[trigger] o@[b],
{
    let mut o: Vec<usize> = Vec::new();
    o.push(0);
    let mut s: usize = 0;
    let mut p: usize = 0;
    while p < np
        invariant
            counts@.len() == np, p <= np, o@.len() == p + 1, o@[p as int] == s, s <= usize::MAX / 4,
            forall|a: int, b: int| 0 <= a <= b <= p ==> #[trigger] o@[a] <= #[trigger] o@[b],
        decreases np - p,
    {
        let c = counts[p];
        if c > usize::MAX / 4 - s {
            return None;
        }
        let ghost o0 = o@;
        s = s + c;
        o.push(s);
        p = p + 1;
        proof {
            assert forall|a: int, b: int| 0 <= a <= b <= p implies #[trigger] o@[a] <= #[trigger] o@[b] by {
                if b < p {
                    assert(o@[a] == o0[a] && o@[b] == o0[b]);
                } else if a < p {
                    assert(o@[a] == o0[a] && o0[a] <= o0[p - 1]);
                }
            }
        }
    }
    Some(o)
}

/// The first `np` group starts (the initial write positions of a scatter).
fn take_prefix(o: &Vec<usize>, np: usize) -> (c: Vec<usize>)
    requires o@.len() == np + 1,
    ensures c@.len() == np, forall|p: int| 0 <= p < np ==> #[trigger] c@[p] == o@[p],
{
    let mut c: Vec<usize> = Vec::new();
    let mut p: usize = 0;
    while p < np
        invariant o@.len() == np + 1, p <= np, c@.len() == p, forall|q: int| 0 <= q < p ==> #[trigger] c@[q] == o@[q],
        decreases np - p,
    {
        c.push(o[p]);
        p = p + 1;
    }
    c
}

/// The scatters' groups of every part satisfy `groups_ok`: each tagged row's key is in the group of its part in the
/// scatter of its word range.
proof fn lemma_groups(bufs: Seq<Vec<u128>>, offs: Seq<Vec<usize>>, curs: Seq<Vec<usize>>, keys: Seq<i64>, rt: Seq<u64>,
    g: spec_fn(i64) -> int, pt: Parting, n: int, nt: int, p: int)
    requires
        rows_ok(keys, rt, n, pt), forall|k: i64| #[trigger] g(k) == ktag(keys, rt, k),
        1 <= nt, bufs.len() == nt && offs.len() == nt && curs.len() == nt, 0 <= p < pt.np,
        forall|t: int| 0 <= t < nt ==> scatter_ok(#[trigger] bufs[t]@, offs[t]@, curs[t]@, keys, rt, g, pt, n,
            split_at(n / 32 + 1, nt, t), split_at(n / 32 + 1, nt, t + 1)),
    ensures groups_ok(bufs, offs, curs, nt, g, pt, p),
{
    let nw = n / 32 + 1;
    assert forall|t: int| 0 <= t < nt implies {
        &&& (#[trigger] offs[t])@.len() == pt.np + 1 && curs[t]@.len() == pt.np
        &&& offs[t]@[p] <= curs[t]@[p] <= bufs[t]@.len()
    } by {
        assert(scatter_ok(bufs[t]@, offs[t]@, curs[t]@, keys, rt, g, pt, n, split_at(nw, nt, t), split_at(nw, nt, t + 1)));
        assert(offs[t]@[p + 1] <= offs[t]@[pt.np as int]);
    }
    assert forall|t: int, j: int| 0 <= t < nt && offs[t]@[p] <= j < curs[t]@[p] implies entry_ok(#[trigger] bufs[t]@[j], g, pt, p) by {
        assert(scatter_ok(bufs[t]@, offs[t]@, curs[t]@, keys, rt, g, pt, n, split_at(nw, nt, t), split_at(nw, nt, t + 1)));
    }
    assert forall|k: i64| #[trigger] g(k) != 0 && kpart(pt, k) == p implies
        exists|t: int, j: int| 0 <= t < nt && offs[t]@[p] <= j < curs[t]@[p] && #[trigger] skey(bufs[t]@[j]) == k by {
        lemma_key_row(keys, k);
        let r = key_row(keys, k);
        assert(rtag(rt, r) != 0);
        let t = lemma_cover(nw, nt, r / 32, 0);
        assert(32 * split_at(nw, nt, t) <= r < 32 * split_at(nw, nt, t + 1));
        assert(scatter_ok(bufs[t]@, offs[t]@, curs[t]@, keys, rt, g, pt, n, split_at(nw, nt, t), split_at(nw, nt, t + 1)));
        let j = choose|j: int| offs[t]@[kpart(pt, keys[r])] <= j < curs[t]@[kpart(pt, keys[r])] && #[trigger] skey(bufs[t]@[j]) == keys[r];
        assert(skey(bufs[t]@[j]) == k);
    }
}

/// Word `o / 32` of the concatenated parts is word `(o - p * width) / 32` of part `p`, at the same field.
proof fn lemma_concat_index(o: int, p: int, wpp: int)
    requires 0 <= p, 1 <= wpp, p * (32 * wpp) <= o,
    ensures
        o / 32 - p * wpp == (o - p * (32 * wpp)) / 32,
        o % 32 == (o - p * (32 * wpp)) % 32,
        p * wpp <= o / 32,
{
    let c = p * wpp;
    assert(p * (32 * wpp) == 32 * c) by (nonlinear_arith) requires c == p * wpp;
    let q = o - 32 * c;
    assert(q >= 0);
    assert((q + 32 * c) / 32 == q / 32 + c);
    assert((q + 32 * c) % 32 == q % 32);
}

/// The map of a key column whose keys lie in `kmin ..= kmax`, with row tags `rt` (`None` when a part's count or a
/// table falls short, which the passes do not prove impossible).
pub fn tm_build(keys: &'static [i64], rt: Arc<Vec<u64>>, n: usize, kmin: i64, kmax: i64, workers: usize,
    dispatch: &mut Dispatch, Ghost(g): Ghost<spec_fn(i64) -> int>) -> (r: Result<Option<TagMap>, WorkerFailure>)
    requires
        keys@.len() == n, rt@.len() == n / 32 + 1, 1 <= n < usize::MAX / 2, keys_unique(keys@), keys_within(keys@, kmin, kmax),
        forall|k: i64| #[trigger] g(k) == ktag(keys@, rt@, k),
        1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(Some(m)) ==> tm_ok(m, g),
{
    proof { lemma_ktag_bounded(keys@, rt@, g); }
    let nw = n / 32 + 1;
    let cap: usize = if workers > 32 { 32 } else { workers };
    let nt: usize = if nw / 1024 + 1 < cap { nw / 1024 + 1 } else { cap };
    assert(keys@.len() > 0);
    assert(kmin <= keys@[0] <= kmax);
    let range: i128 = kmax as i128 - kmin as i128 + 1;
    let (pt, wpp, flen): (Parting, usize, usize) = if range <= 0x100_0000_0000i128 && range <= (usize::MAX / 8) as i128
        && ((range + 7) / 8 <= n as i128 || range <= 0x40_0000i128) {
        let r = range as u64;
        let width: u64 = (r / (nt as u64) / 32 + 1) * 32;
        proof {
            let q = r as int / nt as int;
            assert((r as int) < (q + 1) * (nt as int)) by (nonlinear_arith) requires q == r as int / nt as int, nt >= 1;
            assert(width as int >= q + 1);
            assert(width as int * nt as int >= (q + 1) * nt as int) by (nonlinear_arith) requires width as int >= q + 1, nt >= 1;
            assert(width as int <= q + 32);
            assert(q * nt as int <= r as int) by (nonlinear_arith) requires q == r as int / nt as int, nt >= 1;
            assert(width as int * nt as int <= (q + 32) * nt as int) by (nonlinear_arith) requires width as int <= q + 32, nt >= 1;
            assert((q + 32) * nt as int == q * nt as int + 32 * nt as int) by (nonlinear_arith);
            assert(width % 32 == 0);
            assert(q <= r) by (nonlinear_arith) requires q == r as int / nt as int, nt >= 1, r >= 0;
        }
        let ptd = Parting { hashed: false, kmin, kmax, width, pbits: 0, np: nt };
        assert(parting_ok(ptd));
        (ptd, (width / 32) as usize, r as usize)
    } else {
        let (pb, np): (u64, usize) = if nt >= 32 { (5, 32) } else if nt >= 16 { (4, 16) } else if nt >= 8 { (3, 8) }
            else if nt >= 4 { (2, 4) } else if nt >= 2 { (1, 2) } else { (0, 1) };
        proof {
            assert((1u64 << 0u64) == 1u64 && (1u64 << 1u64) == 2u64 && (1u64 << 2u64) == 4u64 && (1u64 << 3u64) == 8u64
                && (1u64 << 4u64) == 16u64 && (1u64 << 5u64) == 32u64) by (bit_vector);
        }
        let pth = Parting { hashed: true, kmin, kmax, width: 32, pbits: pb, np };
        assert(parting_ok(pth));
        (pth, 0, 0)
    };
    assert(!pt.hashed ==> wpp as int == pt.width / 32 && flen as int == range);
    assert(rows_ok(keys@, rt@, n as int, pt));
    // pass 1: counts per word range and part
    let mut ctasks: Vec<CountTask> = Vec::new();
    let mut k: usize = 0;
    while k < nt
        invariant
            rows_ok(keys@, rt@, n as int, pt), nw == n / 32 + 1, 1 <= nt <= MAX_WORKERS, k <= nt, ctasks@.len() == k,
            forall|t: int| 0 <= t < k ==> (#[trigger] ctasks@[t]).pre() && ctasks@[t].pt == pt,
        decreases nt - k,
    {
        proof { lemma_split(nw as int, nt as int, k as int); }
        let wl = k * (nw / nt) + if k < nw % nt { k } else { nw % nt };
        let wh = wl + nw / nt + if k < nw % nt { 1usize } else { 0usize };
        ctasks.push(CountTask { keys, rt: rt.clone(), n, pt, wl, wh, counts: zero_usizes(pt.np) });
        k = k + 1;
    }
    let ghost ct0 = ctasks@;
    let couts = match fork_join(dispatch, ctasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    proof {
        assert forall|t: int| 0 <= t < nt implies (#[trigger] couts@[t])@.len() == pt.np by {
            assert(ct0[t].post(couts@[t]));
        }
    }
    // pass 2: scatter into groups sized by the counts
    let mut stasks: Vec<ScatterTask> = Vec::new();
    let mut k: usize = 0;
    while k < nt
        invariant
            rows_ok(keys@, rt@, n as int, pt), forall|kk: i64| #[trigger] g(kk) == ktag(keys@, rt@, kk),
            nw == n / 32 + 1, 1 <= nt <= MAX_WORKERS, k <= nt, stasks@.len() == k, couts@.len() == nt,
            forall|t: int| 0 <= t < nt ==> (#[trigger] couts@[t])@.len() == pt.np,
            forall|t: int| 0 <= t < k ==> (#[trigger] stasks@[t]).pre() && stasks@[t].keys@ == keys@ && stasks@[t].rt@ == rt@
                && stasks@[t].pt == pt && stasks@[t].n == n && stasks@[t].g@ == g
                && stasks@[t].wl == split_at(nw as int, nt as int, t) && stasks@[t].wh == split_at(nw as int, nt as int, t + 1),
        decreases nt - k,
    {
        proof { lemma_split(nw as int, nt as int, k as int); }
        let wl = k * (nw / nt) + if k < nw % nt { k } else { nw % nt };
        let wh = wl + nw / nt + if k < nw % nt { 1usize } else { 0usize };
        let offs = match group_offsets(&couts[k], pt.np) {
            Some(o) => o,
            None => { return Ok(None); },
        };
        let cur = take_prefix(&offs, pt.np);
        let buf = zero_u128s(offs[pt.np]);
        stasks.push(ScatterTask { keys, rt: rt.clone(), n, pt, wl, wh, offs, cur, buf, g: Ghost(g) });
        k = k + 1;
    }
    let ghost st0 = stasks@;
    let souts = match fork_join(dispatch, stasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    let ghost so0 = souts@;
    let mut souts = souts;
    let mut bufs: Vec<Vec<u128>> = Vec::new();
    let mut offsv: Vec<Vec<usize>> = Vec::new();
    let mut cursv: Vec<Vec<usize>> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            t <= nt, so0.len() == nt, st0.len() == nt, souts@ == so0.subrange(t as int, nt as int),
            forall|u: int| 0 <= u < nt ==> st0[u].post(#[trigger] so0[u]) && st0[u].keys@ == keys@ && st0[u].rt@ == rt@
                && st0[u].pt == pt && st0[u].n == n && st0[u].g@ == g
                && st0[u].wl == split_at(nw as int, nt as int, u) && st0[u].wh == split_at(nw as int, nt as int, u + 1),
            bufs@.len() == t && offsv@.len() == t && cursv@.len() == t,
            forall|u: int| 0 <= u < t ==> scatter_ok(#[trigger] bufs@[u]@, offsv@[u]@, cursv@[u]@, keys@, rt@, g, pt, n as int,
                split_at(nw as int, nt as int, u), split_at(nw as int, nt as int, u + 1)),
        decreases nt - t,
    {
        let (b, o, c, ok) = souts.remove(0);
        assert((b, o, c, ok) == so0[t as int]);
        if !ok {
            return Ok(None);
        }
        bufs.push(b);
        offsv.push(o);
        cursv.push(c);
        t = t + 1;
        proof { assert(souts@ =~= so0.subrange(t as int, nt as int)); }
    }
    // pass 3: one task per part
    let ghost (bufs0, offs0, curs0) = (bufs@, offsv@, cursv@);
    proof {
        assert forall|p: int| 0 <= p < pt.np implies groups_ok(bufs0, offs0, curs0, nt as int, g, pt, p) by {
            lemma_groups(bufs0, offs0, curs0, keys@, rt@, g, pt, n as int, nt as int, p);
        }
    }
    let bufs_a = Arc::new(bufs);
    let offs_a = Arc::new(offsv);
    let curs_a = Arc::new(cursv);
    let np = pt.np;
    let mut ptasks: Vec<PartTask> = Vec::new();
    let mut hbits: Vec<u64> = Vec::new();
    let mut fbitsv: Vec<u64> = Vec::new();
    let mut p: usize = 0;
    while p < np
        invariant
            parting_ok(pt), np == pt.np, nt <= MAX_WORKERS, tags_bounded(g), p <= np, ptasks@.len() == p, hbits@.len() == p,
            fbitsv@.len() == p,
            !pt.hashed ==> wpp as int == pt.width / 32,
            bufs_a@ == bufs0, offs_a@ == offs0, curs_a@ == curs0,
            forall|q: int| 0 <= q < pt.np ==> groups_ok(bufs0, offs0, curs0, nt as int, g, pt, q),
            forall|q: int| 0 <= q < p ==> (#[trigger] ptasks@[q]).pre() && ptasks@[q].p == q && ptasks@[q].pt == pt
                && ptasks@[q].hashed == pt.hashed && ptasks@[q].g@ == g && ptasks@[q].hb == hbits@[q] && ptasks@[q].fb == fbitsv@[q],
        decreases np - p,
    {
        let ghost gq = groups_ok(bufs0, offs0, curs0, nt as int, g, pt, p as int);
        assert(gq);
        let mut words: Vec<u64> = Vec::new();
        let mut slots: Vec<u128> = Vec::new();
        let mut hb: u64 = 0;
        let mut filt: Vec<u64> = Vec::new();
        let mut fb: u64 = 6;
        if !pt.hashed {
            words = zero_u64s(wpp);
        } else {
            // the part's entries, from every range
            let ob: &Vec<Vec<usize>> = &*offs_a;
            let cb: &Vec<Vec<usize>> = &*curs_a;
            let mut total: usize = 0;
            let mut u: usize = 0;
            while u < nt
                invariant
                    groups_ok(bufs0, offs0, curs0, nt as int, g, pt, p as int), ob@ == offs0, cb@ == curs0,
                    u <= nt, total <= 0x3FFF_FFFFusize,
                decreases nt - u,
            {
                let lo = ob[u][p];
                let hi = cb[u][p];
                if hi - lo > 0x3FFF_FFFFusize - total {
                    return Ok(None);
                }
                total = total + (hi - lo);
                u = u + 1;
            }
            while hb < 31 && ((1u64 << hb) as usize) < total + total / 2
                invariant hb <= 31, total <= 0x3FFF_FFFFusize,
                decreases 31 - hb,
            {
                hb = hb + 1;
            }
            proof { assert(hb <= 31 ==> (1u64 << hb) <= 0x8000_0000u64) by (bit_vector); }
            slots = zero_u128s((1u64 << hb) as usize + total + 1);
            // about 8 filter bits per key, at least one word
            while fb < 26 && (1u64 << fb) < 8 * (total as u64)
                invariant 6 <= fb <= 26, total <= 0x3FFF_FFFFusize,
                decreases 26 - fb,
            {
                fb = fb + 1;
            }
            proof {
                assert(6 <= fb <= 26 ==> (1u64 << fb) % 64 == 0 && (1u64 << fb) <= 0x400_0000u64) by (bit_vector);
            }
            filt = zero_u64s(((1u64 << fb) / 64) as usize);
        }
        ptasks.push(PartTask { hashed: pt.hashed, p, pt, nt, bufs: bufs_a.clone(), offs: offs_a.clone(), curs: curs_a.clone(),
            words, slots, hb, filt, fb, g: Ghost(g) });
        hbits.push(hb);
        fbitsv.push(fb);
        p = p + 1;
    }
    let ghost pt0 = ptasks@;
    let pouts = match fork_join(dispatch, ptasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    let ghost po0 = pouts@;
    let mut pouts = pouts;
    if !pt.hashed {
        let cap_hint: usize = if wpp <= usize::MAX / 64 { 64 * wpp } else { 0 };
        let mut words: Vec<u64> = Vec::with_capacity(cap_hint);
        let mut q: usize = 0;
        while q < np
            invariant
                parting_ok(pt), !pt.hashed, np == pt.np, wpp as int == pt.width / 32, q <= np, flen as int == range,
                range == kmax - kmin + 1, pt.kmin == kmin, pt.kmax == kmax,
                po0.len() == np, pt0.len() == np, pouts@ == po0.subrange(q as int, np as int),
                forall|u: int| 0 <= u < np ==> pt0[u].post(#[trigger] po0[u]) && pt0[u].p == u && pt0[u].pt == pt
                    && pt0[u].hashed == pt.hashed && pt0[u].g@ == g,
                words@.len() == q * wpp,
                forall|o: int| 0 <= o < q * pt.width && o <= pt.kmax - pt.kmin ==>
                    #[trigger] field2(words@[o / 32], (o % 32) as u64) as int == g((pt.kmin + o) as i64),
            decreases np - q,
        {
            let (mut w, _, _, _) = pouts.remove(0);
            assert(flat_part_ok(w@, pt, q as int, g)) by { assert(pt0[q as int].post(po0[q as int])); }
            let ghost (w0, words0) = (w@, words@);
            words.append(&mut w);
            proof {
                assert(pt.width as int == 32 * wpp) by { assert(pt.width % 32 == 0); }
                assert forall|o: int| 0 <= o < (q + 1) * pt.width && o <= pt.kmax - pt.kmin implies
                    #[trigger] field2(words@[o / 32], (o % 32) as u64) as int == g((pt.kmin + o) as i64) by {
                    if o < q * pt.width {
                        assert(o / 32 < q * wpp) by (nonlinear_arith) requires o < q * pt.width, pt.width == 32 * wpp, 0 <= o;
                        assert(words@[o / 32] == words0[o / 32]);
                    } else {
                        lemma_concat_index(o, q as int, wpp as int);
                        let o2 = o - q * pt.width;
                        assert(q * (32 * wpp) == q * pt.width);
                        assert(0 <= o2 < pt.width) by (nonlinear_arith) requires o2 == o - q * pt.width, o < (q + 1) * pt.width, o >= q * pt.width;
                        assert(words@[o / 32] == w0[o2 / 32]);
                        assert(field2(w0[o2 / 32], (o2 % 32) as u64) as int == g((pt.kmin + q * pt.width + o2) as i64));
                    }
                }
                assert(words@.len() == (q + 1) * wpp) by (nonlinear_arith) requires words@.len() == q * wpp + wpp;
            }
            q = q + 1;
            proof { assert(pouts@ =~= po0.subrange(q as int, np as int)); }
        }
        let len = flen;
        let m = TagMap { hashed: false, kmin, len, words, pbits: 0, slots: Vec::new(), hbits: Vec::new(), filters: Vec::new(), fbits: Vec::new() };
        proof {
            assert(np * pt.width == 32 * (np * wpp)) by (nonlinear_arith) requires pt.width == 32 * wpp;
            assert(len as int <= pt.width as int * pt.np as int);
            assert(pt.width as int * pt.np as int == np * pt.width) by (nonlinear_arith) requires np == pt.np;
            assert forall|k: i64| #[trigger] g(k) != 0 implies m.kmin <= k < m.kmin + m.len by {
                lemma_key_row(keys@, k);
                let r = key_row(keys@, k);
                assert(kmin <= keys@[r] <= kmax);
            }
            assert forall|o: int| 0 <= o < m.len implies #[trigger] field2(m.words@[o / 32], (o % 32) as u64) as int == g((m.kmin + o) as i64) by {
                assert(o < np * pt.width);
            }
        }
        Ok(Some(m))
    } else {
        let mut slots: Vec<Vec<u128>> = Vec::new();
        let mut filters: Vec<Vec<u64>> = Vec::new();
        let mut q: usize = 0;
        while q < np
            invariant
                parting_ok(pt), pt.hashed, np == pt.np, q <= np, hbits@.len() == np, fbitsv@.len() == np,
                po0.len() == np, pt0.len() == np, pouts@ == po0.subrange(q as int, np as int),
                forall|u: int| 0 <= u < np ==> pt0[u].post(#[trigger] po0[u]) && pt0[u].p == u && pt0[u].pt == pt
                    && pt0[u].hashed == pt.hashed && pt0[u].g@ == g && pt0[u].hb == hbits@[u] && pt0[u].fb == fbitsv@[u],
                slots@.len() == q, filters@.len() == q,
                forall|u: int| 0 <= u < q ==> table_ok(#[trigger] slots@[u]@, hbits@[u], u, pt.pbits, g),
                forall|u: int| 0 <= u < q ==> filter_ok(#[trigger] filters@[u]@, fbitsv@[u], u, pt.pbits, g),
            decreases np - q,
        {
            let (_, s, f, ok) = pouts.remove(0);
            assert((s, f, ok) == (po0[q as int].1, po0[q as int].2, po0[q as int].3));
            if !ok {
                return Ok(None);
            }
            assert(pt0[q as int].post(po0[q as int]));
            slots.push(s);
            filters.push(f);
            q = q + 1;
            proof { assert(pouts@ =~= po0.subrange(q as int, np as int)); }
        }
        let m = TagMap { hashed: true, kmin, len: 0, words: Vec::new(), pbits: pt.pbits, slots, hbits, filters, fbits: fbitsv };
        Ok(Some(m))
    }
}

} // verus!
