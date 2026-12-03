//! A hash index from a pair of `i64` keys to an id, built in parallel and probed without assumptions on the keys.
//!
//! The key source (`KeySrc`) is either two key columns (ids are rows `0..n`) or chunks of 4-`i64` records
//! `[k1, k2, p1, p2]` (id `c * 2^32 + i` is record `i` of chunk `c`). Every id's entry
//! `(id + 1) * 2^24 + f` (`f`: 24 bits of the key pair's hash) lives in the table of its segment (the hash's top
//! bits); a segment table has `cap` home slots and `cnt` spill slots and uses linear probing without wrap-around
//! (`seg_ok`: an entry's slots from its home slot to its own slot are all occupied), so a probe that meets an
//! empty slot or the table end proves that no id has the key pair (`find`).
//! Build (`build`): 1. per part (a row range or a chunk) the entries per segment are counted (`CountTask`);
//! 2. they are placed into one buffer per part, grouped by segment (`PlaceTask`, a counting sort); 3. one task per
//! segment inserts the segment's entries of every part (`InsertTask`). Phases 1 and 2 run as one task per part
//! (`ScatterTask`); each task allocates its counts, region starts, buffer or table itself.
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::{Dispatch, fork_join, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::gendb_entry::work::put;
use crate::agent::common::split::*;
use crate::agent::common::zeroed::*;

verus! {

/// `2^24`: the fingerprint range of an entry.
pub const FB: u64 = 0x100_0000;
/// `2^32`.
pub const HI: u64 = 0x1_0000_0000;
/// Ids are below `2^40` (an entry fits a `u64`).
pub const ID_LIMIT: u64 = 0xFF_FFFF_FFFF;

// ------------------------------------------------------------------------------------------------ hashing

/// The 64-bit hash of a key pair: the sum of the first key's and the half-rotated second key's odd multiples, then a
/// multiply-xorshift round. A one-column source hashes `(x, x)`: the rotation keeps `x` from cancelling against
/// itself, and keys whose low bits are all zero still spread over the high half.
pub open spec fn khash(x: i64, y: i64) -> u64 {
    let a1 = ((x as u64) as u128 * 0x9E37_79B9_7F4A_7C15u128) as u64;
    let yr = ((y as u64) << 32u64) | ((y as u64) >> 32u64);
    let a2 = (yr as u128 * 0x94D0_49BB_1331_11EBu128) as u64;
    let a = (a1 as u128 + a2 as u128) as u64;
    let c = ((a ^ (a >> 32u64)) as u128 * 0xBF58_476D_1CE4_E5B9u128) as u64;
    c ^ (c >> 29u64)
}

pub fn khash_exec(x: i64, y: i64) -> (h: u64)
    ensures h == khash(x, y),
    no_unwind
{
    let a1 = ((x as u64) as u128 * 0x9E37_79B9_7F4A_7C15u128) as u64;
    let yr = ((y as u64) << 32u64) | ((y as u64) >> 32u64);
    let a2 = (yr as u128 * 0x94D0_49BB_1331_11EBu128) as u64;
    let a = (a1 as u128 + a2 as u128) as u64;
    let c = ((a ^ (a >> 32u64)) as u128 * 0xBF58_476D_1CE4_E5B9u128) as u64;
    c ^ (c >> 29u64)
}

/// The segment of hash `h` among `ns` segments: the top bits of its high half.
pub open spec fn hseg(h: u64, ns: u64) -> int { ((h / HI) as int * ns as int) / (HI as int) }

/// The fingerprint of hash `h`: 24 bits of its high half.
pub open spec fn hfp(h: u64) -> int { (h / HI) as int % (FB as int) }

/// The home slot of fingerprint `f` in a table of `cap` home slots.
pub open spec fn home(f: int, cap: int) -> int { f * cap / (FB as int) }

/// The entry of `id` with fingerprint `f`.
pub open spec fn ent(id: int, f: int) -> int { (id + 1) * (FB as int) + f }

/// The id of entry `v`.
pub open spec fn eid(v: u64) -> int { v as int / (FB as int) - 1 }

/// The fingerprint of entry `v`.
pub open spec fn efp(v: u64) -> int { v as int % (FB as int) }

pub proof fn lemma_seg_bound(h: u64, ns: u64)
    requires ns >= 1,
    ensures 0 <= hseg(h, ns) < ns,
{
    let a = (h / HI) as int;
    let n = ns as int;
    let hi = HI as int;
    assert(0 <= a < hi);
    assert(0 <= a * n) by (nonlinear_arith) requires 0 <= a, n >= 1;
    assert(a * n < hi * n) by (nonlinear_arith) requires 0 <= a < hi, n >= 1;
    assert((a * n) / hi < n) by (nonlinear_arith) requires 0 <= a * n, a * n < hi * n, hi > 0;
}

pub proof fn lemma_home_bound(f: int, cap: int)
    requires 0 <= f < FB as int, cap >= 1,
    ensures 0 <= home(f, cap) < cap,
{
    assert(0 <= f * cap) by (nonlinear_arith) requires 0 <= f, cap >= 1;
    assert(f * cap < (FB as int) * cap) by (nonlinear_arith) requires 0 <= f < FB as int, cap >= 1;
    assert(f * cap / (FB as int) < cap) by (nonlinear_arith) requires 0 <= f * cap, f * cap < (FB as int) * cap;
}

pub proof fn lemma_ent(id: int, f: int)
    requires 0 <= id < ID_LIMIT as int, 0 <= f < FB as int,
    ensures
        0 < ent(id, f) <= u64::MAX,
        ent(id, f) / (FB as int) - 1 == id, ent(id, f) % (FB as int) == f,
{
    assert(((id + 1) * (FB as int) + f) / (FB as int) == id + 1) by (nonlinear_arith) requires 0 <= f < FB as int, id >= 0;
    assert(((id + 1) * (FB as int) + f) % (FB as int) == f) by (nonlinear_arith) requires 0 <= f < FB as int, id >= 0;
    assert((id + 1) * (FB as int) + f <= u64::MAX) by (nonlinear_arith) requires 0 <= id < ID_LIMIT as int, 0 <= f < FB as int;
    assert((id + 1) * (FB as int) + f > 0) by (nonlinear_arith) requires 0 <= id, 0 <= f;
}

// ------------------------------------------------------------------------------------------------ key sources

/// Where the keys of the ids are.
pub enum KeySrc {
    /// Two key columns of `n` rows; the ids are the rows.
    Cols { k1: &'static [i64], k2: &'static [i64], n: usize },
    /// Chunks of 4-`i64` records `[k1, k2, p1, p2]`; id `c * 2^32 + i` is record `i` of chunk `c`.
    Chunks { ch: Arc<Vec<Vec<i64>>>, nch: usize },
    /// One key column of `n` rows (both keys are the column); the ids are the rows whose key passes the bit
    /// filter `fb` (`fpass`; an empty filter passes every key).
    FCols { k: &'static [i64], n: usize, fb: Arc<Vec<u64>> },
}

/// The filter position of key `k` in a filter of `nw` words.
pub open spec fn fslot(k: i64, nw: int) -> int {
    (((k as u64) as u128 * 0x9E37_79B9_7F4A_7C15u128) as u64) as int * (64 * nw) / 0x1_0000_0000_0000_0000
}

/// Key `k` passes the bit filter `fb` (every key passes an empty filter).
pub open spec fn fpass(fb: Seq<u64>, k: i64) -> bool {
    fb.len() == 0 || (fb[fslot(k, fb.len() as int) / 64] >> ((fslot(k, fb.len() as int) % 64) as u64)) & 1u64 == 1u64
}

pub proof fn lemma_fslot_bound(k: i64, nw: int)
    requires nw >= 1,
    ensures 0 <= fslot(k, nw) < 64 * nw, 0 <= fslot(k, nw) / 64 < nw,
{
    let h = (((k as u64) as u128 * 0x9E37_79B9_7F4A_7C15u128) as u64) as int;
    assert(0 <= h < 0x1_0000_0000_0000_0000);
    assert(0 <= h * (64 * nw)) by (nonlinear_arith) requires 0 <= h, nw >= 1;
    assert(h * (64 * nw) < 0x1_0000_0000_0000_0000 * (64 * nw)) by (nonlinear_arith) requires 0 <= h < 0x1_0000_0000_0000_0000, nw >= 1;
    assert(h * (64 * nw) / 0x1_0000_0000_0000_0000 < 64 * nw) by (nonlinear_arith)
        requires 0 <= h * (64 * nw), h * (64 * nw) < 0x1_0000_0000_0000_0000 * (64 * nw);
}

/// The filter position of `k` (`nw` words).
pub fn fslot_exec(k: i64, nw: usize) -> (i: usize)
    requires 1 <= nw < 0x100_0000,
    ensures i as int == fslot(k, nw as int), i < 64 * nw,
    no_unwind
{
    proof { lemma_fslot_bound(k, nw as int); }
    let h = ((k as u64) as u128 * 0x9E37_79B9_7F4A_7C15u128) as u64;
    ((h as u128 * (64 * nw) as u128) / 0x1_0000_0000_0000_0000u128) as usize
}

/// Whether key `k` passes the filter `fb`.
pub fn fpass_exec(fb: &Vec<u64>, k: i64) -> (r: bool)
    requires fb@.len() < 0x100_0000,
    ensures r == fpass(fb@, k),
    no_unwind
{
    let nw = fb.len();
    if nw == 0 {
        return true;
    }
    let i = fslot_exec(k, nw);
    let w = fb[i / 64];
    (w >> ((i % 64) as u64)) & 1 == 1
}

/// The source is well formed: equal column lengths below `2^40`; at most 64 chunks of whole records, each with
/// fewer than `2^32` records.
pub open spec fn ks_wf(ks: KeySrc) -> bool {
    match ks {
        KeySrc::Cols { k1, k2, n } => k1@.len() == n && k2@.len() == n && n < ID_LIMIT,
        KeySrc::Chunks { ch, nch } => ch@.len() == nch && nch <= 64
            && forall|c: int| 0 <= c < nch ==> (#[trigger] ch@[c])@.len() % 4 == 0 && ch@[c]@.len() / 4 < HI as int,
        KeySrc::FCols { k, n, fb } => k@.len() == n && n < ID_LIMIT && fb@.len() < 0x100_0000,
    }
}

/// `id` names a key of the source.
pub open spec fn ks_valid(ks: KeySrc, id: int) -> bool {
    match ks {
        KeySrc::Cols { k1, k2, n } => 0 <= id < n,
        KeySrc::Chunks { ch, nch } => 0 <= id && id / (HI as int) < (nch as int) && 4 * (id % (HI as int)) + 4 <= ch@[id / (HI as int)]@.len(),
        KeySrc::FCols { k, n, fb } => 0 <= id < n && fpass(fb@, k@[id]),
    }
}

/// The first key of `id`.
pub open spec fn ks_k1(ks: KeySrc, id: int) -> i64 {
    match ks {
        KeySrc::Cols { k1, k2, n } => k1@[id],
        KeySrc::Chunks { ch, nch } => ch@[id / (HI as int)]@[4 * (id % (HI as int))],
        KeySrc::FCols { k, n, fb } => k@[id],
    }
}

/// The second key of `id`.
pub open spec fn ks_k2(ks: KeySrc, id: int) -> i64 {
    match ks {
        KeySrc::Cols { k1, k2, n } => k2@[id],
        KeySrc::Chunks { ch, nch } => ch@[id / (HI as int)]@[4 * (id % (HI as int)) + 1],
        KeySrc::FCols { k, n, fb } => k@[id],
    }
}

/// The hash of `id`'s keys.
pub open spec fn ks_hash(ks: KeySrc, id: int) -> u64 { khash(ks_k1(ks, id), ks_k2(ks, id)) }

/// The entry of `id`.
pub open spec fn ks_ent(ks: KeySrc, id: int) -> int { ent(id, hfp(ks_hash(ks, id))) }

/// The number of parts of the build: `kp` row ranges of the columns, or the chunks.
pub open spec fn nparts(ks: KeySrc, kp: int) -> int {
    match ks { KeySrc::Cols { k1, k2, n } => kp, KeySrc::Chunks { ch, nch } => nch as int, KeySrc::FCols { k, n, fb } => kp }
}

/// The first id of part `t`.
pub open spec fn pbase(ks: KeySrc, kp: int, t: int) -> int {
    match ks {
        KeySrc::Cols { k1, k2, n } => split(n as int, kp, t),
        KeySrc::Chunks { ch, nch } => t * (HI as int),
        KeySrc::FCols { k, n, fb } => split(n as int, kp, t),
    }
}

/// The number of ids of part `t` (consecutive from `pbase`).
pub open spec fn pcnt(ks: KeySrc, kp: int, t: int) -> int {
    match ks {
        KeySrc::Cols { k1, k2, n } => split(n as int, kp, t + 1) - split(n as int, kp, t),
        KeySrc::Chunks { ch, nch } => (ch@[t]@.len() / 4) as int,
        KeySrc::FCols { k, n, fb } => split(n as int, kp, t + 1) - split(n as int, kp, t),
    }
}

/// The ids of a part are in range (`ks_inr`); they are valid unless the filter drops them.
pub proof fn lemma_parts(ks: KeySrc, kp: int, t: int, i: int)
    requires ks_wf(ks), kp >= 1, 0 <= t < nparts(ks, kp), 0 <= i < pcnt(ks, kp, t),
    ensures ks_inr(ks, pbase(ks, kp, t) + i), ks_valid(ks, pbase(ks, kp, t) + i) == ks_pass(ks, pbase(ks, kp, t) + i),
        pbase(ks, kp, t) + i < ID_LIMIT,
{
    match ks {
        KeySrc::Cols { k1, k2, n } => { lemma_split(n as int, kp, t, t + 1); lemma_split(n as int, kp, t + 1, kp); }
        KeySrc::FCols { k, n, fb } => { lemma_split(n as int, kp, t, t + 1); lemma_split(n as int, kp, t + 1, kp); }
        KeySrc::Chunks { ch, nch } => {
            let id = t * (HI as int) + i;
            assert(id / (HI as int) == t && id % (HI as int) == i) by (nonlinear_arith) requires 0 <= i < HI as int, t >= 0, id == t * (HI as int) + i;
            assert(4 * i + 4 <= ch@[t]@.len());
            assert(id < ID_LIMIT) by (nonlinear_arith) requires 0 <= i < HI as int, 0 <= t < 64, id == t * (HI as int) + i;
        }
    }
}

/// `id` lies in a part's range.
pub open spec fn ks_inr(ks: KeySrc, id: int) -> bool {
    match ks {
        KeySrc::Cols { k1, k2, n } => 0 <= id < n,
        KeySrc::Chunks { ch, nch } => ks_valid(ks, id),
        KeySrc::FCols { k, n, fb } => 0 <= id < n,
    }
}

/// An in-range id passes the source's filter.
pub open spec fn ks_pass(ks: KeySrc, id: int) -> bool {
    match ks {
        KeySrc::FCols { k, n, fb } => fpass(fb@, k@[id]),
        _ => true,
    }
}

/// Every valid id lies in some part.
pub proof fn lemma_part_of(ks: KeySrc, kp: int, id: int) -> (ti: (int, int))
    requires ks_wf(ks), kp >= 1, ks_valid(ks, id),
    ensures 0 <= ti.0 < nparts(ks, kp), 0 <= ti.1 < pcnt(ks, kp, ti.0), pbase(ks, kp, ti.0) + ti.1 == id,
{
    match ks {
        KeySrc::Cols { k1, k2, n } => {
            lemma_split(n as int, kp, 0, kp);
            lemma_split_find(n as int, kp, id, 0, kp)
        }
        KeySrc::FCols { k, n, fb } => {
            lemma_split(n as int, kp, 0, kp);
            lemma_split_find(n as int, kp, id, 0, kp)
        }
        KeySrc::Chunks { ch, nch } => {
            let t = id / (HI as int);
            let i = id % (HI as int);
            assert(id == t * (HI as int) + i) by (nonlinear_arith) requires t == id / (HI as int), i == id % (HI as int);
            (t, i)
        }
    }
}

/// The range `a..b` of the `k` splits of `0..n` holding position `x` (`split(a) <= x < split(b)`).
pub proof fn lemma_split_find(n: int, k: int, x: int, a: int, b: int) -> (ti: (int, int))
    requires n >= 0, k >= 1, 0 <= a < b <= k, split(n, k, a) <= x < split(n, k, b),
    ensures 0 <= ti.0 < k, 0 <= ti.1 < split(n, k, ti.0 + 1) - split(n, k, ti.0), split(n, k, ti.0) + ti.1 == x,
    decreases b - a,
{
    if b == a + 1 {
        (a, x - split(n, k, a))
    } else {
        let m = a + (b - a) / 2;
        if x < split(n, k, m) { lemma_split_find(n, k, x, a, m) } else { lemma_split_find(n, k, x, m, b) }
    }
}

/// The keys of `id` (`ks_valid`).
pub fn key_at(ks: &KeySrc, id: u64) -> (r: (i64, i64))
    requires ks_wf(*ks), ks_valid(*ks, id as int),
    ensures r.0 == ks_k1(*ks, id as int), r.1 == ks_k2(*ks, id as int),
    no_unwind
{
    key_in(ks, id)
}

/// The keys of an in-range `id`.
pub fn key_in(ks: &KeySrc, id: u64) -> (r: (i64, i64))
    requires ks_wf(*ks), ks_inr(*ks, id as int) || ks_valid(*ks, id as int),
    ensures r.0 == ks_k1(*ks, id as int), r.1 == ks_k2(*ks, id as int),
    no_unwind
{
    match ks {
        KeySrc::Cols { k1, k2, n } => (k1[id as usize], k2[id as usize]),
        KeySrc::FCols { k, n, fb } => { let x = k[id as usize]; (x, x) },
        KeySrc::Chunks { ch, nch } => {
            let c = (id / HI) as usize;
            let i = (id % HI) as usize;
            let v: &Vec<i64> = &ch[c];
            let vl = v.len();
            proof {
                assert(4 * (id as int % (HI as int)) + 4 <= v@.len());
                assert(i as int == id as int % (HI as int));
                assert(c as int == id as int / (HI as int));
            }
            (v[4 * i], v[4 * i + 1])
        }
    }
}

// ------------------------------------------------------------------------------------------------ segment tables

/// Slot `j` of table `tab` (segment `s` of `ns`, `cap` home slots) holds a valid id of the segment with its
/// fingerprint, and every slot from that entry's home slot to `j` is occupied.
pub open spec fn slot_ok(tab: Seq<u64>, j: int, s: int, ns: u64, cap: int, ks: KeySrc) -> bool {
    tab[j] != 0 ==> {
        let id = eid(tab[j]);
        &&& ks_valid(ks, id) && hseg(ks_hash(ks, id), ns) == s && efp(tab[j]) == hfp(ks_hash(ks, id))
        &&& home(efp(tab[j]), cap) <= j
        &&& forall|i: int| home(efp(tab[j]), cap) <= i <= j ==> #[trigger] tab[i] != 0
    }
}

pub open spec fn seg_ok(tab: Seq<u64>, s: int, ns: u64, cap: int, ks: KeySrc) -> bool {
    &&& cap >= 1 && cap <= tab.len()
    &&& forall|j: int| 0 <= j < tab.len() ==> #[trigger] slot_ok(tab, j, s, ns, cap, ks)
}

/// The index: one table per segment and its home slot count.
pub struct HIndex {
    pub tabs: Vec<Vec<u64>>,
    pub caps: Vec<u64>,
    pub ns: u64,
}

/// Every segment table is well formed and holds the entry of every valid id of its segment.
pub open spec fn hidx_ok(h: HIndex, ks: KeySrc) -> bool {
    &&& 1 <= h.ns <= 256 && h.tabs@.len() == h.ns && h.caps@.len() == h.ns
    &&& forall|s: int| 0 <= s < h.ns ==> #[trigger] seg_ok(h.tabs@[s]@, s, h.ns, h.caps@[s] as int, ks)
    &&& forall|id: int| #[trigger] ks_valid(ks, id) ==> exists|j: int| 0 <= j < h.tabs@[hseg(ks_hash(ks, id), h.ns)]@.len()
            && h.tabs@[hseg(ks_hash(ks, id), h.ns)]@[j] as int == ks_ent(ks, id)
}

/// Some valid id has keys `(x, y)`.
pub open spec fn ks_has(ks: KeySrc, x: i64, y: i64) -> bool {
    exists|id: int| #[trigger] ks_valid(ks, id) && ks_k1(ks, id) == x && ks_k2(ks, id) == y
}

/// The id with keys `(x, y)`, if any.
pub fn find(h: &HIndex, ks: &KeySrc, x: i64, y: i64) -> (r: Option<u64>)
    requires hidx_ok(*h, *ks), ks_wf(*ks),
    ensures
        r matches Some(id) ==> ks_valid(*ks, id as int) && ks_k1(*ks, id as int) == x && ks_k2(*ks, id as int) == y,
        r is None ==> !ks_has(*ks, x, y),
    no_unwind
{
    let hv = khash_exec(x, y);
    let hh = hv / HI;
    proof { lemma_seg_bound(hv, h.ns); }
    let s = ((hh * h.ns) / HI) as usize;
    let f = hh % FB;
    let tab: &Vec<u64> = &h.tabs[s];
    let cap = h.caps[s];
    let len = tab.len();
    proof {
        assert(seg_ok(tab@, s as int, h.ns, cap as int, *ks));
        lemma_home_bound(f as int, cap as int);
    }
    let h0 = ((f as u128 * cap as u128) / FB as u128) as usize;
    let mut j = h0;
    while j < len && tab[j] != 0
        invariant
            hidx_ok(*h, *ks), ks_wf(*ks), tab@ == h.tabs@[s as int]@, len == tab@.len(), cap == h.caps@[s as int],
            seg_ok(tab@, s as int, h.ns, cap as int, *ks), s as int == hseg(hv, h.ns), f as int == hfp(hv), hv == khash(x, y),
            h0 as int == home(f as int, cap as int), h0 <= j,
            forall|i: int| h0 <= i < j ==> #[trigger] tab@[i] != 0
                && !(efp(tab@[i]) == f && ks_k1(*ks, eid(tab@[i])) == x && ks_k2(*ks, eid(tab@[i])) == y),
        decreases len - j,
    {
        let v = tab[j];
        proof { assert(slot_ok(tab@, j as int, s as int, h.ns, cap as int, *ks)); }
        if v % FB == f {
            let id = v / FB - 1;
            let (a, b) = key_at(ks, id);
            if a == x && b == y {
                return Some(id);
            }
        }
        j = j + 1;
    }
    proof {
        if ks_has(*ks, x, y) {
            let id = choose|id: int| #[trigger] ks_valid(*ks, id) && ks_k1(*ks, id) == x && ks_k2(*ks, id) == y;
            assert(ks_hash(*ks, id) == hv);
            let jj = choose|jj: int| 0 <= jj < h.tabs@[hseg(ks_hash(*ks, id), h.ns)]@.len()
                && h.tabs@[hseg(ks_hash(*ks, id), h.ns)]@[jj] as int == ks_ent(*ks, id);
            let ghost fid = hfp(ks_hash(*ks, id));
            assert(0 <= fid < FB as int);
            assert(ks_valid(*ks, id));
            lemma_ent(id, fid);
            assert(slot_ok(tab@, jj, s as int, h.ns, cap as int, *ks));
            assert(eid(tab@[jj]) == id && efp(tab@[jj]) == fid);
            if jj < j {
                assert(tab@[jj] != 0);
            } else {
                assert(h0 <= j <= jj);
                assert(tab@[j as int] != 0);
            }
        }
    }
    None
}

/// `find` for a one-column filtered source (`FCols`) whose key column is `k`: the source itself stays ghost, so a
/// lookup builds no source handle.
pub fn find_k(h: &HIndex, k: &[i64], Ghost(ks): Ghost<KeySrc>, x: i64) -> (r: Option<u64>)
    requires hidx_ok(*h, ks), ks_wf(ks), ks is FCols, ks->k@ == k@,
    ensures
        r matches Some(id) ==> ks_valid(ks, id as int) && ks_k1(ks, id as int) == x && ks_k2(ks, id as int) == x,
        r is None ==> !ks_has(ks, x, x),
    no_unwind
{
    let hv = khash_exec(x, x);
    let hh = hv / HI;
    proof { lemma_seg_bound(hv, h.ns); }
    let s = ((hh * h.ns) / HI) as usize;
    let f = hh % FB;
    let tab: &Vec<u64> = &h.tabs[s];
    let cap = h.caps[s];
    let len = tab.len();
    proof {
        assert(seg_ok(tab@, s as int, h.ns, cap as int, ks));
        lemma_home_bound(f as int, cap as int);
    }
    let h0 = ((f as u128 * cap as u128) / FB as u128) as usize;
    let mut j = h0;
    while j < len && tab[j] != 0
        invariant
            hidx_ok(*h, ks), ks_wf(ks), ks is FCols, ks->k@ == k@, tab@ == h.tabs@[s as int]@, len == tab@.len(), cap == h.caps@[s as int],
            seg_ok(tab@, s as int, h.ns, cap as int, ks), s as int == hseg(hv, h.ns), f as int == hfp(hv), hv == khash(x, x),
            h0 as int == home(f as int, cap as int), h0 <= j,
            forall|i: int| h0 <= i < j ==> #[trigger] tab@[i] != 0
                && !(efp(tab@[i]) == f && ks_k1(ks, eid(tab@[i])) == x && ks_k2(ks, eid(tab@[i])) == x),
        decreases len - j,
    {
        let v = tab[j];
        proof { assert(slot_ok(tab@, j as int, s as int, h.ns, cap as int, ks)); }
        if v % FB == f {
            let id = v / FB - 1;
            proof {
                assert(v != 0 && v == tab@[j as int]);
                assert(eid(v) == id as int);
                assert(ks_valid(ks, id as int));
                match ks {
                    KeySrc::FCols { k: k2, n, fb } => {
                        assert(k2 == ks->k);
                        assert(k2@ == k@);
                        assert(0 <= id < n && k2@.len() == n);
                        assert(ks_k1(ks, id as int) == k@[id as int] && ks_k2(ks, id as int) == k@[id as int]);
                    },
                    _ => {},
                }
            }
            let a = k[id as usize];
            if a == x {
                return Some(id);
            }
        }
        j = j + 1;
    }
    proof {
        if ks_has(ks, x, x) {
            let id = choose|id: int| #[trigger] ks_valid(ks, id) && ks_k1(ks, id) == x && ks_k2(ks, id) == x;
            assert(ks_hash(ks, id) == hv);
            let jj = choose|jj: int| 0 <= jj < h.tabs@[hseg(ks_hash(ks, id), h.ns)]@.len()
                && h.tabs@[hseg(ks_hash(ks, id), h.ns)]@[jj] as int == ks_ent(ks, id);
            let ghost fid = hfp(ks_hash(ks, id));
            assert(0 <= fid < FB as int);
            assert(ks_valid(ks, id));
            lemma_ent(id, fid);
            assert(slot_ok(tab@, jj, s as int, h.ns, cap as int, ks));
            assert(eid(tab@[jj]) == id && efp(tab@[jj]) == fid);
            if jj < j {
                assert(tab@[jj] != 0);
            } else {
                assert(h0 <= j <= jj);
                assert(tab@[j as int] != 0);
            }
        }
    }
    None
}

/// Whether in-range `id` with first key `x` passes the source's filter.
pub fn ks_pass_exec(ks: &KeySrc, id: u64, x: i64) -> (r: bool)
    requires ks_wf(*ks), ks_inr(*ks, id as int), x == ks_k1(*ks, id as int),
    ensures r == ks_pass(*ks, id as int),
    no_unwind
{
    match ks {
        KeySrc::FCols { k, n, fb } => fpass_exec(&**fb, x),
        _ => true,
    }
}

/// `touch` with a ghost source.
pub fn touch_g(h: &HIndex, Ghost(ks): Ghost<KeySrc>, x: i64, y: i64) -> (t: u64)
    requires hidx_ok(*h, ks),
    no_unwind
{
    let hv = khash_exec(x, y);
    let hh = hv / HI;
    proof { lemma_seg_bound(hv, h.ns); }
    let s = ((hh * h.ns) / HI) as usize;
    let f = hh % FB;
    let tab: &Vec<u64> = &h.tabs[s];
    let cap = h.caps[s];
    proof {
        assert(seg_ok(tab@, s as int, h.ns, cap as int, ks));
        lemma_home_bound(f as int, cap as int);
    }
    let h0 = ((f as u128 * cap as u128) / FB as u128) as usize;
    tab[h0]
}

/// A read of the home slot of `(x, y)` (no meaning: it brings the slot's cache line in before `find`).
pub fn touch(h: &HIndex, ks: &KeySrc, x: i64, y: i64) -> (t: u64)
    requires hidx_ok(*h, *ks),
    no_unwind
{
    let hv = khash_exec(x, y);
    let hh = hv / HI;
    proof { lemma_seg_bound(hv, h.ns); }
    let s = ((hh * h.ns) / HI) as usize;
    let f = hh % FB;
    let tab: &Vec<u64> = &h.tabs[s];
    let cap = h.caps[s];
    proof {
        assert(seg_ok(tab@, s as int, h.ns, cap as int, *ks));
        lemma_home_bound(f as int, cap as int);
    }
    let h0 = ((f as u128 * cap as u128) / FB as u128) as usize;
    tab[h0]
}

/// A read of the first key of the id at the home slot of `(x, y)`, if occupied (no meaning: it brings the
/// record's cache line in before `find`).
pub fn touch_rec(h: &HIndex, ks: &KeySrc, x: i64, y: i64) -> (t: u64)
    requires hidx_ok(*h, *ks), ks_wf(*ks),
    no_unwind
{
    let hv = khash_exec(x, y);
    let hh = hv / HI;
    proof { lemma_seg_bound(hv, h.ns); }
    let s = ((hh * h.ns) / HI) as usize;
    let f = hh % FB;
    let tab: &Vec<u64> = &h.tabs[s];
    let cap = h.caps[s];
    proof {
        assert(seg_ok(tab@, s as int, h.ns, cap as int, *ks));
        lemma_home_bound(f as int, cap as int);
    }
    let h0 = ((f as u128 * cap as u128) / FB as u128) as usize;
    let v = tab[h0];
    if v == 0 {
        return 0;
    }
    proof { assert(slot_ok(tab@, h0 as int, s as int, h.ns, cap as int, *ks)); }
    let (a, _b) = key_at(ks, v / FB - 1);
    a as u64
}

// ------------------------------------------------------------------------------------------------ build: lists

/// The entries of the first `m` ids of part `t` that fall in segment `s`, in id order.
pub open spec fn plist(ks: KeySrc, kp: int, ns: u64, t: int, s: int, m: int) -> Seq<u64>
    decreases m,
{
    if m <= 0 {
        Seq::empty()
    } else {
        let p = plist(ks, kp, ns, t, s, m - 1);
        let id = pbase(ks, kp, t) + m - 1;
        if ks_valid(ks, id) && hseg(ks_hash(ks, id), ns) == s { p.push(ks_ent(ks, id) as u64) } else { p }
    }
}

pub proof fn lemma_plist_mono(ks: KeySrc, kp: int, ns: u64, t: int, s: int, m1: int, m2: int)
    requires 0 <= m1 <= m2,
    ensures
        plist(ks, kp, ns, t, s, m1).len() <= plist(ks, kp, ns, t, s, m2).len(),
        forall|j: int| 0 <= j < plist(ks, kp, ns, t, s, m1).len() ==>
            #[trigger] plist(ks, kp, ns, t, s, m2)[j] == plist(ks, kp, ns, t, s, m1)[j],
    decreases m2 - m1,
{
    if m2 > m1 {
        lemma_plist_mono(ks, kp, ns, t, s, m1, m2 - 1);
    }
}

/// The entry of id `pbase + i` of segment `s` is in the list of part `t`.
pub proof fn lemma_plist_has(ks: KeySrc, kp: int, ns: u64, t: int, s: int, i: int, m: int)
    requires 0 <= i < m, hseg(ks_hash(ks, pbase(ks, kp, t) + i), ns) == s, ks_valid(ks, pbase(ks, kp, t) + i),
    ensures exists|j: int| 0 <= j < plist(ks, kp, ns, t, s, m).len()
        && #[trigger] plist(ks, kp, ns, t, s, m)[j] == ks_ent(ks, pbase(ks, kp, t) + i) as u64,
    decreases m,
{
    if i < m - 1 {
        lemma_plist_has(ks, kp, ns, t, s, i, m - 1);
        let j = choose|j: int| 0 <= j < plist(ks, kp, ns, t, s, m - 1).len()
            && #[trigger] plist(ks, kp, ns, t, s, m - 1)[j] == ks_ent(ks, pbase(ks, kp, t) + i) as u64;
        lemma_plist_mono(ks, kp, ns, t, s, m - 1, m);
        assert(plist(ks, kp, ns, t, s, m)[j] == plist(ks, kp, ns, t, s, m - 1)[j]);
    } else {
        let p = plist(ks, kp, ns, t, s, m - 1);
        assert(plist(ks, kp, ns, t, s, m)[p.len() as int] == ks_ent(ks, pbase(ks, kp, t) + i) as u64);
    }
}

/// Every entry of a list is a valid id of segment `s` with its fingerprint.
pub open spec fn ent_ok(v: u64, s: int, ns: u64, ks: KeySrc) -> bool {
    let id = eid(v);
    &&& v != 0 && ks_valid(ks, id) && hseg(ks_hash(ks, id), ns) == s
    &&& efp(v) == hfp(ks_hash(ks, id)) && 0 <= efp(v) < FB as int
}

pub proof fn lemma_plist_ok(ks: KeySrc, kp: int, ns: u64, t: int, s: int, m: int)
    requires ks_wf(ks), kp >= 1, 0 <= t < nparts(ks, kp), 0 <= m <= pcnt(ks, kp, t),
    ensures forall|j: int| 0 <= j < plist(ks, kp, ns, t, s, m).len() ==> #[trigger] ent_ok(plist(ks, kp, ns, t, s, m)[j], s, ns, ks),
    decreases m,
{
    if m > 0 {
        lemma_plist_ok(ks, kp, ns, t, s, m - 1);
        let id = pbase(ks, kp, t) + m - 1;
        lemma_parts(ks, kp, t, m - 1);
        let f = hfp(ks_hash(ks, id));
        lemma_ent(id, f);
        let p = plist(ks, kp, ns, t, s, m - 1);
        assert forall|j: int| 0 <= j < plist(ks, kp, ns, t, s, m).len() implies #[trigger] ent_ok(plist(ks, kp, ns, t, s, m)[j], s, ns, ks) by {
            if j < p.len() {
                assert(plist(ks, kp, ns, t, s, m)[j] == p[j]);
            }
        }
    }
}

// ------------------------------------------------------------------------------------------------ build: tasks

/// Phase 1: the entry count of each segment in part `t`.
pub struct CountTask {
    pub ks: KeySrc,
    pub kp: usize,
    pub ns: u64,
    pub t: usize,
    pub base: u64,
    pub cnt: usize,
    pub counts: Vec<u64>,
}

impl WorkerTask for CountTask {
    type Output = Vec<u64>;

    open spec fn pre(&self) -> bool {
        &&& ks_wf(self.ks) && 1 <= self.kp && 1 <= self.ns <= 256 && self.t < nparts(self.ks, self.kp as int)
        &&& self.base as int == pbase(self.ks, self.kp as int, self.t as int) && self.cnt as int == pcnt(self.ks, self.kp as int, self.t as int)
        &&& self.counts@ == Seq::new(self.ns as nat, |_i: int| 0u64)
    }

    open spec fn post(&self, out: Vec<u64>) -> bool {
        &&& out@.len() == self.ns
        &&& forall|s: int| 0 <= s < self.ns ==> #[trigger] out@[s] as int
            == plist(self.ks, self.kp as int, self.ns, self.t as int, s, self.cnt as int).len()
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.base, self.base.wrapping_add(self.cnt as u64))
    }

    fn run(self) -> (out: Vec<u64>) {
        let CountTask { ks, kp, ns, t, base, cnt, counts } = self;
        count_part(&ks, kp, ns, t, base, cnt, counts)
    }
}

/// Phase 1 of part `t`: the entry count of each segment.
fn count_part(ks: &KeySrc, kp: usize, ns: u64, t: usize, base: u64, cnt: usize, counts: Vec<u64>) -> (out: Vec<u64>)
    requires
        ks_wf(*ks), 1 <= kp, 1 <= ns <= 256, t < nparts(*ks, kp as int),
        base as int == pbase(*ks, kp as int, t as int), cnt as int == pcnt(*ks, kp as int, t as int),
        counts@ == Seq::new(ns as nat, |_i: int| 0u64),
    ensures
        out@.len() == ns,
        forall|s: int| 0 <= s < ns ==> #[trigger] out@[s] as int == plist(*ks, kp as int, ns, t as int, s, cnt as int).len(),
    no_unwind
{
        let mut counts = counts;
        let mut i: usize = 0;
        while i < cnt
            invariant
                ks_wf(*ks), 1 <= kp, 1 <= ns <= 256, t < nparts(*ks, kp as int), i <= cnt,
                base as int == pbase(*ks, kp as int, t as int), cnt as int == pcnt(*ks, kp as int, t as int),
                counts@.len() == ns,
                forall|s: int| 0 <= s < ns ==> #[trigger] counts@[s] as int == plist(*ks, kp as int, ns, t as int, s, i as int).len(),
            decreases cnt - i,
        {
            proof { lemma_parts(*ks, kp as int, t as int, i as int); }
            let id = base + i as u64;
            let (x, y) = key_in(ks, id);
            if ks_pass_exec(ks, id, x) {
                let hv = khash_exec(x, y);
                proof { lemma_seg_bound(hv, ns); }
                let s = (((hv / HI) * ns) / HI) as usize;
                proof {
                    assert forall|s2: int| 0 <= s2 < ns implies plist(*ks, kp as int, ns, t as int, s2, i as int).len() <= i by {
                        lemma_plist_len(*ks, kp as int, ns, t as int, s2, i as int);
                    }
                }
                let c = counts[s];
                put(&mut counts, s, c + 1);
                proof {
                    assert forall|s2: int| 0 <= s2 < ns implies #[trigger] counts@[s2] as int
                        == plist(*ks, kp as int, ns, t as int, s2, i + 1).len() by {}
                }
            } else {
                proof {
                    assert forall|s2: int| 0 <= s2 < ns implies #[trigger] counts@[s2] as int
                        == plist(*ks, kp as int, ns, t as int, s2, i + 1).len() by {}
                }
            }
            i = i + 1;
        }
        counts
}

pub proof fn lemma_plist_len(ks: KeySrc, kp: int, ns: u64, t: int, s: int, m: int)
    requires m >= 0,
    ensures plist(ks, kp, ns, t, s, m).len() <= m,
    decreases m,
{
    if m > 0 { lemma_plist_len(ks, kp, ns, t, s, m - 1); }
}

/// Phase 2: part `t`'s entries grouped by segment: segment `s` at `offs[s] ..`, in id order.
pub struct PlaceTask {
    pub ks: KeySrc,
    pub kp: usize,
    pub ns: u64,
    pub t: usize,
    pub base: u64,
    pub cnt: usize,
    pub offs: Vec<u64>,
    pub cur: Vec<u64>,
    pub out: Vec<u64>,
}

/// `offs` are the region starts of the counted lists: `offs[s+1] = offs[s] + |list s|`, ending at `cnt`.
pub open spec fn offs_ok(offs: Seq<u64>, ks: KeySrc, kp: int, ns: u64, t: int, cnt: int) -> bool {
    &&& offs.len() == ns + 1 && offs[0] == 0 && offs[ns as int] <= cnt
    &&& forall|s: int| 0 <= s < ns ==> #[trigger] offs[s + 1] as int == offs[s] + plist(ks, kp, ns, t, s, cnt).len()
}

/// Region `s` of `out` lists the part's segment-`s` entries.
pub open spec fn placed_ok(out: Seq<u64>, offs: Seq<u64>, ks: KeySrc, kp: int, ns: u64, t: int, cnt: int) -> bool {
    &&& out.len() == cnt
    &&& forall|s: int, j: int| 0 <= s < ns && 0 <= j < plist(ks, kp, ns, t, s, cnt).len() ==>
            #[trigger] out[offs[s] + j] == #[trigger] plist(ks, kp, ns, t, s, cnt)[j]
}

pub proof fn lemma_offs_mono(offs: Seq<u64>, ks: KeySrc, kp: int, ns: u64, t: int, cnt: int, a: int, b: int)
    requires offs_ok(offs, ks, kp, ns, t, cnt), 0 <= a <= b <= ns,
    ensures offs[a] <= offs[b],
    decreases b - a,
{
    if b > a {
        lemma_offs_mono(offs, ks, kp, ns, t, cnt, a, b - 1);
        assert(offs[(b - 1) + 1] as int == offs[b - 1] + plist(ks, kp, ns, t, b - 1, cnt).len());
    }
}

impl WorkerTask for PlaceTask {
    type Output = Vec<u64>;

    open spec fn pre(&self) -> bool {
        &&& ks_wf(self.ks) && 1 <= self.kp && 1 <= self.ns <= 256 && self.t < nparts(self.ks, self.kp as int)
        &&& self.base as int == pbase(self.ks, self.kp as int, self.t as int) && self.cnt as int == pcnt(self.ks, self.kp as int, self.t as int)
        &&& offs_ok(self.offs@, self.ks, self.kp as int, self.ns, self.t as int, self.cnt as int)
        &&& self.cur@ == Seq::new(self.ns as nat, |_i: int| 0u64)
        &&& self.out@.len() == self.cnt
    }

    open spec fn post(&self, out: Vec<u64>) -> bool {
        placed_ok(out@, self.offs@, self.ks, self.kp as int, self.ns, self.t as int, self.cnt as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.base, self.base.wrapping_add(self.cnt as u64))
    }

    fn run(self) -> (out: Vec<u64>) {
        let PlaceTask { ks, kp, ns, t, base, cnt, offs, cur, out } = self;
        place_part(&ks, kp, ns, t, base, cnt, &offs, cur, out)
    }
}

/// Phase 2 of part `t`: its entries grouped by segment at the region starts `offs`.
fn place_part(ks: &KeySrc, kp: usize, ns: u64, t: usize, base: u64, cnt: usize, offs: &Vec<u64>, cur: Vec<u64>, out: Vec<u64>) -> (r: Vec<u64>)
    requires
        ks_wf(*ks), 1 <= kp, 1 <= ns <= 256, t < nparts(*ks, kp as int),
        base as int == pbase(*ks, kp as int, t as int), cnt as int == pcnt(*ks, kp as int, t as int),
        offs_ok(offs@, *ks, kp as int, ns, t as int, cnt as int),
        cur@ == Seq::new(ns as nat, |_i: int| 0u64), out@.len() == cnt,
    ensures placed_ok(r@, offs@, *ks, kp as int, ns, t as int, cnt as int),
    no_unwind
{
        let mut cur = cur;
        let mut out = out;
        let ghost kpi = kp as int;
        let ghost ti = t as int;
        let ghost cn = cnt as int;
        let mut i: usize = 0;
        while i < cnt
            invariant
                ks_wf(*ks), 1 <= kp, 1 <= ns <= 256, t < nparts(*ks, kpi), i <= cnt, kpi == kp, ti == t, cn == cnt,
                base as int == pbase(*ks, kpi, ti), cnt as int == pcnt(*ks, kpi, ti),
                offs_ok(offs@, *ks, kpi, ns, ti, cn), cur@.len() == ns, out@.len() == cnt,
                forall|s: int| 0 <= s < ns ==> #[trigger] cur@[s] as int == plist(*ks, kpi, ns, ti, s, i as int).len(),
                forall|s: int, j: int| 0 <= s < ns && 0 <= j < plist(*ks, kpi, ns, ti, s, i as int).len() ==>
                    #[trigger] out@[offs@[s] + j] == #[trigger] plist(*ks, kpi, ns, ti, s, i as int)[j],
            decreases cnt - i,
        {
            proof { lemma_parts(*ks, kpi, ti, i as int); }
            let id = base + i as u64;
            let (x, y) = key_in(ks, id);
            if ks_pass_exec(ks, id, x) {
                let hv = khash_exec(x, y);
                proof { lemma_seg_bound(hv, ns); }
                let s = (((hv / HI) * ns) / HI) as usize;
                let f = (hv / HI) % FB;
                proof { lemma_ent(id as int, f as int); }
                let e = (id + 1) * FB + f;
                let c = cur[s];
                proof {
                    lemma_plist_mono(*ks, kpi, ns, ti, s as int, i + 1, cn);
                    lemma_offs_mono(offs@, *ks, kpi, ns, ti, cn, s + 1, ns as int);
                }
                let pos = (offs[s] + c) as usize;
                let ghost out0 = out@;
                put(&mut out, pos, e);
                put(&mut cur, s, c + 1);
                proof {
                    assert forall|s2: int| 0 <= s2 < ns implies #[trigger] cur@[s2] as int == plist(*ks, kpi, ns, ti, s2, i + 1).len() by {}
                    assert forall|s2: int, j: int| 0 <= s2 < ns && 0 <= j < plist(*ks, kpi, ns, ti, s2, i + 1).len() implies
                        #[trigger] out@[offs@[s2] + j] == #[trigger] plist(*ks, kpi, ns, ti, s2, i + 1)[j] by {
                        lemma_plist_mono(*ks, kpi, ns, ti, s2, i + 1, cn);
                        if s2 == s as int {
                            if j < c as int {
                                assert(plist(*ks, kpi, ns, ti, s2, i + 1)[j] == plist(*ks, kpi, ns, ti, s2, i as int)[j]);
                                assert(out0[offs@[s2] + j] == plist(*ks, kpi, ns, ti, s2, i as int)[j]);
                            }
                        } else {
                            // the regions of other segments are disjoint from position `pos`
                            if s2 < s as int {
                                lemma_offs_mono(offs@, *ks, kpi, ns, ti, cn, s2 + 1, s as int);
                            } else {
                                lemma_offs_mono(offs@, *ks, kpi, ns, ti, cn, s + 1, s2);
                            }
                            assert(out0[offs@[s2] + j] == plist(*ks, kpi, ns, ti, s2, i as int)[j]);
                        }
                    }
                }
            } else {
                proof {
                    assert forall|s2: int| 0 <= s2 < ns implies #[trigger] cur@[s2] as int == plist(*ks, kpi, ns, ti, s2, i + 1).len() by {}
                    assert forall|s2: int, j: int| 0 <= s2 < ns && 0 <= j < plist(*ks, kpi, ns, ti, s2, i + 1).len() implies
                        #[trigger] out@[offs@[s2] + j] == #[trigger] plist(*ks, kpi, ns, ti, s2, i + 1)[j] by {
                        assert(plist(*ks, kpi, ns, ti, s2, i + 1) == plist(*ks, kpi, ns, ti, s2, i as int));
                    }
                }
            }
            i = i + 1;
        }
        out
}

/// Phases 1 and 2 in one task: part `t`'s entries counted per segment, then grouped by segment into one buffer
/// (`offs[s]..offs[s + 1]` is segment `s`, in id order). The task allocates its counts, region starts and buffer.
pub struct ScatterTask {
    pub ks: KeySrc,
    pub kp: usize,
    pub ns: u64,
    pub t: usize,
    pub base: u64,
    pub cnt: usize,
}

impl WorkerTask for ScatterTask {
    type Output = (Vec<u64>, Vec<u64>);

    open spec fn pre(&self) -> bool {
        &&& ks_wf(self.ks) && 1 <= self.kp && 1 <= self.ns <= 256 && self.t < nparts(self.ks, self.kp as int)
        &&& self.base as int == pbase(self.ks, self.kp as int, self.t as int) && self.cnt as int == pcnt(self.ks, self.kp as int, self.t as int)
    }

    open spec fn post(&self, out: (Vec<u64>, Vec<u64>)) -> bool {
        &&& offs_ok(out.1@, self.ks, self.kp as int, self.ns, self.t as int, self.cnt as int)
        &&& placed_ok(out.0@, out.1@, self.ks, self.kp as int, self.ns, self.t as int, self.cnt as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.base, self.base.wrapping_add(self.cnt as u64))
    }

    fn run(self) -> (out: (Vec<u64>, Vec<u64>)) {
        let ScatterTask { ks, kp, ns, t, base, cnt } = self;
        let ghost kpi = kp as int;
        let ghost ti = t as int;
        let ghost cn = cnt as int;
        let counts = count_part(&ks, kp, ns, t, base, cnt, zeros_u64(ns as usize));
        // region starts: running sums of the counts
        let mut offs = zeros_u64(ns as usize + 1);
        let mut s: usize = 0;
        let mut acc: u64 = 0;
        proof { lemma_lsum_total(ks, kpi, ns, ti, cn); }
        while s < ns as usize
            invariant
                s <= ns, 1 <= ns <= 256, offs@.len() == ns + 1, offs@[0] == 0, acc == offs@[s as int], counts@.len() == ns,
                cn == cnt as int, kpi == kp as int, ti == t as int,
                forall|q: int| 0 <= q < ns ==> #[trigger] counts@[q] as int == plist(ks, kpi, ns, ti, q, cn).len(),
                forall|q: int| 0 <= q < s ==> #[trigger] offs@[q + 1] as int == offs@[q] + plist(ks, kpi, ns, ti, q, cn).len(),
                acc as int == lsum(ks, kpi, ns, ti, cn, s as int), lsum(ks, kpi, ns, ti, cn, ns as int) <= cn,
            decreases ns - s,
        {
            proof { lemma_lsum_le(ks, kpi, ns, ti, cn, s + 1); }
            let c = counts[s];
            let ghost o0 = offs@;
            put(&mut offs, s + 1, acc + c);
            acc = acc + c;
            proof {
                assert forall|q: int| 0 <= q < s + 1 implies #[trigger] offs@[q + 1] as int == offs@[q] + plist(ks, kpi, ns, ti, q, cn).len() by {
                    if q < s { assert(offs@[q + 1] == o0[q + 1] && offs@[q] == o0[q]); }
                }
            }
            s = s + 1;
        }
        let cur = counts_zero(counts, ns);
        let out = place_part(&ks, kp, ns, t, base, cnt, &offs, cur, zeros_u64(cnt));
        (out, offs)
    }
}

/// The sum of the list lengths of segments `0..s`.
pub open spec fn lsum(ks: KeySrc, kp: int, ns: u64, t: int, m: int, s: int) -> int
    decreases s,
{
    if s <= 0 { 0 } else { lsum(ks, kp, ns, t, m, s - 1) + plist(ks, kp, ns, t, s - 1, m).len() }
}

pub proof fn lemma_lsum_le(ks: KeySrc, kp: int, ns: u64, t: int, m: int, s: int)
    requires 0 <= s <= ns, m >= 0,
    ensures 0 <= lsum(ks, kp, ns, t, m, s) <= lsum(ks, kp, ns, t, m, ns as int),
    decreases ns - s,
{
    if s < ns { lemma_lsum_le(ks, kp, ns, t, m, s + 1); }
    lemma_lsum_nonneg(ks, kp, ns, t, m, s);
}

/// One more id adds one to the list of its segment: the sums over segments `0..s` grow by one when its segment is
/// below `s`.
pub proof fn lemma_lsum_step(ks: KeySrc, kp: int, ns: u64, t: int, m: int, s: int)
    requires m >= 1, 0 <= s,
    ensures lsum(ks, kp, ns, t, m, s) == lsum(ks, kp, ns, t, m - 1, s)
        + if ks_valid(ks, pbase(ks, kp, t) + m - 1) && hseg(ks_hash(ks, pbase(ks, kp, t) + m - 1), ns) < s { 1int } else { 0int },
    decreases s,
{
    if s > 0 { lemma_lsum_step(ks, kp, ns, t, m, s - 1); }
}

/// The lists of all segments together hold every id of the part.
pub proof fn lemma_lsum_total(ks: KeySrc, kp: int, ns: u64, t: int, m: int)
    requires m >= 0, ns >= 1,
    ensures lsum(ks, kp, ns, t, m, ns as int) <= m,
    decreases m,
{
    if m == 0 {
        lemma_lsum_zero(ks, kp, ns, t, ns as int);
    } else {
        lemma_lsum_total(ks, kp, ns, t, m - 1);
        lemma_lsum_step(ks, kp, ns, t, m, ns as int);
        lemma_seg_bound(ks_hash(ks, pbase(ks, kp, t) + m - 1), ns);
    }
}

pub proof fn lemma_lsum_zero(ks: KeySrc, kp: int, ns: u64, t: int, s: int)
    ensures lsum(ks, kp, ns, t, 0, s) == 0,
    decreases s,
{
    if s > 0 { lemma_lsum_zero(ks, kp, ns, t, s - 1); }
}

pub proof fn lemma_lsum_nonneg(ks: KeySrc, kp: int, ns: u64, t: int, m: int, s: int)
    ensures lsum(ks, kp, ns, t, m, s) >= 0,
    decreases s,
{
    if s > 0 { lemma_lsum_nonneg(ks, kp, ns, t, m, s - 1); }
}

/// The counts zeroed again (to serve as the placement cursors).
fn counts_zero(counts: Vec<u64>, ns: u64) -> (r: Vec<u64>)
    requires counts@.len() == ns, ns <= 256,
    ensures r@ == Seq::new(ns as nat, |_i: int| 0u64),
    no_unwind
{
    let mut v = counts;
    let mut s: usize = 0;
    while s < ns as usize
        invariant s <= ns, ns <= 256, v@.len() == ns, forall|q: int| 0 <= q < s ==> #[trigger] v@[q] == 0u64,
        decreases ns - s,
    {
        put(&mut v, s, 0);
        s = s + 1;
    }
    proof { assert(v@ =~= Seq::new(ns as nat, |_i: int| 0u64)); }
    v
}

/// Phase 3: the table of segment `s` (`len` slots, `cap` of them home slots, allocated empty in `run`): the
/// segment's entries of every part, inserted by linear probing.
pub struct InsertTask {
    pub ks: KeySrc,
    pub kp: usize,
    pub ns: u64,
    pub s: usize,
    pub np: usize,
    pub parts: Arc<Vec<(Vec<u64>, Vec<u64>)>>,
    pub cap: u64,
    pub len: usize,
}

/// The part buffers and their region starts after phases 1 and 2.
pub open spec fn parts_ok(parts: Seq<(Vec<u64>, Vec<u64>)>, ks: KeySrc, kp: int, ns: u64, np: int) -> bool {
    &&& parts.len() == np && np == nparts(ks, kp)
    &&& forall|t: int| 0 <= t < np ==> offs_ok((#[trigger] parts[t]).1@, ks, kp, ns, t, pcnt(ks, kp, t))
        && placed_ok(parts[t].0@, parts[t].1@, ks, kp, ns, t, pcnt(ks, kp, t))
}

/// Some slot of the table holds `v`.
pub open spec fn in_tab(tab: Seq<u64>, v: u64) -> bool {
    exists|q: int| 0 <= q < tab.len() && tab[q] == v
}

/// The table holds the segment's entries of parts `0..t` and of the first `j` of part `t`.
pub open spec fn has_upto(tab: Seq<u64>, ks: KeySrc, kp: int, ns: u64, s: int, t: int, j: int) -> bool {
    forall|t2: int, j2: int| 0 <= t2 && 0 <= j2 && (t2 < t && j2 < plist(ks, kp, ns, t2, s, pcnt(ks, kp, t2)).len() || t2 == t && j2 < j) ==>
        #[trigger] in_tab(tab, plist(ks, kp, ns, t2, s, pcnt(ks, kp, t2))[j2])
}

/// Entries already present stay present when only empty slots change.
proof fn lemma_in_tab_keep(t0: Seq<u64>, t1: Seq<u64>, v: u64)
    requires in_tab(t0, v), v != 0, t1.len() == t0.len(),
        forall|q: int| 0 <= q < t0.len() && t0[q] != 0 ==> #[trigger] t1[q] == t0[q],
    ensures in_tab(t1, v),
{
    let q = choose|q: int| 0 <= q < t0.len() && t0[q] == v;
    assert(t1[q] == v);
}

/// Insert entry `e` (of segment `s`) by linear probing from its home slot; `false` when it reaches the end.
fn insert(tab: &mut Vec<u64>, cap: u64, e: u64, Ghost(s): Ghost<int>, Ghost(ns): Ghost<u64>, Ghost(ks): Ghost<KeySrc>) -> (ok: bool)
    requires seg_ok(old(tab)@, s, ns, cap as int, ks), ent_ok(e, s, ns, ks),
    ensures
        seg_ok(final(tab)@, s, ns, cap as int, ks), final(tab)@.len() == old(tab)@.len(),
        forall|q: int| 0 <= q < old(tab)@.len() && old(tab)@[q] != 0 ==> #[trigger] final(tab)@[q] == old(tab)@[q],
        ok ==> exists|q: int| 0 <= q < final(tab)@.len() && #[trigger] final(tab)@[q] == e,
    no_unwind
{
    let len = tab.len();
    let f = e % FB;
    proof { lemma_home_bound(f as int, cap as int); }
    let h0 = ((f as u128 * cap as u128) / FB as u128) as usize;
    let mut j = h0;
    while j < len && tab[j] != 0
        invariant
            seg_ok(tab@, s, ns, cap as int, ks), len == tab@.len(), h0 as int == home(f as int, cap as int), h0 <= j,
            f as int == efp(e), forall|i: int| h0 <= i < j ==> #[trigger] tab@[i] != 0,
        decreases len - j,
    {
        j = j + 1;
    }
    if j >= len {
        return false;
    }
    let ghost t0 = tab@;
    put(tab, j, e);
    proof {
        assert forall|q: int| 0 <= q < tab@.len() implies #[trigger] slot_ok(tab@, q, s, ns, cap as int, ks) by {
            if q != j as int {
                assert(slot_ok(t0, q, s, ns, cap as int, ks));
                if t0[q] != 0 {
                    assert forall|i: int| home(efp(tab@[q]), cap as int) <= i <= q implies #[trigger] tab@[i] != 0 by {
                        if i != j as int { assert(t0[i] != 0); }
                    }
                }
            } else {
                assert forall|i: int| home(efp(tab@[q]), cap as int) <= i <= q implies #[trigger] tab@[i] != 0 by {
                    if i != j as int { assert(t0[i] != 0); }
                }
            }
        }
        assert(tab@[j as int] == e);
    }
    true
}

impl WorkerTask for InsertTask {
    type Output = (Vec<u64>, bool);

    open spec fn pre(&self) -> bool {
        &&& ks_wf(self.ks) && 1 <= self.kp && 1 <= self.ns <= 256 && self.s < self.ns
        &&& parts_ok(self.parts@, self.ks, self.kp as int, self.ns, self.np as int)
        &&& self.cap >= 1 && (self.cap as int) <= self.len
    }

    open spec fn post(&self, out: (Vec<u64>, bool)) -> bool {
        out.1 ==> seg_ok(out.0@, self.s as int, self.ns, self.cap as int, self.ks)
            && has_upto(out.0@, self.ks, self.kp as int, self.ns, self.s as int, self.np as int, 0)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.s as u64, (self.s as u64).wrapping_add(1))
    }

    fn run(self) -> (out: (Vec<u64>, bool)) {
        let InsertTask { ks, kp, ns, s, np, parts, cap, len } = self;
        let mut tab = zeros_u64(len);
        let parts: &Vec<(Vec<u64>, Vec<u64>)> = &*parts;
        let ghost kpi = kp as int;
        let ghost si = s as int;
        proof {
            assert forall|q: int| 0 <= q < tab@.len() implies #[trigger] slot_ok(tab@, q, si, ns, cap as int, ks) by {}
        }
        let mut t: usize = 0;
        while t < np
            invariant
                ks_wf(ks), 1 <= kp, 1 <= ns <= 256, s < ns, kpi == kp, si == s, t <= np, cap >= 1,
                parts_ok(parts@, ks, kpi, ns, np as int),
                seg_ok(tab@, si, ns, cap as int, ks), has_upto(tab@, ks, kpi, ns, si, t as int, 0),
            decreases np - t,
        {
            let ob: &Vec<u64> = &parts[t].1;
            let buf: &Vec<u64> = &parts[t].0;
            let ghost pc = pcnt(ks, kpi, t as int);
            let ghost lst = plist(ks, kpi, ns, t as int, si, pc);
            proof {
                assert(offs_ok(ob@, ks, kpi, ns, t as int, pc));
                assert(placed_ok(buf@, ob@, ks, kpi, ns, t as int, pc));
                lemma_offs_mono(ob@, ks, kpi, ns, t as int, pc, s + 1, ns as int);
                lemma_offs_mono(ob@, ks, kpi, ns, t as int, pc, si, si + 1);
                assert(ob@[si + 1] as int == ob@[si] + lst.len());
                assert(ob@[si] <= ob@[si + 1] <= pc && pc == buf@.len());
                lemma_plist_ok(ks, kpi, ns, t as int, si, pc);
            }
            let blen = buf.len();
            let a = ob[s] as usize;
            let b = ob[s + 1] as usize;
            proof { assert(ob@[si + 1] <= blen); }
            let mut j = a;
            while j < b
                invariant
                    ks_wf(ks), 1 <= kp, 1 <= ns <= 256, s < ns, kpi == kp, si == s, t < np, cap >= 1,
                    parts_ok(parts@, ks, kpi, ns, np as int),
                    a <= j <= b, b <= buf@.len(), b - a == lst.len(), a == ob@[si],
                    pc == pcnt(ks, kpi, t as int), lst == plist(ks, kpi, ns, t as int, si, pc),
                    buf@ == parts@[t as int].0@, ob@ == parts@[t as int].1@,
                    forall|q: int| 0 <= q < lst.len() ==> #[trigger] ent_ok(lst[q], si, ns, ks),
                    forall|q: int| 0 <= q < lst.len() ==> #[trigger] buf@[a + q] == lst[q],
                    seg_ok(tab@, si, ns, cap as int, ks), has_upto(tab@, ks, kpi, ns, si, t as int, j - a),
                decreases b - j,
            {
                let e = buf[j];
                proof { assert(buf@[a + (j - a)] == lst[j - a]); assert(ent_ok(lst[j - a], si, ns, ks)); }
                let ghost tab0 = tab@;
                if !insert(&mut tab, cap, e, Ghost(si), Ghost(ns), Ghost(ks)) {
                    return (tab, false);
                }
                proof {
                    assert forall|t2: int, j2: int| 0 <= t2 && 0 <= j2 && (t2 < t && j2 < plist(ks, kpi, ns, t2, si, pcnt(ks, kpi, t2)).len()
                        || t2 == t && j2 < j + 1 - a) implies
                        #[trigger] in_tab(tab@, plist(ks, kpi, ns, t2, si, pcnt(ks, kpi, t2))[j2]) by {
                        if t2 == t && j2 == j - a {
                            let q = choose|q: int| 0 <= q < tab@.len() && #[trigger] tab@[q] == e;
                            assert(tab@[q] == lst[j2]);
                        } else {
                            let v = plist(ks, kpi, ns, t2, si, pcnt(ks, kpi, t2))[j2];
                            assert(in_tab(tab0, v));
                            lemma_plist_ok(ks, kpi, ns, t2, si, pcnt(ks, kpi, t2));
                            assert(ent_ok(v, si, ns, ks));
                            lemma_in_tab_keep(tab0, tab@, v);
                        }
                    }
                }
                j = j + 1;
            }
            proof {
                assert forall|t2: int, j2: int| 0 <= t2 && 0 <= j2 && (t2 < t + 1 && j2 < plist(ks, kpi, ns, t2, si, pcnt(ks, kpi, t2)).len()
                    || t2 == t + 1 && j2 < 0) implies
                    #[trigger] in_tab(tab@, plist(ks, kpi, ns, t2, si, pcnt(ks, kpi, t2))[j2]) by {
                    if t2 == t { assert(j2 < b - a); }
                }
            }
            t = t + 1;
        }
        (tab, true)
    }
}

// ------------------------------------------------------------------------------------------------ build

/// The smallest segment count that is a power of two, at least `want` and at most 256.
fn seg_count(want: u64) -> (ns: u64)
    ensures 1 <= ns <= 256,
{
    let mut ns: u64 = 1;
    while ns < want && ns <= 128
        invariant 1 <= ns <= 256,
        decreases 256 - ns,
    {
        ns = ns * 2;
    }
    ns
}

/// The hash index of the source, built with at most `workers` threads (`None` if an insert reached a table end,
/// which an exact spill area of `cnt` slots never lets happen).
pub fn build(ks: KeySrc, workers: usize, dispatch: &mut Dispatch) -> (r: Result<Option<HIndex>, WorkerFailure>)
    requires ks_wf(ks), 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(Some(h)) ==> hidx_ok(h, ks),
{
    // parts and segments
    let total: u64 = match &ks {
        KeySrc::Cols { k1, k2, n } => *n as u64,
        KeySrc::FCols { k, n, fb } => *n as u64,
        KeySrc::Chunks { ch, nch } => {
            let mut tot: u64 = 0;
            let mut c: usize = 0;
            while c < ch.len()
                decreases ch.len() - c,
            {
                let l = (ch[c].len() / 4) as u64;
                if tot < 0x1_0000_0000_0000 && l < 0x1_0000_0000_0000 { tot = tot + l; }
                c = c + 1;
            }
            tot
        },
    };
    let kp: usize = match &ks {
        KeySrc::Cols { k1, k2, n } => { let w = *n / 0x1_0000 + 1; if w < workers { w } else { workers } },
        KeySrc::FCols { k, n, fb } => { let w = *n / 0x1_0000 + 1; if w < workers { w } else { workers } },
        KeySrc::Chunks { ch, nch } => 1,
    };
    let np: usize = match &ks { KeySrc::Cols { k1, k2, n } => kp, KeySrc::Chunks { ch, nch } => *nch, KeySrc::FCols { k, n, fb } => kp };
    assert(np as int == nparts(ks, kp as int));
    // about 2^20 entries per segment, and a segment per worker
    // about 2^20 entries per segment, and a segment per worker when the entries fill them
    let total = if total > 0xFFFF_FFFF_FFFF { 0xFFFF_FFFF_FFFF } else { total };
    let want = { let w = total / 0x10_0000 + 1; let par = total / 0x1_0000 + 1; let p = if par < workers as u64 { par } else { workers as u64 }; if w > p { w } else { p } };
    let ns = seg_count(want);
    // 1-2. per part: counts and placement by segment
    let mut stasks: Vec<ScatterTask> = Vec::new();
    let mut t: usize = 0;
    while t < np
        invariant
            t <= np, np as int == nparts(ks, kp as int), ks_wf(ks), 1 <= kp, 1 <= ns <= 256, stasks@.len() == t,
            forall|j: int| 0 <= j < t ==> (#[trigger] stasks@[j]).pre() && stasks@[j].ks == ks && stasks@[j].kp == kp
                && stasks@[j].ns == ns && stasks@[j].t == j && stasks@[j].cnt as int == pcnt(ks, kp as int, j),
        decreases np - t,
    {
        let (base, cnt) = part_range(&ks, kp, t);
        stasks.push(ScatterTask { ks: ks_clone(&ks), kp, ns, t, base, cnt });
        t = t + 1;
    }
    let ghost stv = stasks@;
    let souts = match run_tasks(stasks, workers, dispatch) { Ok(o) => o, Err(e) => { return Err(e); } };
    proof {
        assert forall|t: int| 0 <= t < np implies offs_ok((#[trigger] souts@[t]).1@, ks, kp as int, ns, t, pcnt(ks, kp as int, t))
            && placed_ok(souts@[t].0@, souts@[t].1@, ks, kp as int, ns, t, pcnt(ks, kp as int, t)) by {
            assert(stv[t].post(souts@[t]));
        }
    }
    // segment sizes (they only size the tables: an insert that reaches a table end makes the build fail)
    let mut segcnt: Vec<u64> = zeros_u64(ns as usize);
    let mut q: usize = 0;
    while q < np
        invariant q <= np, souts@.len() == np, segcnt@.len() == ns, ns <= 256,
        decreases np - q,
    {
        let o: &Vec<u64> = &souts[q].1;
        let mut s: usize = 0;
        while s < ns as usize && s + 1 < o.len()
            invariant segcnt@.len() == ns, ns <= 256, s <= ns,
            decreases ns - s,
        {
            let c = if o[s + 1] >= o[s] { o[s + 1] - o[s] } else { 0 };
            let sc = segcnt[s];
            if sc > 0xFFFF_FFFF_FFFF || c > 0xFFFF_FFFF_FFFF { return Ok(None); }
            segcnt.set(s, sc + c);
            s = s + 1;
        }
        q = q + 1;
    }
    let parts = Arc::new(souts);
    // 3. one table per segment, one task each (the pool runs at most `workers` of them at a time)
    let mut caps: Vec<u64> = Vec::new();
    let mut itasks: Vec<InsertTask> = Vec::new();
    let mut s: usize = 0;
    while s < ns as usize
        invariant
            s <= ns, 1 <= ns <= 256, ks_wf(ks), 1 <= kp, segcnt@.len() == ns, 1 <= workers <= MAX_WORKERS,
            parts_ok(parts@, ks, kp as int, ns, np as int),
            itasks@.len() == s, caps@.len() == s,
            forall|x: int| 0 <= x < s ==> (#[trigger] itasks@[x]).pre() && itasks@[x].ks == ks && itasks@[x].kp == kp
                && itasks@[x].ns == ns && itasks@[x].s == x && itasks@[x].np == np && itasks@[x].cap == caps@[x],
        decreases ns - s,
    {
        let c = segcnt[s];
        if c > 0xFFFF_FFFF_FFFF || (3 * c + 1) as u128 > usize::MAX as u128 { return Ok(None); }
        let cap = 2 * c + 1;
        caps.push(cap);
        itasks.push(InsertTask { ks: ks_clone(&ks), kp, ns, s, np, parts: parts.clone(), cap, len: (cap + c) as usize });
        s = s + 1;
    }
    let ghost itv = itasks@;
    let outs = match run_tasks(itasks, workers, dispatch) { Ok(o) => o, Err(e) => { return Err(e); } };
    let mut outs = outs;
    let nq = ns as usize;
    let mut tabs: Vec<Vec<u64>> = Vec::new();
    let mut q: usize = 0;
    while q < nq
        invariant
            q <= nq, nq == ns, outs@.len() == nq - q, tabs@.len() == q, caps@.len() == nq,
            forall|x: int| 0 <= x < nq - q ==> itv[q + x].post(#[trigger] outs@[x]),
            forall|x: int| 0 <= x < nq ==> #[trigger] itv[x].ks == ks && itv[x].kp == kp && itv[x].ns == ns
                && itv[x].s == x && itv[x].np == np && itv[x].cap == caps@[x],
            forall|x: int| 0 <= x < q ==> #[trigger] seg_ok(tabs@[x]@, x, ns, caps@[x] as int, ks)
                && has_upto(tabs@[x]@, ks, kp as int, ns, x, np as int, 0),
        decreases nq - q,
    {
        let ghost o0 = outs@;
        let (tb, ok) = outs.remove(0);
        proof {
            assert(itv[q as int].post(o0[0]));
            assert forall|x: int| 0 <= x < nq - (q + 1) implies itv[(q + 1) + x].post(#[trigger] outs@[x]) by {
                assert(outs@[x] == o0[x + 1]);
            }
        }
        if !ok { return Ok(None); }
        tabs.push(tb);
        q = q + 1;
    }
    let h = HIndex { tabs, caps, ns };
    proof {
        assert forall|id: int| #[trigger] ks_valid(ks, id) implies exists|j: int| 0 <= j < h.tabs@[hseg(ks_hash(ks, id), h.ns)]@.len()
            && h.tabs@[hseg(ks_hash(ks, id), h.ns)]@[j] as int == ks_ent(ks, id) by {
            let (t, i) = lemma_part_of(ks, kp as int, id);
            let sg = hseg(ks_hash(ks, id), ns);
            lemma_seg_bound(ks_hash(ks, id), ns);
            lemma_plist_has(ks, kp as int, ns, t, sg, i, pcnt(ks, kp as int, t));
            let j2 = choose|j2: int| 0 <= j2 < plist(ks, kp as int, ns, t, sg, pcnt(ks, kp as int, t)).len()
                && #[trigger] plist(ks, kp as int, ns, t, sg, pcnt(ks, kp as int, t))[j2] == ks_ent(ks, pbase(ks, kp as int, t) + i) as u64;
            assert(seg_ok(h.tabs@[sg]@, sg, ns, h.caps@[sg] as int, ks));
            assert(has_upto(h.tabs@[sg]@, ks, kp as int, ns, sg, np as int, 0));
            assert(in_tab(h.tabs@[sg]@, plist(ks, kp as int, ns, t, sg, pcnt(ks, kp as int, t))[j2]));
            let q = choose|q: int| 0 <= q < h.tabs@[sg]@.len() && h.tabs@[sg]@[q] == plist(ks, kp as int, ns, t, sg, pcnt(ks, kp as int, t))[j2];
            lemma_parts(ks, kp as int, t, i);
            assert(pbase(ks, kp as int, t) + i == id);
            let f = hfp(ks_hash(ks, id));
            assert(0 <= f < FB as int);
            lemma_ent(id, f);
            assert(ks_ent(ks, id) == ent(id, f));
            assert(h.tabs@[sg]@[q] == ks_ent(ks, id) as u64);
            assert(h.tabs@[sg]@[q] as int == ks_ent(ks, id));
            assert(sg == hseg(ks_hash(ks, id), h.ns));
            assert(0 <= q < h.tabs@[hseg(ks_hash(ks, id), h.ns)]@.len() && h.tabs@[hseg(ks_hash(ks, id), h.ns)]@[q] as int == ks_ent(ks, id));
        }
    }
    Ok(Some(h))
}

/// A copy of the source handle (the chunks are shared).
pub fn ks_clone(ks: &KeySrc) -> (r: KeySrc)
    ensures r == *ks,
{
    match ks {
        KeySrc::Cols { k1, k2, n } => KeySrc::Cols { k1: *k1, k2: *k2, n: *n },
        KeySrc::Chunks { ch, nch } => KeySrc::Chunks { ch: ch.clone(), nch: *nch },
        KeySrc::FCols { k, n, fb } => KeySrc::FCols { k: *k, n: *n, fb: fb.clone() },
    }
}

/// The first id and the id count of part `t`.
fn part_range(ks: &KeySrc, kp: usize, t: usize) -> (r: (u64, usize))
    requires ks_wf(*ks), 1 <= kp, t < nparts(*ks, kp as int),
    ensures r.0 as int == pbase(*ks, kp as int, t as int), r.1 as int == pcnt(*ks, kp as int, t as int),
{
    match ks {
        KeySrc::Cols { k1, k2, n } => {
            proof { lemma_split(*n as int, kp as int, t as int, t + 1); lemma_split(*n as int, kp as int, t + 1, kp as int); }
            let a = split_exec(*n, kp, t);
            let b = split_exec(*n, kp, t + 1);
            (a as u64, b - a)
        }
        KeySrc::FCols { k, n, fb } => {
            proof { lemma_split(*n as int, kp as int, t as int, t + 1); lemma_split(*n as int, kp as int, t + 1, kp as int); }
            let a = split_exec(*n, kp, t);
            let b = split_exec(*n, kp, t + 1);
            (a as u64, b - a)
        }
        KeySrc::Chunks { ch, nch } => {
            ((t as u64) * HI, ch[t].len() / 4)
        }
    }
}

/// Run tasks: serially on the calling thread when one worker is allowed (or there is one task), else by one
/// `fork_join` (the pool runs at most `workers` of them at a time).
pub fn run_tasks<T: WorkerTask>(tasks: Vec<T>, workers: usize, dispatch: &mut Dispatch) -> (r: Result<Vec<T::Output>, WorkerFailure>)
    requires 1 <= workers <= MAX_WORKERS, forall|i: int| 0 <= i < tasks@.len() ==> #[trigger] tasks@[i].pre(),
    ensures r matches Ok(outs) ==> outs@.len() == tasks@.len()
        && forall|i: int| 0 <= i < tasks@.len() ==> #[trigger] tasks@[i].post(outs@[i]),
{
    let ghost tv = tasks@;
    let n = tasks.len();
    if workers > 1 && n > 1 {
        return fork_join(dispatch, tasks);
    }
    // serial: in task order
    let mut tasks = tasks;
    let mut outs: Vec<T::Output> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n, n == tv.len(), tasks@ == tv.subrange(i as int, n as int), outs@.len() == i,
            forall|j: int| 0 <= j < tv.len() ==> #[trigger] tv[j].pre(),
            forall|j: int| 0 <= j < i ==> #[trigger] tv[j].post(outs@[j]),
        decreases n - i,
    {
        let ghost t0 = tasks@;
        let x = tasks.remove(0);
        proof {
            assert(x == tv[i as int]);
            assert(tasks@ =~= tv.subrange(i + 1, n as int));
        }
        let o = x.run();
        outs.push(o);
        i = i + 1;
    }
    Ok(outs)
}

} // verus!
