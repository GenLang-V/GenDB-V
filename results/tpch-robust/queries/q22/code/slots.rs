//! Slots of customer keys: the anti-join marks, per orders row, the slot of its key, and a candidate customer looks
//! its key's slot up. A slot map is a function from keys to optional slots `0..nslots` under which a slot belongs
//! to one key only (`lemma_slot_key`), so "some orders row has key `k`" is "slot of `k` is marked" for every key
//! that has a slot. Two kinds, chosen from the data:
//! - dense: key `k` has slot `k - base` when `base <= k < base + nslots` (keys found to lie in a narrow range);
//! - hashed: a dense window, key `k` with slot `k - base` when `base <= k < base + nd` (`nd` may be 0), and `2^lp`
//!   parts of a hash table (`common::keytab`) of the other candidate keys, part `p` holding the keys whose hash has
//!   top bits `p`; the slot of such a key is its position in its part plus the part's start `starts[p]`, and the
//!   parts' slots follow the window's (`starts[0] == nd`). The window holds the dense core of the keys when a few
//!   keys lie far from it.
//! - ranked: key `k` with slot `rank(k - base)` when bit `k - base` of the bit set `fw` is set, its rank among
//!   the set bits (`rank`); the bits are those of the candidate keys, so the slots are as many as the candidates.
//! A key without a slot is decided without the marks (`count`), so a map need not hold every candidate key.
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::WorkerTask;
use crate::agent::common::keytab::*;
use crate::agent::common::slice_marks::key_offset;
use crate::agent::rank::*;

verus! {

/// A slot map (see the module header).
pub struct SlotMap {
    pub dense: bool,
    pub ranked: bool,
    pub base: i64,
    pub nslots: u64,
    /// The dense window's slots of a hashed map.
    pub nd: u64,
    pub lp: u64,
    pub parts: Arc<Vec<KeyPart>>,
    pub starts: Arc<Vec<u64>>,
    /// The ranked map's bit set (`64 * fw.len() == nbits` bits from `base`), its prefix counts and the count table.
    pub nbits: u64,
    pub fw: Arc<Vec<u64>>,
    pub fr: Arc<Vec<u32>>,
    pub lut: Arc<Vec<u8>>,
}

/// The part of a key's hash.
pub open spec fn part_of(h: u64, lp: u64) -> int { (h >> ((64 - lp) as u64)) as int }

/// The slot of key `k`.
pub open spec fn slot_of(m: SlotMap, k: i64) -> Option<int> {
    if m.ranked {
        let d = k as int - m.base as int;
        if set_at((*m.fw)@, d) { Some(rank_of((*m.fw)@, (*m.fr)@, d)) } else { None }
    } else if m.dense {
        if m.base as int <= k as int && (k as int) < m.base as int + m.nslots as int { Some(k as int - m.base as int) } else { None }
    } else if m.base as int <= k as int && (k as int) < m.base as int + m.nd as int {
        Some(k as int - m.base as int)
    } else {
        let h = khash(k);
        let p = part_of(h, m.lp);
        match find_in((*m.parts)@[p], h << m.lp, k) {
            Some(j) => Some((*m.starts)@[p] as int + j),
            None => None,
        }
    }
}

/// The map is well formed.
pub open spec fn map_wf(m: SlotMap) -> bool {
    &&& m.nslots < 0x8000_0000_0000_0000u64
    &&& m.nslots as int / 64 + 1 <= usize::MAX
    &&& m.ranked ==> !m.dense && rank_wf((*m.fw)@, (*m.fr)@, m.nslots as int) && pc_lut_ok((*m.lut)@)
        && m.nbits as int == 64 * (*m.fw)@.len()
    &&& !m.dense && !m.ranked ==> {
        &&& 1 <= m.lp <= 16
        &&& (*m.parts)@.len() == pow2n(m.lp)
        &&& (*m.starts)@.len() == pow2n(m.lp) + 1
        &&& (*m.starts)@[0] == m.nd
        &&& (*m.starts)@[pow2n(m.lp) as int] == m.nslots
        &&& forall|p: int| 0 <= p < pow2n(m.lp) ==> #[trigger] part_wf((*m.parts)@[p])
            && (*m.starts)@[p + 1] == (*m.starts)@[p] + (*m.parts)@[p].keys@.len()
    }
}

/// The slot of key `k`.
#[verifier::spinoff_prover]
pub fn slot_lookup(m: &SlotMap, k: i64) -> (r: Option<u64>)
    requires map_wf(*m),
    ensures
        r matches Some(s) ==> slot_of(*m, k) == Some(s as int),
        r is None ==> slot_of(*m, k) is None,
    no_unwind
{
    if m.ranked {
        ranked_lookup(m, k)
    } else if m.dense {
        key_offset(k, m.base, m.nslots)
    } else if m.nd == 0 {
        hashed_lookup(m, k)
    } else {
        match key_offset(k, m.base, m.nd) {
            Some(d) => Some(d),
            None => hashed_lookup(m, k),
        }
    }
}

/// The slot of key `k` under a ranked map.
#[verifier::spinoff_prover]
fn ranked_lookup(m: &SlotMap, k: i64) -> (r: Option<u64>)
    requires map_wf(*m), m.ranked,
    ensures
        r matches Some(s) ==> slot_of(*m, k) == Some(s as int),
        r is None ==> slot_of(*m, k) is None,
    no_unwind
{
    match key_offset(k, m.base, m.nbits) {
        None => None,
        Some(d) => {
            let nw = m.fw.len();
            proof { assert((d as int) / 64 < nw as int); }
            let w = (d / 64) as usize;
            let b = d % 64;
            proof { assert((w as int) < (*m.fw)@.len()); }
            let x = m.fw[w];
            proof {
                assert(w as int == d as int / 64 && b as int == d as int % 64);
                assert(x == (*m.fw)@[d as int / 64]);
            }
            if bit_set(x, b) {
                proof { assert(set_at((*m.fw)@, d as int)); }
                let y = low_bits(x, b);
                let p = popcnt(&m.lut, y);
                proof {
                    lemma_rank_order((*m.fw)@, (*m.fr)@, m.nslots as int, d as int, d as int);
                    assert(m.fr@.len() == m.fw@.len() + 1);
                }
                let f = m.fr[w] as u64;
                proof {
                    assert(below(x, b as int) == p as nat);
                    assert(rank_of((*m.fw)@, (*m.fr)@, d as int) == f as int + p as int);
                }
                Some(f + p)
            } else {
                None
            }
        },
    }
}

/// The slot of key `k` outside the window of a hashed map.
#[verifier::spinoff_prover]
fn hashed_lookup(m: &SlotMap, k: i64) -> (r: Option<u64>)
    requires map_wf(*m), !m.dense, !m.ranked, !(m.base as int <= k as int && (k as int) < m.base as int + m.nd as int),
    ensures
        r matches Some(s) ==> slot_of(*m, k) == Some(s as int),
        r is None ==> slot_of(*m, k) is None,
    no_unwind
{
    let h = hash_key(k);
    let ghost pg = part_of(h, m.lp);
    proof {
        lemma_shr_bound(h, m.lp);
        assert(0 <= pg < (*m.parts)@.len());
    }
    let np = m.parts.len();
    let pu = h >> (64 - m.lp);
    proof { assert(pu as int == pg); assert((pu as int) < np as int); }
    let p = pu as usize;
    let part = &m.parts[p];
    proof { assert(part_wf(*part)); }
    match part_find(part, h << m.lp, k) {
        Some(j) => {
            proof {
                lemma_find_in(*part, h << m.lp, k);
                lemma_starts(*m, pg);
                assert(slot_of(*m, k) == Some((*m.starts)@[pg] as int + j as int));
            }
            let st = m.starts[p];
            Some(st + j as u64)
        },
        None => None,
    }
}

/// The part and the position of key `k` in a hashed map.
pub open spec fn hpos_of(m: SlotMap, k: i64) -> Option<(int, int)> {
    let h = khash(k);
    let p = part_of(h, m.lp);
    match find_in((*m.parts)@[p], h << m.lp, k) {
        Some(j) => Some((p, j)),
        None => None,
    }
}

/// A found position is in its part and holds the key.
pub proof fn lemma_hpos(m: SlotMap, k: i64)
    requires map_wf(m), !m.dense, !m.ranked,
    ensures
        hpos_of(m, k) matches Some(pj) ==> pj.0 == part_of(khash(k), m.lp) && 0 <= pj.0 < (*m.parts)@.len()
            && 0 <= pj.1 < (*m.parts)@[pj.0].keys@.len() && (*m.parts)@[pj.0].keys@[pj.1] == k,
{
    let h = khash(k);
    lemma_shr_bound(h, m.lp);
    let p = part_of(h, m.lp);
    assert(part_wf((*m.parts)@[p]));
    lemma_find_in((*m.parts)@[p], h << m.lp, k);
}

/// The part and the position of key `k` in a hashed map.
#[verifier::spinoff_prover]
pub fn hashed_pos(m: &SlotMap, k: i64) -> (r: Option<(usize, usize)>)
    requires map_wf(*m), !m.dense, !m.ranked,
    ensures
        r matches Some(pj) ==> hpos_of(*m, k) == Some((pj.0 as int, pj.1 as int)),
        r is None ==> hpos_of(*m, k) is None,
    no_unwind
{
    let h = hash_key(k);
    let ghost pg = part_of(h, m.lp);
    proof {
        lemma_shr_bound(h, m.lp);
        assert(0 <= pg < (*m.parts)@.len());
    }
    let np = m.parts.len();
    let pu = h >> (64 - m.lp);
    proof { assert(pu as int == pg); assert((pu as int) < np as int); }
    let p = pu as usize;
    let part = &m.parts[p];
    proof { assert(part_wf(*part)); }
    match part_find(part, h << m.lp, k) {
        Some(j) => Some((p, j)),
        None => None,
    }
}

/// Whether key `k` may have a slot in a hashed map: it lies in the window or its filter bit is set (when not, it
/// has none).
#[verifier::spinoff_prover]
pub fn filter_pass(m: &SlotMap, k: i64) -> (r: bool)
    requires map_wf(*m), !m.dense, !m.ranked,
    ensures !r ==> slot_of(*m, k) is None,
    no_unwind
{
    // (no test without a window: the sign tests of `key_offset` mispredict on keys of random sign)
    if m.nd > 0 && key_offset(k, m.base, m.nd).is_some() {
        return true;
    }
    let h = hash_key(k);
    let ghost pg = part_of(h, m.lp);
    proof {
        lemma_shr_bound(h, m.lp);
        assert(0 <= pg < (*m.parts)@.len());
    }
    let np = m.parts.len();
    let pu = h >> (64 - m.lp);
    proof { assert(pu as int == pg); assert((pu as int) < np as int); }
    let part = &m.parts[pu as usize];
    proof { assert(part_wf(*part)); }
    filter_has(part, h << m.lp)
}

/// The part starts do not decrease, and part `p`'s slots end at or before the start of every later part.
pub proof fn lemma_starts(m: SlotMap, p: int)
    requires map_wf(m), !m.dense, !m.ranked, 0 <= p < pow2n(m.lp),
    ensures
        (*m.starts)@[p] + (*m.parts)@[p].keys@.len() == (*m.starts)@[p + 1] <= m.nslots,
        forall|q: int| p < q <= pow2n(m.lp) ==> (*m.starts)@[p + 1] <= #[trigger] (*m.starts)@[q],
    decreases pow2n(m.lp) - p,
{
    assert(part_wf((*m.parts)@[p]));
    if p + 1 < pow2n(m.lp) {
        lemma_starts(m, p + 1);
    }
}

/// The window's slots lie below every part's start.
pub proof fn lemma_window_below(m: SlotMap, p: int)
    requires map_wf(m), !m.dense, !m.ranked, 0 <= p <= pow2n(m.lp),
    ensures m.nd <= (*m.starts)@[p],
{
    vstd::arithmetic::power2::lemma_pow2_pos(m.lp as nat);
    lemma_starts(m, 0);
    if p > 0 {
        assert((*m.starts)@[1] <= (*m.starts)@[p]);
    }
}

/// Every slot is below `nslots`, and a slot belongs to one key.
pub proof fn lemma_slot_key(m: SlotMap, k1: i64, k2: i64)
    requires map_wf(m),
    ensures
        slot_of(m, k1) matches Some(s) ==> 0 <= s < m.nslots,
        slot_of(m, k1) matches Some(s) ==> (slot_of(m, k2) == Some(s) ==> k1 == k2),
{
    if m.ranked {
        let (d1, d2) = (k1 as int - m.base as int, k2 as int - m.base as int);
        if set_at((*m.fw)@, d1) {
            lemma_rank_order((*m.fw)@, (*m.fr)@, m.nslots as int, d1, d2);
            if set_at((*m.fw)@, d2) {
                lemma_rank_order((*m.fw)@, (*m.fr)@, m.nslots as int, d2, d1);
            }
        }
    } else if !m.dense {
        lemma_window_below(m, pow2n(m.lp));
        let (h1, h2) = (khash(k1), khash(k2));
        let (p1, p2) = (part_of(h1, m.lp), part_of(h2, m.lp));
        lemma_shr_bound(h1, m.lp);
        lemma_shr_bound(h2, m.lp);
        let (t1, t2) = ((*m.parts)@[p1], (*m.parts)@[p2]);
        assert(part_wf(t1) && part_wf(t2));
        lemma_find_in(t1, h1 << m.lp, k1);
        lemma_find_in(t2, h2 << m.lp, k2);
        lemma_starts(m, p1);
        lemma_starts(m, p2);
        lemma_window_below(m, p1);
        lemma_window_below(m, p2);
        if let Some(j1) = find_in(t1, h1 << m.lp, k1) {
            if let Some(j2) = find_in(t2, h2 << m.lp, k2) {
                if p1 < p2 {
                    assert((*m.starts)@[p1 + 1] <= (*m.starts)@[p2]);
                } else if p2 < p1 {
                    assert((*m.starts)@[p2 + 1] <= (*m.starts)@[p1]);
                }
            }
        }
    }
}

// ------------------------------------------------------------------------------------------ the hashed map's build

/// One task of the key lists: the candidate keys of a customer range outside the window `base..base + nd`, split by
/// hash part.
pub struct ListTask {
    pub keys: &'static [i64],
    pub codes: Arc<Vec<Vec<u8>>>,
    pub t: usize,
    pub bal: &'static [i128],
    pub clo: usize,
    pub chi: usize,
    pub thr: i128,
    pub lp: u64,
    pub base: i64,
    pub nd: u64,
}

impl WorkerTask for ListTask {
    type Output = Vec<Vec<i64>>;

    open spec fn pre(&self) -> bool {
        &&& 1 <= self.lp <= 16
        &&& self.clo <= self.chi <= self.keys@.len()
        &&& self.chi <= self.bal@.len()
        &&& self.t < (*self.codes)@.len()
        &&& (*self.codes)@[self.t as int]@.len() == self.chi - self.clo
    }

    open spec fn post(&self, out: Vec<Vec<i64>>) -> bool {
        out@.len() == pow2n(self.lp)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.clo as u64, self.chi as u64)
    }

    fn run(self) -> (out: Vec<Vec<i64>>) {
        let np = pow2_exec(self.lp);
        let mut out: Vec<Vec<i64>> = Vec::with_capacity(np);
        let mut p: usize = 0;
        while p < np
            invariant p <= np, out@.len() == p,
            decreases np - p,
        {
            out.push(Vec::new());
            p = p + 1;
        }
        let codes = &self.codes[self.t];
        let mut i = self.clo;
        while i < self.chi
            invariant
                self.clo <= i <= self.chi, out@.len() == np, np as int == pow2n(self.lp), self.pre(),
                codes@ == (*self.codes)@[self.t as int]@,
            decreases self.chi - i,
        {
            if codes[i - self.clo] < 7 && self.bal[i] > self.thr {
                let k = self.keys[i];
                if self.nd == 0 || key_offset(k, self.base, self.nd).is_none() {
                    let h = hash_key(k);
                    proof { lemma_shr_bound(h, self.lp); }
                    let p = (h >> (64 - self.lp)) as usize;
                    out[p].push(k);
                }
            }
            i = i + 1;
        }
        out
    }
}

/// One task of the table build: part `p` from every key list.
pub struct PartTask {
    pub lists: Arc<Vec<Vec<Vec<i64>>>>,
    pub p: usize,
    pub lp: u64,
}

/// Filter bits per key of a part.
pub const FILTER_BITS: u64 = 8;

impl WorkerTask for PartTask {
    type Output = KeyPart;

    open spec fn pre(&self) -> bool {
        &&& self.lp < 64
        &&& self.p < 0x1_0000
        &&& forall|i: int| 0 <= i < (*self.lists)@.len() ==> self.p < (#[trigger] (*self.lists)@[i])@.len()
    }

    open spec fn post(&self, out: KeyPart) -> bool {
        part_wf(out)
    }

    fn declared_rows(&self) -> (u64, u64) {
        let q = self.p as u64;
        (q, if q < u64::MAX { q + 1 } else { q })
    }

    fn run(self) -> (out: KeyPart) {
        build_part(&*self.lists, self.p, self.lp, FILTER_BITS)
    }
}

} // verus!
