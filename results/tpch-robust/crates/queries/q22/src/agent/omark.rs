//! The orders side of the anti-join.
//! - `MarkTask`, one per orders range `[olo, ohi)`: a private bit set of the slots `0..nslots` that marks exactly
//!   the slots of the keys of its rows (`slots_marked`). A dense map with `chunk > 0` marks chunk by chunk grouped
//!   by slot slice (`common::slice_marks`, used by the serial path); otherwise row by row.
//! - `MergeTask`, one per word range `[w0, w1)` of the bit sets: the OR of every task's words there (`merged_ok`).
//!   The merged words form parts of `wpp` words (the last one shorter): word `w` is word `w % wpp` of part
//!   `w / wpp` (`parts_ok`, read by `test_merged`).
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::WorkerTask;
use crate::agent::common::bitset::*;
use crate::agent::common::slice_marks::*;
use crate::agent::slots::*;
use crate::agent::common::keytab::*;

verus! {

/// Words of a bit set of `n` slots.
pub open spec fn nwords(n: int) -> int { n / 64 + 1 }

/// Some row of `keys[lo..hi)` has a key with slot `s`.
pub open spec fn slot_in(m: SlotMap, keys: Seq<i64>, s: int, lo: int, hi: int) -> bool {
    exists|j: int| lo <= j < hi && slot_of(m, #[trigger] keys[j]) == Some(s)
}

/// The bit set marks exactly the slots of the keys of `keys[lo..hi)`.
pub open spec fn slots_marked(bits: Seq<u64>, m: SlotMap, keys: Seq<i64>, lo: int, hi: int) -> bool {
    &&& bits.len() == nwords(m.nslots as int)
    &&& forall|s: int| 0 <= s < m.nslots ==> (#[trigger] bit_at(bits, s) == slot_in(m, keys, s, lo, hi))
}

/// Every slot lies in a bit set of `nwords(n)` words.
pub proof fn lemma_slots_in_bits(bits: Seq<u64>, n: int)
    requires bits.len() == nwords(n), n >= 0,
    ensures forall|s: int| 0 <= s < n ==> in_bits(bits, s),
{
    assert forall|s: int| 0 <= s < n implies in_bits(bits, s) by {
        vstd::arithmetic::div_mod::lemma_div_is_ordered(s, n, 64);
    }
}

/// A zero bit set has no bit.
pub proof fn lemma_zero_bits(words: Seq<u64>)
    requires forall|w: int| 0 <= w < words.len() ==> #[trigger] words[w] == 0u64,
    ensures forall|k: int| 0 <= k && k / 64 < words.len() ==> !(#[trigger] bit_at(words, k)),
{
    assert forall|k: int| 0 <= k && k / 64 < words.len() implies !(#[trigger] bit_at(words, k)) by {
        let s = (k % 64) as u64;
        assert(words[k / 64] == 0u64);
        assert((0u64 >> s) & 1u64 == 0u64) by (bit_vector);
    }
}

/// Under a dense map, the chunked marks are the slot marks.
#[verifier::spinoff_prover]
pub proof fn lemma_dense_marks(bits: Seq<u64>, m: SlotMap, keys: Seq<i64>, lo: int, hi: int)
    requires m.dense, !m.ranked, marks_ok(bits, keys, lo, hi, m.base as int, m.nslots as int), bits.len() == nwords(m.nslots as int),
    ensures slots_marked(bits, m, keys, lo, hi),
{
    assert forall|s: int| 0 <= s < m.nslots implies (#[trigger] bit_at(bits, s) == slot_in(m, keys, s, lo, hi)) by {
        if key_in(keys, m.base + s, lo, hi) {
            let j = choose|j: int| lo <= j < hi && #[trigger] keys[j] as int == m.base + s;
            assert(slot_of(m, keys[j]) == Some(s));
        }
        if slot_in(m, keys, s, lo, hi) {
            let j = choose|j: int| lo <= j < hi && slot_of(m, #[trigger] keys[j]) == Some(s);
            assert(keys[j] as int == m.base + s);
        }
    }
}

/// Two maps with the same fields and table views give every key the same slot.
pub open spec fn map_eq(a: SlotMap, b: SlotMap) -> bool {
    &&& a.dense == b.dense && a.ranked == b.ranked && a.base == b.base && a.nslots == b.nslots && a.nd == b.nd && a.lp == b.lp
    &&& a.nbits == b.nbits && (*a.fw)@ == (*b.fw)@ && (*a.fr)@ == (*b.fr)@ && (*a.lut)@ == (*b.lut)@
    &&& (*a.parts)@ == (*b.parts)@ && (*a.starts)@ == (*b.starts)@
}

/// A map equal to a well-formed map is well formed.
pub proof fn lemma_map_eq_wf(a: SlotMap, b: SlotMap)
    requires map_eq(a, b), map_wf(a),
    ensures map_wf(b),
{
    if !b.dense && !b.ranked {
        assert forall|p: int| 0 <= p < pow2n(b.lp) implies #[trigger] part_wf((*b.parts)@[p])
            && (*b.starts)@[p + 1] == (*b.starts)@[p] + (*b.parts)@[p].keys@.len() by {
            assert(part_wf((*a.parts)@[p]));
        }
    }
}

/// Marks under one map are marks under an equal map.
pub proof fn lemma_marked_eq(bits: Seq<u64>, a: SlotMap, b: SlotMap, keys: Seq<i64>, lo: int, hi: int)
    requires map_eq(a, b), slots_marked(bits, a, keys, lo, hi),
    ensures slots_marked(bits, b, keys, lo, hi),
{
    assert forall|k: i64| slot_of(a, k) == slot_of(b, k) by {}
    assert forall|s: int| 0 <= s < b.nslots implies (#[trigger] bit_at(bits, s) == slot_in(b, keys, s, lo, hi)) by {
        if slot_in(a, keys, s, lo, hi) {
            let j = choose|j: int| lo <= j < hi && slot_of(a, #[trigger] keys[j]) == Some(s);
            assert(slot_of(b, keys[j]) == Some(s));
        }
        if slot_in(b, keys, s, lo, hi) {
            let j = choose|j: int| lo <= j < hi && slot_of(b, #[trigger] keys[j]) == Some(s);
            assert(slot_of(a, keys[j]) == Some(s));
        }
    }
}

/// One orders-marking task.
pub struct MarkTask {
    pub keys: &'static [i64],
    pub map: SlotMap,
    pub olo: usize,
    pub ohi: usize,
    /// Chunked marking (dense maps only): slices of `2^shift` slots, `np` groups of `cap` slots, chunks of `chunk`
    /// rows; `chunk == 0` marks row by row.
    pub shift: u64,
    pub np: usize,
    pub cap: usize,
    pub chunk: usize,
}

impl WorkerTask for MarkTask {
    type Output = Vec<u64>;

    open spec fn pre(&self) -> bool {
        &&& map_wf(self.map)
        &&& self.olo <= self.ohi <= self.keys@.len()
        &&& self.shift < 64
        &&& self.np <= 0x100 && self.cap <= 0x10_0000
    }

    open spec fn post(&self, out: Vec<u64>) -> bool {
        slots_marked(out@, self.map, self.keys@, self.olo as int, self.ohi as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.olo as u64, self.ohi as u64)
    }

    fn run(self) -> (out: Vec<u64>) {
        let MarkTask { keys, map, olo, ohi, shift, np, cap, chunk } = self;
        let nw = (map.nslots / 64 + 1) as usize;
        let mut bits: Vec<u64> = vec![0u64; nw];
        proof {
            assert forall|w: int| 0 <= w < bits@.len() implies #[trigger] bits@[w] == 0u64 by {
                assert(vstd::pervasive::cloned(0u64, bits@[w]));
            }
            lemma_slots_in_bits(bits@, map.nslots as int);
        }
        if map.dense && chunk > 0 && map.nslots <= 0x1_0000_0000 {
            proof { assert(np * cap <= 0x100 * 0x10_0000) by (nonlinear_arith) requires np <= 0x100, cap <= 0x10_0000; }
            let mut buf: Vec<u32> = vec![0u32; np * cap];
            let mut fill: Vec<usize> = vec![0usize; np];
            mark_chunked(keys, olo, ohi, map.base, map.nslots, &mut bits, &mut buf, &mut fill, shift, np, cap, chunk);
            proof { lemma_dense_marks(bits@, map, keys@, olo as int, ohi as int); }
        } else if map.dense || map.ranked || map.nd > 0 {
            mark_rows(keys, &map, olo, ohi, &mut bits);
        } else {
            mark_batched(keys, &map, olo, ohi, &mut bits);
        }
        bits
    }
}

/// Marks the slots of the keys of `keys[olo..ohi)` in a zero bit set, row by row.
#[verifier::spinoff_prover]
fn mark_rows(keys: &[i64], map: &SlotMap, olo: usize, ohi: usize, bits: &mut Vec<u64>)
    requires
        map_wf(*map), olo <= ohi <= keys@.len(),
        old(bits)@.len() == nwords(map.nslots as int),
        forall|w: int| 0 <= w < old(bits)@.len() ==> #[trigger] old(bits)@[w] == 0u64,
    ensures slots_marked(final(bits)@, *map, keys@, olo as int, ohi as int),
    no_unwind
{
    proof {
        lemma_zero_bits(bits@);
        lemma_slots_in_bits(bits@, map.nslots as int);
    }
    let mut j = olo;
    while j < ohi
        invariant
            olo <= j <= ohi, ohi <= keys@.len(), map_wf(*map),
            bits@.len() == nwords(map.nslots as int),
            forall|s: int| 0 <= s < map.nslots ==> (#[trigger] bit_at(bits@, s) == slot_in(*map, keys@, s, olo as int, j as int)),
        decreases ohi - j,
    {
        let k = keys[j];
        let ghost before = bits@;
        let r = slot_lookup(map, k);
        proof {
            lemma_slot_key(*map, k, k);
            lemma_slots_in_bits(before, map.nslots as int);
        }
        if let Some(s) = r {
            test_set(bits, s);
        }
        proof {
            assert forall|s2: int| 0 <= s2 < map.nslots implies
                (#[trigger] bit_at(bits@, s2) == slot_in(*map, keys@, s2, olo as int, j + 1)) by {
                assert(in_bits(before, s2));
                if slot_of(*map, keys@[j as int]) == Some(s2) {
                    assert(slot_in(*map, keys@, s2, olo as int, j + 1));
                } else {
                    assert(bit_at(bits@, s2) == bit_at(before, s2));
                    if slot_in(*map, keys@, s2, olo as int, j + 1) {
                        let jj = choose|jj: int| olo <= jj < j + 1 && slot_of(*map, #[trigger] keys@[jj]) == Some(s2);
                        assert(jj < j);
                    }
                }
            }
        }
        j = j + 1;
    }
}

/// Some of the first `n` keys of `pk` has slot `s`.
pub open spec fn pending_slot(m: SlotMap, pk: Seq<i64>, n: int, s: int) -> bool {
    exists|x: int| 0 <= x < n && slot_of(m, #[trigger] pk[x]) == Some(s)
}

/// One key of the batch collected: written at position `n0`, kept (`n = n0 + 1`) when it passed the filter.
#[verifier::spinoff_prover]
proof fn lemma_collect_step(m: SlotMap, before: Seq<i64>, after: Seq<i64>, keys: Seq<i64>, j: int, i: int, n0: int,
    n: int, pass: bool)
    requires
        0 <= n0 < before.len(), j <= i < keys.len(), after == before.update(n0, keys[i]),
        n == if pass { n0 + 1 } else { n0 },
        !pass ==> slot_of(m, keys[i]) is None,
        forall|s: int| #[trigger] pending_slot(m, before, n0, s) == slot_in(m, keys, s, j, i),
    ensures forall|s: int| #[trigger] pending_slot(m, after, n, s) == slot_in(m, keys, s, j, i + 1),
{
    hide(slot_of);
    assert forall|s: int| #[trigger] pending_slot(m, after, n, s) == slot_in(m, keys, s, j, i + 1) by {
        if pending_slot(m, after, n, s) {
            let x = choose|x: int| 0 <= x < n && slot_of(m, #[trigger] after[x]) == Some(s);
            if x < n0 {
                assert(after[x] == before[x]);
                assert(pending_slot(m, before, n0, s));
                let jj = choose|jj: int| j <= jj < i && slot_of(m, #[trigger] keys[jj]) == Some(s);
                assert(slot_in(m, keys, s, j, i + 1));
            } else {
                assert(slot_of(m, keys[i]) == Some(s));
                assert(slot_in(m, keys, s, j, i + 1));
            }
        }
        if slot_in(m, keys, s, j, i + 1) {
            let jj = choose|jj: int| j <= jj < i + 1 && slot_of(m, #[trigger] keys[jj]) == Some(s);
            if jj < i {
                assert(slot_in(m, keys, s, j, i));
                assert(pending_slot(m, before, n0, s));
                let x = choose|x: int| 0 <= x < n0 && slot_of(m, #[trigger] before[x]) == Some(s);
                assert(after[x] == before[x]);
                assert(pending_slot(m, after, n, s));
            } else {
                assert(pass);
                assert(after[n0] == keys[i]);
                assert(pending_slot(m, after, n, s));
            }
        }
    }
}

/// Keys per batch of the batched marking.
pub const BATCH: usize = 1024;

/// Marks the slots of the keys of `keys[olo..ohi)` under a hashed map in a zero bit set, batch by batch: first the
/// keys whose filter bit is set are collected without a branch per key, then their slots are looked up. The
/// filter probes of a batch are independent, so the processor overlaps their cache misses.
#[verifier::spinoff_prover]
fn mark_batched(keys: &[i64], map: &SlotMap, olo: usize, ohi: usize, bits: &mut Vec<u64>)
    requires
        map_wf(*map), !map.dense, !map.ranked, olo <= ohi <= keys@.len(),
        old(bits)@.len() == nwords(map.nslots as int),
        forall|w: int| 0 <= w < old(bits)@.len() ==> #[trigger] old(bits)@[w] == 0u64,
    ensures slots_marked(final(bits)@, *map, keys@, olo as int, ohi as int),
{
    proof {
        lemma_zero_bits(bits@);
        lemma_slots_in_bits(bits@, map.nslots as int);
    }
    let mut pk: Vec<i64> = vec![0i64; BATCH];
    let mut j = olo;
    while j < ohi
        invariant
            olo <= j <= ohi, ohi <= keys@.len(), map_wf(*map), !map.dense, !map.ranked, pk@.len() == BATCH,
            bits@.len() == nwords(map.nslots as int),
            forall|s: int| 0 <= s < map.nslots ==> (#[trigger] bit_at(bits@, s) == slot_in(*map, keys@, s, olo as int, j as int)),
        decreases ohi - j,
    {
        let e = if ohi - j > BATCH { j + BATCH } else { ohi };
        // the keys of the batch that pass the filter
        let mut n: usize = 0;
        let mut i = j;
        while i < e
            invariant
                j <= i <= e, e <= ohi, ohi <= keys@.len(), e - j <= BATCH, n <= i - j, pk@.len() == BATCH,
                map_wf(*map), !map.dense, !map.ranked,
                forall|s: int| #[trigger] pending_slot(*map, pk@, n as int, s) == slot_in(*map, keys@, s, j as int, i as int),
            decreases e - i,
        {
            let k = keys[i];
            let pass = filter_pass(map, k);
            let ghost before = pk@;
            pk.set(n, k);
            let ghost n0 = n;
            if pass {
                n = n + 1;
            }
            proof { lemma_collect_step(*map, before, pk@, keys@, j as int, i as int, n0 as int, n as int, pass); }
            i = i + 1;
        }
        // their slots
        let ghost bits0 = bits@;
        let mut x: usize = 0;
        while x < n
            invariant
                x <= n, n <= pk@.len(), map_wf(*map), bits@.len() == nwords(map.nslots as int),
                forall|s: int| 0 <= s < map.nslots ==> (#[trigger] bit_at(bits@, s) == (bit_at(bits0, s) || pending_slot(*map, pk@, x as int, s))),
            decreases n - x,
        {
            let k = pk[x];
            let ghost before = bits@;
            let r = slot_lookup(map, k);
            proof {
                lemma_slot_key(*map, k, k);
                lemma_slots_in_bits(before, map.nslots as int);
            }
            if let Some(s) = r {
                test_set(bits, s);
            }
            proof {
                assert forall|s2: int| 0 <= s2 < map.nslots implies
                    (#[trigger] bit_at(bits@, s2) == (bit_at(bits0, s2) || pending_slot(*map, pk@, x + 1, s2))) by {
                    assert(in_bits(before, s2));
                    if slot_of(*map, pk@[x as int]) == Some(s2) {
                        assert(pending_slot(*map, pk@, x + 1, s2));
                    } else {
                        assert(bit_at(bits@, s2) == bit_at(before, s2));
                        if pending_slot(*map, pk@, x + 1, s2) {
                            let y = choose|y: int| 0 <= y < x + 1 && slot_of(*map, #[trigger] pk@[y]) == Some(s2);
                            assert(y < x);
                        }
                    }
                }
            }
            x = x + 1;
        }
        proof {
            assert forall|s: int| 0 <= s < map.nslots implies (#[trigger] bit_at(bits@, s) == slot_in(*map, keys@, s, olo as int, e as int)) by {
                assert(pending_slot(*map, pk@, n as int, s) == slot_in(*map, keys@, s, j as int, e as int));
                if slot_in(*map, keys@, s, olo as int, e as int) {
                    let jj = choose|jj: int| olo <= jj < e && slot_of(*map, #[trigger] keys@[jj]) == Some(s);
                    if jj < j { assert(slot_in(*map, keys@, s, olo as int, j as int)); }
                    else { assert(slot_in(*map, keys@, s, j as int, e as int)); }
                }
                if slot_in(*map, keys@, s, j as int, e as int) {
                    let jj = choose|jj: int| j <= jj < e && slot_of(*map, #[trigger] keys@[jj]) == Some(s);
                    assert(slot_in(*map, keys@, s, olo as int, e as int));
                }
                if slot_in(*map, keys@, s, olo as int, j as int) {
                    let jj = choose|jj: int| olo <= jj < j && slot_of(*map, #[trigger] keys@[jj]) == Some(s);
                    assert(slot_in(*map, keys@, s, olo as int, e as int));
                }
            }
        }
        j = e;
    }
}

/// One merge task: the OR of every bit set over the words `[w0, w1)`.
pub struct MergeTask {
    pub sets: Arc<Vec<Vec<u64>>>,
    pub nw: usize,
    pub w0: usize,
    pub w1: usize,
}

/// Bit `b` of a word.
pub open spec fn wbit(x: u64, b: int) -> bool { (x >> (b as u64)) & 1u64 == 1u64 }

/// Some of the first `s_hi` bit sets has bit `b` of word `w`.
pub open spec fn any_word(sets: Seq<Vec<u64>>, s_hi: int, w: int, b: int) -> bool {
    exists|s: int| 0 <= s < s_hi && #[trigger] wbit(sets[s]@[w], b)
}

/// Word `w - w0` holds the OR of word `w` of the first `s_hi` sets.
pub open spec fn merged_ok(merged: Seq<u64>, sets: Seq<Vec<u64>>, s_hi: int, w0: int, w1: int) -> bool {
    &&& merged.len() == w1 - w0
    &&& forall|w: int, b: int| w0 <= w < w1 && 0 <= b < 64 ==> (#[trigger] wbit(merged[w - w0], b) == any_word(sets, s_hi, w, b))
}

/// Bits of an OR.
pub proof fn lemma_or_bit(x: u64, y: u64, b: int)
    requires 0 <= b < 64,
    ensures wbit(x | y, b) == (wbit(x, b) || wbit(y, b)),
{
    let s = b as u64;
    assert((((x | y) >> s) & 1u64 == 1u64) == (((x >> s) & 1u64 == 1u64) || ((y >> s) & 1u64 == 1u64))) by (bit_vector)
        requires s < 64;
}

/// ORs word `w` of every set into the zero window `merged` (words `[w0, w1)`).
#[verifier::spinoff_prover]
fn merge_window(sets: &Vec<Vec<u64>>, nw: usize, w0: usize, w1: usize, merged: &mut Vec<u64>)
    requires
        w0 <= w1 <= nw,
        forall|s: int| 0 <= s < sets@.len() ==> (#[trigger] sets@[s])@.len() == nw,
        old(merged)@.len() == w1 - w0,
        forall|w: int| 0 <= w < old(merged)@.len() ==> #[trigger] old(merged)@[w] == 0u64,
    ensures merged_ok(final(merged)@, sets@, sets@.len() as int, w0 as int, w1 as int),
    no_unwind
{
    proof {
        assert forall|w: int, b: int| w0 <= w < w1 && 0 <= b < 64 implies
            (#[trigger] wbit(merged@[w - w0], b) == any_word(sets@, 0, w, b)) by {
            let bb = b as u64;
            assert(merged@[w - w0] == 0u64);
            assert((0u64 >> bb) & 1u64 == 0u64) by (bit_vector);
        }
    }
    let nsets = sets.len();
    let mut s: usize = 0;
    while s < nsets
        invariant
            s <= nsets, nsets == sets@.len(), w0 <= w1 <= nw,
            forall|s2: int| 0 <= s2 < nsets ==> (#[trigger] sets@[s2])@.len() == nw,
            merged_ok(merged@, sets@, s as int, w0 as int, w1 as int),
        decreases nsets - s,
    {
        let set = &sets[s];
        let mut w = w0;
        while w < w1
            invariant
                w0 <= w <= w1, w1 <= nw, s < nsets, nsets == sets@.len(), set@ == sets@[s as int]@, set@.len() == nw,
                merged@.len() == w1 - w0,
                forall|w2: int, b: int| w0 <= w2 < w && 0 <= b < 64 ==> (#[trigger] wbit(merged@[w2 - w0], b) == any_word(sets@, s + 1, w2, b)),
                forall|w2: int, b: int| w <= w2 < w1 && 0 <= b < 64 ==> (#[trigger] wbit(merged@[w2 - w0], b) == any_word(sets@, s as int, w2, b)),
            decreases w1 - w,
        {
            let ghost before = merged@;
            let x = merged[w - w0] | set[w];
            merged[w - w0] = x;
            proof {
                assert forall|w2: int, b: int| w0 <= w2 < w + 1 && 0 <= b < 64 implies
                    (#[trigger] wbit(merged@[w2 - w0], b) == any_word(sets@, s + 1, w2, b)) by {
                    if w2 == w {
                        lemma_or_bit(before[w - w0], set@[w as int], b);
                        assert(wbit(before[w - w0], b) == any_word(sets@, s as int, w2, b));
                        if any_word(sets@, s + 1, w2, b) && !wbit(set@[w as int], b) {
                            let s3 = choose|s3: int| 0 <= s3 < s + 1 && #[trigger] wbit(sets@[s3]@[w2], b);
                            assert(s3 < s);
                        }
                        if wbit(set@[w as int], b) {
                            assert(wbit(sets@[s as int]@[w2], b));
                        }
                    } else {
                        assert(merged@[w2 - w0] == before[w2 - w0]);
                    }
                }
                assert forall|w2: int, b: int| w + 1 <= w2 < w1 && 0 <= b < 64 implies
                    (#[trigger] wbit(merged@[w2 - w0], b) == any_word(sets@, s as int, w2, b)) by {
                    assert(merged@[w2 - w0] == before[w2 - w0]);
                }
            }
            w = w + 1;
        }
        s = s + 1;
    }
}

impl WorkerTask for MergeTask {
    type Output = Vec<u64>;

    open spec fn pre(&self) -> bool {
        &&& self.w0 <= self.w1 <= self.nw
        &&& forall|s: int| 0 <= s < (*self.sets)@.len() ==> (#[trigger] (*self.sets)@[s])@.len() == self.nw
    }

    open spec fn post(&self, out: Vec<u64>) -> bool {
        merged_ok(out@, (*self.sets)@, (*self.sets)@.len() as int, self.w0 as int, self.w1 as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.w0 as u64, self.w1 as u64)
    }

    fn run(self) -> (out: Vec<u64>) {
        let mut merged: Vec<u64> = vec![0u64; self.w1 - self.w0];
        proof {
            assert forall|w: int| 0 <= w < merged@.len() implies #[trigger] merged@[w] == 0u64 by {
                assert(vstd::pervasive::cloned(0u64, merged@[w]));
            }
        }
        merge_window(&*self.sets, self.nw, self.w0, self.w1, &mut merged);
        merged
    }
}

/// The merged parts: word `w < nw` is word `w % wpp` of part `w / wpp`, holding the OR of word `w` of every set.
pub open spec fn parts_ok(parts: Seq<Vec<u64>>, wpp: int, nw: int, sets: Seq<Vec<u64>>) -> bool {
    &&& wpp >= 1
    &&& forall|w: int| 0 <= w < nw ==> #[trigger] (w / wpp) < parts.len() && w % wpp < parts[w / wpp]@.len()
    &&& forall|w: int, b: int| 0 <= w < nw && 0 <= b < 64 ==>
            (#[trigger] wbit(parts[w / wpp]@[w % wpp], b) == any_word(sets, sets.len() as int, w, b))
}

/// Bit `s` of the merged parts (`s / 64 < nw`; `wpp == 2^lw`).
#[verifier::spinoff_prover]
pub fn test_merged(parts: &Vec<Vec<u64>>, lw: u64, wpp: usize, s: u64, Ghost(nw): Ghost<int>,
    Ghost(sets): Ghost<Seq<Vec<u64>>>) -> (r: bool)
    requires parts_ok(parts@, wpp as int, nw, sets), (s as int) / 64 < nw, nw <= usize::MAX, lw < 64,
        wpp as int == pow2n(lw),
    ensures r == any_word(sets, sets.len() as int, s as int / 64, s as int % 64),
    no_unwind
{
    let w = s >> 6;
    proof {
        vstd::bits::lemma_u64_shr_is_div(s, 6);
        vstd::arithmetic::power2::lemma2_to64();
        assert(w as int == s as int / 64);
    }
    let q = w >> lw;
    proof {
        vstd::bits::lemma_u64_shr_is_div(w, lw);
        assert(q as int == w as int / wpp as int);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(w as int, wpp as int);
        vstd::arithmetic::div_mod::lemma_mod_bound(w as int, wpp as int);
        assert(q as int * wpp as int == wpp as int * q as int) by (nonlinear_arith);
        assert(q as int * wpp as int <= w as int);
    }
    let i = w - q * (wpp as u64);
    proof { assert(i as int == w as int % wpp as int); }
    let part = &parts[q as usize];
    let x = part[i as usize];
    let b = s & 63;
    proof {
        assert(b == s % 64) by (bit_vector) requires b == s & 63u64;
        assert(wbit(parts@[w as int / wpp as int]@[w as int % wpp as int], b as int) == any_word(sets, sets.len() as int, w as int, b as int));
    }
    (x >> b) & 1u64 == 1u64
}

} // verus!
