//! The slots of the counting path: which slot a customer key (`o_custkey`, `c_custkey`) counts for (`slot_of`).
//! - `Dense { base }`: slot `key - base`, when the customer keys span a range `base .. base + nr` at most a small
//!   multiple of the row counts (found from the data, phase 0);
//! - `Hash { tabs, pmask }`: any keys; slot `i` is the customer row holding the key, found in an open-addressing
//!   table with linear probing (`find_from`). The keys are split over `pmask + 1` tables by bits 32.. of a mixed
//!   hash (`mix`); one task builds each table (`BuildTask`, at most half full), so the build runs in parallel and
//!   each table stays small. A key that no customer holds has no slot (-1). Within a table a key's probe starts at
//!   `hmix(seed, key)`: seed 0 (the table's own `mix`) unless an insertion passed `MAX_PROBE` entries or all
//!   insertions passed more than `4 m + 4096` (keys chosen against the mix), when the table is built again with a
//!   seed folded from its keys (`build_seeded`), at most twice; a table that fails three times makes the counting
//!   path give up, and the serial general path answers.
//! Facts: every customer row's key finds its row (`hash_keys_ok`), and a found slot holds that key (`tab_valid`).
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS, WorkerTask};
use crate::agent::common::tasks::run_all;
use crate::agent::common::zeroed::*;

verus! {

/// The value of an empty table entry (row indices are below it).
pub const EMPTY: u32 = 0xffff_ffff;

/// A bijective mix of all 64 bits.
pub open spec fn mixu(x0: u64) -> u64 {
    let x1 = x0 ^ (x0 >> 32u64);
    let x2 = x1.wrapping_mul(0xd6e8_feb8_6659_fd93u64);
    let x3 = x2 ^ (x2 >> 32u64);
    let x4 = x3.wrapping_mul(0xd6e8_feb8_6659_fd93u64);
    x4 ^ (x4 >> 32u64)
}

#[inline(always)]
pub fn mixu_exec(x0: u64) -> (r: u64)
    ensures r == mixu(x0),
    no_unwind
{
    let x1 = x0 ^ (x0 >> 32u64);
    let x2 = x1.wrapping_mul(0xd6e8_feb8_6659_fd93u64);
    let x3 = x2 ^ (x2 >> 32u64);
    let x4 = x3.wrapping_mul(0xd6e8_feb8_6659_fd93u64);
    x4 ^ (x4 >> 32u64)
}

/// The hash of a key (a mix of all its bits): it picks the key's table.
pub open spec fn mix(k: i64) -> u64 {
    mixu(k as u64)
}

#[inline(always)]
pub fn mix_exec(k: i64) -> (r: u64)
    ensures r == mix(k),
    no_unwind
{
    mixu_exec(k as u64)
}

/// The hash of a key in a table of seed `s`: it picks the key's first entry. Seed 0 is `mix`.
pub open spec fn hmix(s: u64, k: i64) -> u64 {
    mixu((k as u64) ^ s)
}

pub proof fn lemma_hmix0(k: i64)
    ensures hmix(0, k) == mix(k),
{
    let x = k as u64;
    assert(x ^ 0u64 == x) by (bit_vector);
}

/// The table of a key.
pub open spec fn kpart(pmask: u64, k: i64) -> int {
    ((mix(k) >> 32u64) & pmask) as int
}

pub proof fn lemma_and_le(x: u64, m: u64)
    ensures x & m <= m,
{
    assert(x & m <= m) by (bit_vector);
}

/// One table: entries `(key, row)`, `EMPTY` rows are free; a key's probe starts at `hmix(seed, key) & mask`.
pub struct KeyTab {
    pub ents: Vec<(i64, u32)>,
    pub mask: u64,
    pub seed: u64,
    pub ok: bool,
}

/// The next entry of a probe (wrapping around).
pub open spec fn nxt(s: int, n: int) -> int {
    if s + 1 < n { s + 1 } else { 0 }
}

/// The row of key `k`, probing from entry `s` for at most `f` entries; -1 at a free entry.
pub open spec fn find_from(e: Seq<(i64, u32)>, k: i64, s: int, f: nat) -> int
    decreases f,
{
    if f == 0 || s < 0 || s >= e.len() {
        -1
    } else if e[s].1 == EMPTY {
        -1
    } else if e[s].0 == k {
        e[s].1 as int
    } else {
        find_from(e, k, nxt(s, e.len() as int), (f - 1) as nat)
    }
}

/// The row of key `k` in the entries `e` with mask `mask`.
pub open spec fn tfind(e: Seq<(i64, u32)>, mask: u64, seed: u64, k: i64) -> int {
    find_from(e, k, (hmix(seed, k) & mask) as int, e.len() as nat)
}

pub open spec fn tab_wf(t: KeyTab) -> bool {
    t.ents@.len() == t.mask as int + 1
}

/// Every used entry holds a customer row and that row's key.
pub open spec fn tab_valid(e: Seq<(i64, u32)>, cck: Seq<i64>) -> bool {
    forall|s: int| 0 <= s < e.len() && (#[trigger] e[s]).1 != EMPTY ==> (e[s].1 as int) < cck.len() && cck[e[s].1 as int] == e[s].0
}

/// The key map of the counting path.
pub enum Slots {
    Dense { base: i64 },
    Hash { tabs: Arc<Vec<KeyTab>>, pmask: u64 },
}

/// The slot of key `k` (a slot is used when it lies in `0 .. nr`).
pub open spec fn slot_of(sm: Slots, k: i64) -> int {
    match sm {
        Slots::Dense { base } => k as int - base as int,
        Slots::Hash { tabs, pmask } => tfind(tabs@[kpart(pmask, k)].ents@, tabs@[kpart(pmask, k)].mask, tabs@[kpart(pmask, k)].seed, k),
    }
}

/// The map is usable for `nr` slots.
pub open spec fn slots_wf(sm: Slots, nr: int) -> bool {
    match sm {
        Slots::Dense { base } => base as int + nr <= i64::MAX as int + 1,
        Slots::Hash { tabs, pmask } => tabs@.len() == pmask as int + 1
            && forall|p: int| 0 <= p < tabs@.len() ==> #[trigger] tab_wf(tabs@[p]),
    }
}

/// A hash map of the customer keys `cck`: every row's key finds the row, a found row holds the key.
pub open spec fn hash_keys_ok(sm: Slots, cck: Seq<i64>) -> bool {
    &&& sm is Hash
    &&& forall|i: int| 0 <= i < cck.len() ==> #[trigger] slot_of(sm, cck[i]) == i
    &&& forall|k: i64| #[trigger] slot_of(sm, k) >= 0 ==> slot_of(sm, k) < cck.len() && cck[slot_of(sm, k)] == k
}

/// A copy of the map (the tables are shared).
pub fn clone_slots(sm: &Slots) -> (r: Slots)
    ensures r == *sm,
{
    match sm {
        Slots::Dense { base } => Slots::Dense { base: *base },
        Slots::Hash { tabs, pmask } => Slots::Hash { tabs: tabs.clone(), pmask: *pmask },
    }
}

/// The hash that picks the first entry of key `k` (hash `h`) in table `t`: `h` itself for seed 0.
#[inline(always)]
pub fn start_hash(t: &KeyTab, k: i64, h: u64) -> (r: u64)
    requires h == mix(k),
    ensures r == hmix(t.seed, k),
    no_unwind
{
    if t.seed == 0 {
        proof { lemma_hmix0(k); }
        h
    } else {
        mixu_exec((k as u64) ^ t.seed)
    }
}

/// The row of key `k` (hash `h`) in table `t`, `EMPTY` when absent.
#[inline(always)]
pub fn find_exec(t: &KeyTab, k: i64, h: u64) -> (r: u32)
    requires tab_wf(*t), h == mix(k),
    ensures
        r == EMPTY ==> tfind(t.ents@, t.mask, t.seed, k) == -1,
        r != EMPTY ==> tfind(t.ents@, t.mask, t.seed, k) == r as int,
    no_unwind
{
    let n = t.ents.len();
    let h2 = start_hash(t, k, h);
    proof { lemma_and_le(h2, t.mask); }
    let mut s = (h2 & t.mask) as usize;
    let mut f = n;
    while f > 0
        invariant
            tab_wf(*t), n == t.ents@.len(), s < n, f <= n,
            tfind(t.ents@, t.mask, t.seed, k) == find_from(t.ents@, k, s as int, f as nat),
        decreases f,
    {
        let e = t.ents[s];
        if e.1 == EMPTY {
            return EMPTY;
        }
        if e.0 == k {
            return e.1;
        }
        s = if s + 1 < n { s + 1 } else { 0 };
        f = f - 1;
    }
    EMPTY
}

/// The slot of key `k` when it lies below `nr`, else a value at or above `nr`.
#[inline(always)]
pub fn slot_exec(sm: &Slots, nr: usize, k: i64) -> (r: u64)
    requires slots_wf(*sm, nr as int), 1 <= nr <= u32::MAX,
    ensures
        (r as int) < nr ==> slot_of(*sm, k) == r as int,
        (r as int) >= nr ==> !(0 <= slot_of(*sm, k) < nr),
    no_unwind
{
    match sm {
        Slots::Dense { base } => {
            let hi_key: i64 = *base + (nr - 1) as i64;
            if *base <= k && k <= hi_key {
                proof { assert(slot_of(*sm, k) == k - *base); }
                (k - *base) as u64
            } else {
                proof { assert(slot_of(*sm, k) == k - *base); }
                u64::MAX
            }
        },
        Slots::Hash { tabs, pmask } => {
            let h = mix_exec(k);
            let tv: &Vec<KeyTab> = &*tabs;
            let ntab = tv.len();
            proof {
                lemma_and_le(h >> 32u64, *pmask);
                assert(ntab as int == *pmask as int + 1);
            }
            let p = ((h >> 32u64) & *pmask) as usize;
            proof {
                assert(p as int == kpart(*pmask, k));
                assert(tab_wf(tv@[p as int]));
            }
            let v = find_exec(&tv[p], k, h);
            if v == EMPTY { u64::MAX } else { v as u64 }
        },
    }
}

/// The value of a key whose first probe neither found it nor ended at a free entry.
pub const PENDING: u64 = 0xffff_ffff_ffff_fffe;

/// The slot of key `k` from its first probe alone (as `slot_exec`), or `PENDING`. Its one load does not wait on a
/// branch, so a block of first probes overlaps their cache misses.
#[inline(always)]
pub fn first_probe(sm: &Slots, nr: usize, k: i64) -> (r: u64)
    requires slots_wf(*sm, nr as int), 1 <= nr <= u32::MAX,
    ensures
        r != PENDING ==> ((r as int) < nr ==> slot_of(*sm, k) == r as int),
        r != PENDING ==> ((r as int) >= nr ==> !(0 <= slot_of(*sm, k) < nr)),
    no_unwind
{
    match sm {
        Slots::Dense { .. } => slot_exec(sm, nr, k),
        Slots::Hash { tabs, pmask } => {
            let h = mix_exec(k);
            let tv: &Vec<KeyTab> = &*tabs;
            let ntab = tv.len();
            proof {
                lemma_and_le(h >> 32u64, *pmask);
                assert(ntab as int == *pmask as int + 1);
            }
            let p = ((h >> 32u64) & *pmask) as usize;
            let t = &tv[p];
            let h2 = start_hash(t, k, h);
            proof {
                assert(p as int == kpart(*pmask, k));
                assert(tab_wf(*t));
                lemma_and_le(h2, t.mask);
            }
            let n = t.ents.len();
            let s = (h2 & t.mask) as usize;
            proof { assert((s as int) < n); }
            let e = t.ents[s];
            proof {
                assert(slot_of(*sm, k) == tfind(t.ents@, t.mask, t.seed, k));
                assert(tfind(t.ents@, t.mask, t.seed, k) == find_from(t.ents@, k, s as int, t.ents@.len() as nat));
                assert(e == t.ents@[s as int]);
            }
            if e.1 == EMPTY {
                proof { assert(find_from(t.ents@, k, s as int, t.ents@.len() as nat) == -1); }
                u64::MAX
            } else if e.0 == k {
                proof { assert(find_from(t.ents@, k, s as int, t.ents@.len() as nat) == e.1 as int); }
                e.1 as u64
            } else {
                PENDING
            }
        },
    }
}

// ------------------------------------------------------------------------------------------------ the build

/// The probe of `k` passes from entry `a` (fuel `f`) to entry `b` (fuel `g`) over used entries of other keys.
pub open spec fn reach(e: Seq<(i64, u32)>, k: i64, a: int, f: nat, b: int, g: nat) -> bool
    decreases f,
{
    if f == g {
        a == b
    } else if f < g {
        false
    } else {
        &&& 0 <= a < e.len() && e[a].1 != EMPTY && e[a].0 != k
        &&& reach(e, k, nxt(a, e.len() as int), (f - 1) as nat, b, g)
    }
}

proof fn lemma_reach_step(e: Seq<(i64, u32)>, k: i64, a: int, f: nat, b: int, g: nat)
    requires reach(e, k, a, f, b, g), 0 <= b < e.len(), e[b].1 != EMPTY, e[b].0 != k, g > 0,
    ensures reach(e, k, a, f, nxt(b, e.len() as int), (g - 1) as nat),
    decreases f,
{
    if f == g {
        assert(reach(e, k, nxt(a, e.len() as int), (f - 1) as nat, nxt(b, e.len() as int), (g - 1) as nat));
    } else {
        lemma_reach_step(e, k, nxt(a, e.len() as int), (f - 1) as nat, b, g);
    }
}

proof fn lemma_reach_find(e: Seq<(i64, u32)>, k: i64, a: int, f: nat, b: int, g: nat)
    requires reach(e, k, a, f, b, g),
    ensures find_from(e, k, a, f) == find_from(e, k, b, g),
    decreases f,
{
    if f != g {
        lemma_reach_find(e, k, nxt(a, e.len() as int), (f - 1) as nat, b, g);
    }
}

/// Filling a free entry keeps a probe that passes only used entries.
proof fn lemma_reach_frame(e: Seq<(i64, u32)>, k: i64, a: int, f: nat, b: int, g: nat, q: int, x: (i64, u32))
    requires reach(e, k, a, f, b, g), 0 <= q < e.len(), e[q].1 == EMPTY,
    ensures reach(e.update(q, x), k, a, f, b, g),
    decreases f,
{
    if f > g {
        lemma_reach_frame(e, k, nxt(a, e.len() as int), (f - 1) as nat, b, g, q, x);
    }
}

/// Filling a free entry keeps every found key's row.
proof fn lemma_find_frame(e: Seq<(i64, u32)>, k: i64, a: int, f: nat, q: int, x: (i64, u32))
    requires find_from(e, k, a, f) >= 0, 0 <= q < e.len(), e[q].1 == EMPTY,
    ensures find_from(e.update(q, x), k, a, f) == find_from(e, k, a, f),
    decreases f,
{
    if f > 0 && 0 <= a < e.len() && e[a].1 != EMPTY && e[a].0 != k {
        lemma_find_frame(e, k, nxt(a, e.len() as int), (f - 1) as nat, q, x);
    }
}

/// A found row of valid entries holds the key.
pub proof fn lemma_find_valid(e: Seq<(i64, u32)>, cck: Seq<i64>, k: i64, a: int, f: nat)
    requires tab_valid(e, cck), find_from(e, k, a, f) >= 0,
    ensures find_from(e, k, a, f) < cck.len(), cck[find_from(e, k, a, f)] == k,
    decreases f,
{
    if f > 0 && 0 <= a < e.len() && e[a].1 != EMPTY && e[a].0 != k {
        lemma_find_valid(e, cck, k, nxt(a, e.len() as int), (f - 1) as nat);
    }
}

/// The most entries that the insertion of one key passes (so the most that a lookup of a present key reads). Keys
/// of random hashes stay far below it (the longest probe of 2^21 keys in a half-full table is about 40 entries);
/// keys chosen against the mix pass it (or many clusters together pass the budget of `build_tab`), and the table is
/// built again with another seed (`build_seeded`).
pub const MAX_PROBE: usize = 64;

/// The first free entry on the probe of `k` from `s0`; `ents.len()` when the probe meets `k`, finds no free entry
/// or passes `MAX_PROBE` entries.
fn probe_free(ents: &Vec<(i64, u32)>, k: i64, s0: usize) -> (r: usize)
    requires s0 < ents@.len(),
    ensures
        r <= ents@.len(),
        r < ents@.len() ==> ents@[r as int].1 == EMPTY
            && exists|g: nat| 1 <= g && #[trigger] reach(ents@, k, s0 as int, ents@.len() as nat, r as int, g),
{
    let n = ents.len();
    let mut s = s0;
    let mut f = n;
    while f > 0
        invariant n == ents@.len(), s < n, f <= n, reach(ents@, k, s0 as int, n as nat, s as int, f as nat),
        decreases f,
    {
        if n - f >= MAX_PROBE {
            return n;
        }
        let e = ents[s];
        if e.1 == EMPTY {
            return s;
        }
        if e.0 == k {
            return n;
        }
        proof { lemma_reach_step(ents@, k, s0 as int, n as nat, s as int, f as nat); }
        s = if s + 1 < n { s + 1 } else { 0 };
        f = f - 1;
    }
    n
}

/// The table of partition `p`: the customer rows whose key's `kpart` is `p`.
pub struct BuildTask {
    pub cck: &'static [i64],
    pub p: u64,
    pub pmask: u64,
}

/// A built table: well formed, valid, and finding every row of its partition.
pub open spec fn built_ok(t: KeyTab, cck: Seq<i64>, pmask: u64, p: u64) -> bool {
    t.ok ==> {
        &&& tab_wf(t)
        &&& tab_valid(t.ents@, cck)
        &&& forall|i: int| 0 <= i < cck.len() && kpart(pmask, cck[i]) == p ==> #[trigger] tfind(t.ents@, t.mask, t.seed, cck[i]) == i
    }
}

fn failed_tab() -> (t: KeyTab)
    ensures !t.ok,
{
    KeyTab { ents: Vec::new(), mask: 0, seed: 0, ok: false }
}

impl WorkerTask for BuildTask {
    type Output = KeyTab;

    open spec fn pre(&self) -> bool {
        self.cck@.len() < 0x4000_0000
    }

    open spec fn post(&self, out: KeyTab) -> bool {
        built_ok(out, self.cck@, self.pmask, self.p)
    }

    fn declared_rows(&self) -> (u64, u64) {
        let p = self.p;
        (p, if p < u64::MAX { p + 1 } else { p })
    }

    fn run(self) -> (out: KeyTab) {
        let BuildTask { cck, p, pmask } = self;
        let n = cck.len();
        // the rows of the partition, in row order (`wq[i]`: the position of row `i`)
        let mut idx: Vec<u32> = Vec::new();
        let ghost mut wq: Seq<int> = Seq::empty();
        let mut i: usize = 0;
        while i < n
            invariant
                i <= n, n == cck@.len(), n < 0x4000_0000, wq.len() == i, idx@.len() <= i,
                forall|q: int| 0 <= q < idx@.len() ==> (#[trigger] idx@[q] as int) < n,
                forall|i2: int| 0 <= i2 < i && kpart(pmask, cck@[i2]) == p ==>
                    0 <= #[trigger] wq[i2] < idx@.len() && idx@[wq[i2]] == i2,
            decreases n - i,
        {
            let h = mix_exec(cck[i]);
            let ghost i0 = idx@;
            if ((h >> 32u64) & pmask) == p {
                idx.push(i as u32);
                proof { wq = wq.push(i0.len() as int); }
            } else {
                proof { wq = wq.push(-1); }
            }
            proof {
                assert forall|i2: int| 0 <= i2 < i + 1 && kpart(pmask, cck@[i2]) == p implies
                    0 <= #[trigger] wq[i2] < idx@.len() && idx@[wq[i2]] == i2 by {
                    if i2 < i { assert(idx@[wq[i2]] == i0[wq[i2]]); }
                }
            }
            i = i + 1;
        }
        let out = build_seeded(cck, &idx, 0, idx.len());
        proof {
            if out.ok {
                assert forall|i: int| 0 <= i < cck@.len() && kpart(pmask, cck@[i]) == p implies
                    #[trigger] tfind(out.ents@, out.mask, out.seed, cck@[i]) == i by {
                    assert(0 <= wq[i] < idx@.len() && idx@[wq[i]] == i);
                    assert(tfind(out.ents@, out.mask, out.seed, cck@[idx@[wq[i]] as int]) == idx@[wq[i]] as int);
                }
            }
        }
        out
    }
}

/// The table of the customer rows `idx[a..b]`: well formed and valid, and each of those rows finds itself.
fn build_tab(cck: &'static [i64], idx: &Vec<u32>, a: usize, b: usize, seed: u64) -> (out: KeyTab)
    requires
        a <= b <= idx@.len(), cck@.len() < 0x4000_0000, b - a < 0x4000_0000,
        forall|q: int| a <= q < b ==> (#[trigger] idx@[q] as int) < cck@.len(),
    ensures
        out.ok ==> tab_wf(out) && tab_valid(out.ents@, cck@)
            && forall|q: int| a <= q < b ==> #[trigger] tfind(out.ents@, out.mask, out.seed, cck@[idx@[q] as int]) == idx@[q] as int,
{
    let n = cck.len();
    // a table at most half full
    let m = b - a;
    let mut cap: usize = 1;
    while cap < 2 * m + 2
        invariant 1 <= cap <= 2 * (2 * m + 2), m < 0x4000_0000,
        decreases 4 * m + 4 - cap,
    {
        cap = cap * 2;
    }
    let mut ents: Vec<(i64, u32)> = Vec::with_capacity(cap);
    while ents.len() < cap
        invariant ents@.len() <= cap, forall|s: int| 0 <= s < ents@.len() ==> (#[trigger] ents@[s]).1 == EMPTY,
        decreases cap - ents@.len(),
    {
        ents.push((0i64, EMPTY));
    }
    let mask = (cap - 1) as u64;
    proof { assert(tab_valid(ents@, cck@)); }
    // the entries passed by all insertions (about m / 2 for random hashes): beyond the budget, clusters of keys
    // chosen against the mix (each below MAX_PROBE) would lengthen the lookups
    let budget: u64 = 4 * (m as u64) + 4096;
    let mut passed: u64 = 0;
    let mut q: usize = a;
    while q < b
        invariant
            a <= q <= b, b <= idx@.len(), ents@.len() == cap, cap >= 1, mask as int + 1 == cap, n == cck@.len(),
            n < 0x4000_0000, passed <= budget,
            forall|q2: int| a <= q2 < b ==> (#[trigger] idx@[q2] as int) < n,
            tab_valid(ents@, cck@),
            forall|q2: int| a <= q2 < q ==> #[trigger] tfind(ents@, mask, seed, cck@[idx@[q2] as int]) == idx@[q2] as int,
        decreases b - q,
    {
        let r = idx[q];
        let k = cck[r as usize];
        let h = mixu_exec((k as u64) ^ seed);
        proof { lemma_and_le(h, mask); }
        let s0 = (h & mask) as usize;
        let s = probe_free(&ents, k, s0);
        if s >= cap {
            return failed_tab();
        }
        let d = if s >= s0 { s - s0 } else { s + (cap - s0) };
        if d as u64 > budget - passed {
            return failed_tab();
        }
        passed = passed + d as u64;
        let ghost e0 = ents@;
        let ghost g = choose|g: nat| 1 <= g && #[trigger] reach(e0, k, s0 as int, cap as nat, s as int, g);
        ents.set(s, (k, r));
        proof {
            assert(ents@ == e0.update(s as int, (k, r)));
            lemma_reach_frame(e0, k, s0 as int, cap as nat, s as int, g, s as int, (k, r));
            lemma_reach_find(ents@, k, s0 as int, cap as nat, s as int, g);
            assert(tfind(ents@, mask, seed, k) == r as int);
            assert forall|q2: int| a <= q2 < q + 1 implies #[trigger] tfind(ents@, mask, seed, cck@[idx@[q2] as int]) == idx@[q2] as int by {
                if q2 < q {
                    let k2 = cck@[idx@[q2] as int];
                    assert(tfind(e0, mask, seed, k2) == idx@[q2] as int);
                    lemma_find_frame(e0, k2, (hmix(seed, k2) & mask) as int, cap as nat, s as int, (k, r));
                }
            }
            assert forall|s2: int| 0 <= s2 < ents@.len() && (#[trigger] ents@[s2]).1 != EMPTY implies
                (ents@[s2].1 as int) < cck@.len() && cck@[ents@[s2].1 as int] == ents@[s2].0 by {
                if s2 != s { assert(ents@[s2] == e0[s2]); }
            }
        }
        q = q + 1;
    }
    KeyTab { ents, mask, seed, ok: true }
}

/// A seed from every key of the rows `idx[a..b]` and the seed `prev` of the failed build: two chains of the
/// bijective mix, joined by a mix, so that no single key steers the result to a value chosen beforehand (keys
/// chosen against one seed do not know the next).
fn fold_seed(cck: &'static [i64], idx: &Vec<u32>, a: usize, b: usize, prev: u64) -> (r: u64)
    requires
        a <= b <= idx@.len(),
        forall|q: int| a <= q < b ==> (#[trigger] idx@[q] as int) < cck@.len(),
{
    let mut x: u64 = prev ^ 0x9e37_79b9_7f4a_7c15u64;
    let mut y: u64 = (b - a) as u64;
    let mut q = a;
    while q < b
        invariant a <= q <= b, b <= idx@.len(), forall|q2: int| a <= q2 < b ==> (#[trigger] idx@[q2] as int) < cck@.len(),
        decreases b - q,
    {
        let k = cck[idx[q] as usize] as u64;
        x = mixu_exec(x ^ k);
        y = mixu_exec(y.wrapping_add(k).wrapping_mul(0xff51_afd7_ed55_8ccdu64));
        q = q + 1;
    }
    let r = mixu_exec(x ^ mixu_exec(y));
    if r == 0 { 1 } else { r }
}

/// The table of the customer rows `idx[a..b]` (as `build_tab`): first with seed 0 (the hash that picked the table,
/// no second mix per lookup); when an insertion passes `MAX_PROBE` entries, again with seeds folded from the keys.
fn build_seeded(cck: &'static [i64], idx: &Vec<u32>, a: usize, b: usize) -> (out: KeyTab)
    requires
        a <= b <= idx@.len(), cck@.len() < 0x4000_0000, b - a < 0x4000_0000,
        forall|q: int| a <= q < b ==> (#[trigger] idx@[q] as int) < cck@.len(),
    ensures
        out.ok ==> tab_wf(out) && tab_valid(out.ents@, cck@)
            && forall|q: int| a <= q < b ==> #[trigger] tfind(out.ents@, out.mask, out.seed, cck@[idx@[q] as int]) == idx@[q] as int,
{
    let mut seed: u64 = 0;
    let mut tries: usize = 0;
    loop
        invariant
            a <= b <= idx@.len(), cck@.len() < 0x4000_0000, b - a < 0x4000_0000,
            forall|q: int| a <= q < b ==> (#[trigger] idx@[q] as int) < cck@.len(),
            tries <= 2,
        decreases 2 - tries,
    {
        let t = build_tab(cck, idx, a, b, seed);
        if t.ok || tries == 2 {
            return t;
        }
        seed = fold_seed(cck, idx, a, b, seed);
        tries = tries + 1;
    }
}

// ------------------------------------------------------------------------------------------------ small tables

/// The customer rows below `x` whose key lies in table `p`, in row order.
pub open spec fn prows(cck: Seq<i64>, pmask: u64, x: int, p: int) -> Seq<u32>
    decreases x,
{
    if x <= 0 {
        Seq::empty()
    } else {
        let s = prows(cck, pmask, x - 1, p);
        if kpart(pmask, cck[x - 1]) == p { s.push((x - 1) as u32) } else { s }
    }
}

/// The rows of `prows` lie below `x` and in table `p`; each row below `x` in table `p` is one of them.
proof fn lemma_prows(cck: Seq<i64>, pmask: u64, x: int, p: int)
    requires 0 <= x <= cck.len() < 0x4000_0000,
    ensures
        prows(cck, pmask, x, p).len() <= x,
        forall|q: int| 0 <= q < prows(cck, pmask, x, p).len() ==>
            (#[trigger] prows(cck, pmask, x, p)[q] as int) < x && kpart(pmask, cck[prows(cck, pmask, x, p)[q] as int]) == p,
        forall|i: int| 0 <= i < x && kpart(pmask, cck[i]) == p ==>
            exists|q: int| 0 <= q < prows(cck, pmask, x, p).len() && #[trigger] prows(cck, pmask, x, p)[q] as int == i,
    decreases x,
{
    if x > 0 {
        lemma_prows(cck, pmask, x - 1, p);
        let s = prows(cck, pmask, x - 1, p);
        let t = prows(cck, pmask, x, p);
        assert forall|i: int| 0 <= i < x && kpart(pmask, cck[i]) == p implies
            exists|q: int| 0 <= q < t.len() && #[trigger] t[q] as int == i by {
            if i < x - 1 {
                let q = choose|q: int| 0 <= q < s.len() && #[trigger] s[q] as int == i;
                assert(t[q] == s[q]);
            } else {
                assert(t[s.len() as int] as int == i);
            }
        }
    }
}

/// The length of `prows` grows by one exactly at a row of table `p`.
proof fn lemma_prows_mono(cck: Seq<i64>, pmask: u64, x: int, y: int, p: int)
    requires 0 <= x <= y,
    ensures prows(cck, pmask, x, p).len() <= prows(cck, pmask, y, p).len(),
    decreases y - x,
{
    if x < y {
        lemma_prows_mono(cck, pmask, x, y - 1, p);
    }
}

/// The starts `off` of `np` sections of a vector of `len` entries: from 0, not decreasing, ending at `len`.
pub open spec fn sections_ok(off: Seq<usize>, np: int, len: int) -> bool {
    &&& off.len() == np + 1 && off[0] == 0 && off[np] == len
    &&& forall|a: int, b: int| 0 <= a <= b <= np ==> #[trigger] off[a] <= #[trigger] off[b]
}

pub proof fn lemma_sections_mono(off: Seq<usize>, np: int, len: int, a: int, b: int)
    requires sections_ok(off, np, len), 0 <= a <= b <= np,
    ensures off[a] <= off[b],
{
    assert(off[a] <= off[b]);
}

/// One value put at the next free entry `fill[p]` of section `p`: section `q != p` keeps its entries.
proof fn lemma_fill_other<A>(off: Seq<usize>, np: int, total: int, fill: Seq<usize>, fill2: Seq<usize>, v: Seq<A>,
    v2: Seq<A>, p: int, x: A, q: int)
    requires
        sections_ok(off, np, total), v.len() == total, fill.len() == np,
        off[p] <= fill[p] < off[p + 1], off[q] <= fill[q] <= off[q + 1],
        0 <= p < np, 0 <= q < np, q != p,
        v2 == v.update(fill[p] as int, x), fill2 == fill.update(p, (fill[p] + 1) as usize),
    ensures v2.subrange(off[q] as int, fill2[q] as int) == v.subrange(off[q] as int, fill[q] as int),
{
    if q < p { lemma_sections_mono(off, np, total, q + 1, p); } else { lemma_sections_mono(off, np, total, p + 1, q); }
    assert(fill2[q] == fill[q]);
    let a = v2.subrange(off[q] as int, fill2[q] as int);
    let b = v.subrange(off[q] as int, fill[q] as int);
    assert(a.len() == b.len());
    assert forall|t: int| 0 <= t < a.len() implies a[t] == b[t] by {
        assert(off[q] + t != fill[p]);
    }
    assert(a =~= b);
}

/// One value put at the next free entry `fill[p]` of section `p`: section `p` gains it, the others keep theirs.
pub proof fn lemma_fill_step<A>(off: Seq<usize>, np: int, total: int, fill: Seq<usize>, fill2: Seq<usize>, v: Seq<A>,
    v2: Seq<A>, p: int, x: A)
    requires
        sections_ok(off, np, total), v.len() == total, fill.len() == np,
        forall|q: int| 0 <= q < np ==> off[q] <= #[trigger] fill[q] <= off[q + 1],
        0 <= p < np, fill[p] < off[p + 1],
        v2 == v.update(fill[p] as int, x), fill2 == fill.update(p, (fill[p] + 1) as usize),
    ensures
        forall|q: int| 0 <= q < np ==> off[q] <= #[trigger] fill2[q] <= off[q + 1],
        v2.subrange(off[p] as int, fill2[p] as int) == v.subrange(off[p] as int, fill[p] as int).push(x),
        forall|q: int| 0 <= q < np && q != p ==>
            #[trigger] v2.subrange(off[q] as int, fill2[q] as int) == v.subrange(off[q] as int, fill[q] as int),
{
    assert(v2.subrange(off[p] as int, fill2[p] as int) =~= v.subrange(off[p] as int, fill[p] as int).push(x));
    assert forall|q: int| 0 <= q < np && q != p implies
        #[trigger] v2.subrange(off[q] as int, fill2[q] as int) == v.subrange(off[q] as int, fill[q] as int) by {
        lemma_fill_other(off, np, total, fill, fill2, v, v2, p, x, q);
    }
}

/// Starts from sizes: each start is the one before it plus a size, so they do not decrease.
proof fn lemma_sections_from(off: Seq<usize>, cnt: Seq<usize>, np: int, k: int)
    requires
        off.len() == np + 1, cnt.len() == np + 1, off[0] == 0, 0 <= k <= np,
        forall|p: int| 0 <= p < np ==> off[p + 1] as int == off[p] + #[trigger] cnt[p + 1],
    ensures
        forall|a: int, b: int| 0 <= a <= b <= k ==> #[trigger] off[a] <= #[trigger] off[b],
        k == np ==> sections_ok(off, np, off[np] as int),
        k == np ==> forall|p: int| 0 <= p < np ==> off[p + 1] - off[p] == #[trigger] cnt[p + 1],
    decreases k,
{
    if k > 0 {
        lemma_sections_from(off, cnt, np, k - 1);
        assert(off[k] as int == off[k - 1] + cnt[k]) by { assert(off[(k - 1) + 1] as int == off[k - 1] + cnt[(k - 1) + 1]); }
        assert forall|a: int, b: int| 0 <= a <= b <= k implies #[trigger] off[a] <= #[trigger] off[b] by {
            if b == k && a < k { assert(off[a] <= off[k - 1]); }
        }
    }
}

/// The starts of sections of sizes `cnt[1..=np]` and a cursor at each start; `None` when the total overflows.
pub fn sections_of(cnt: &Vec<usize>, np: usize) -> (r: Option<(Vec<usize>, Vec<usize>)>)
    requires cnt@.len() == np + 1, np <= 0x10_0000,
    ensures
        r matches Some((off, fill)) ==> sections_ok(off@, np as int, off@[np as int] as int)
            && (forall|p: int| 0 <= p < np ==> off@[p + 1] - off@[p] == #[trigger] cnt@[p + 1])
            && fill@.len() == np && (forall|p: int| 0 <= p < np ==> #[trigger] fill@[p] == off@[p]),
{
    let mut off = zeros_usize(np + 1);
    let mut fill = zeros_usize(np);
    let mut j: usize = 0;
    while j < np
        invariant
            j <= np, cnt@.len() == np + 1, off@.len() == np + 1, off@[0] == 0, fill@.len() == np,
            forall|p: int| 0 <= p < j ==> off@[p + 1] as int == off@[p] + #[trigger] cnt@[p + 1],
            forall|p: int| 0 <= p < j ==> #[trigger] fill@[p] == off@[p],
        decreases np - j,
    {
        if cnt[j + 1] > usize::MAX - off[j] {
            return None;
        }
        let ghost (o0, f0) = (off@, fill@);
        fill[j] = off[j];
        off[j + 1] = off[j] + cnt[j + 1];
        proof {
            assert forall|p: int| 0 <= p < j + 1 implies off@[p + 1] as int == off@[p] + #[trigger] cnt@[p + 1] by {
                if p < j { assert(off@[p + 1] == o0[p + 1] && off@[p] == o0[p]); }
            }
            assert forall|p: int| 0 <= p < j + 1 implies #[trigger] fill@[p] == off@[p] by {
                if p < j { assert(fill@[p] == f0[p] && off@[p] == o0[p]); }
            }
        }
        j = j + 1;
    }
    proof { lemma_sections_from(off@, cnt@, np as int, np as int); }
    Some((off, fill))
}

/// The customer rows sorted by table (a counting sort): section `p` of `idx` is `prows(.., n, p)`.
#[verifier::rlimit(80)]
fn part_rows(cck: &'static [i64], pmask: u64) -> (r: Option<(Vec<usize>, Vec<u32>)>)
    requires cck@.len() < 0x4000_0000, pmask < 0x10_0000,
    ensures
        r matches Some((off, idx)) ==> sections_ok(off@, pmask + 1, idx@.len() as int)
            && forall|p: int| 0 <= p <= pmask ==>
                #[trigger] idx@.subrange(off@[p] as int, off@[p + 1] as int) == prows(cck@, pmask, cck@.len() as int, p),
{
    let n = cck.len();
    let np = pmask as usize + 1;
    // the size of each section
    let mut cnt = zeros_usize(np + 1);
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n, n == cck@.len(), n < 0x4000_0000, np == pmask + 1, pmask < 0x10_0000, cnt@.len() == np + 1,
            forall|p: int| 0 <= p < np ==> #[trigger] cnt@[p + 1] as int == prows(cck@, pmask, i as int, p).len(),
        decreases n - i,
    {
        let h = mix_exec(cck[i]);
        proof { lemma_and_le(h >> 32u64, pmask); }
        let p = ((h >> 32u64) & pmask) as usize;
        proof { lemma_prows(cck@, pmask, i as int, p as int); }
        let ghost c0 = cnt@;
        cnt[p + 1] = cnt[p + 1] + 1;
        proof {
            assert forall|p2: int| 0 <= p2 < np implies #[trigger] cnt@[p2 + 1] as int == prows(cck@, pmask, i + 1, p2).len() by {
                if p2 != p { assert(cnt@[p2 + 1] == c0[p2 + 1]); }
            }
        }
        i = i + 1;
    }
    let (off, fill) = match sections_of(&cnt, np) {
        Some(r) => r,
        None => { return None; },
    };
    let total = off[np];
    proof {
        assert forall|p: int| 0 <= p < np implies #[trigger] off@[p + 1] - off@[p] == prows(cck@, pmask, n as int, p).len() by {
            assert(off@[p + 1] - off@[p] == cnt@[p + 1]);
        }
        assert forall|p: int| 0 <= p < np implies off@[p] <= #[trigger] fill@[p] <= off@[p + 1] by {
            assert(fill@[p] == off@[p]);
            assert(off@[p] <= off@[p + 1]);
        }
    }
    let mut fill = fill;
    let mut idx = zeros_u32(total);
    let mut i: usize = 0;
    proof {
        assert forall|p: int| 0 <= p < np implies
            #[trigger] idx@.subrange(off@[p] as int, fill@[p] as int) == prows(cck@, pmask, 0, p) by {
            assert(idx@.subrange(off@[p] as int, fill@[p] as int) =~= Seq::<u32>::empty());
        }
    }
    while i < n
        invariant
            i <= n, n == cck@.len(), n < 0x4000_0000, np == pmask + 1, pmask < 0x10_0000,
            fill@.len() == np, idx@.len() == total, sections_ok(off@, np as int, total as int),
            forall|p: int| 0 <= p < np ==> #[trigger] off@[p + 1] - off@[p] == prows(cck@, pmask, n as int, p).len(),
            forall|p: int| 0 <= p < np ==> off@[p] <= #[trigger] fill@[p] <= off@[p + 1],
            forall|p: int| 0 <= p < np ==>
                #[trigger] idx@.subrange(off@[p] as int, fill@[p] as int) == prows(cck@, pmask, i as int, p),
        decreases n - i,
    {
        let h = mix_exec(cck[i]);
        proof { lemma_and_le(h >> 32u64, pmask); }
        let p = ((h >> 32u64) & pmask) as usize;
        proof {
            lemma_prows_mono(cck@, pmask, i + 1, n as int, p as int);
            assert(prows(cck@, pmask, i + 1, p as int) == prows(cck@, pmask, i as int, p as int).push(i as u32));
            assert(idx@.subrange(off@[p as int] as int, fill@[p as int] as int).len() == fill@[p as int] - off@[p as int]);
        }
        let f = fill[p];
        let ghost (x0, f0) = (idx@, fill@);
        idx[f] = i as u32;
        fill[p] = f + 1;
        proof {
            lemma_fill_step(off@, np as int, total as int, f0, fill@, x0, idx@, p as int, i as u32);
            assert forall|p2: int| 0 <= p2 < np implies
                #[trigger] idx@.subrange(off@[p2] as int, fill@[p2] as int) == prows(cck@, pmask, i + 1, p2) by {
                if p2 != p {
                    assert(idx@.subrange(off@[p2] as int, fill@[p2] as int) == x0.subrange(off@[p2] as int, f0[p2] as int));
                }
            }
        }
        i = i + 1;
    }
    proof {
        assert forall|p: int| 0 <= p <= pmask implies
            #[trigger] idx@.subrange(off@[p] as int, off@[p + 1] as int) == prows(cck@, pmask, n as int, p) by {
            assert(idx@.subrange(off@[p] as int, fill@[p] as int).len() == fill@[p] - off@[p]);
            assert(fill@[p] == off@[p + 1]);
        }
    }
    Some((off, idx))
}

/// One built table per partition `0 ..= pmask`.
pub open spec fn tabs_built(ts: Seq<KeyTab>, cck: Seq<i64>, pmask: u64) -> bool {
    &&& ts.len() == pmask + 1
    &&& forall|p: int| 0 <= p <= pmask ==> #[trigger] built_ok(ts[p], cck, pmask, p as u64) && ts[p].ok
}

/// Every table built by one task, from the rows sorted by table: for one worker, where many small tables (each
/// within the caches) let a scan look up its keys table by table.
fn build_small(cck: &'static [i64], pmask: u64) -> (r: Option<Vec<KeyTab>>)
    requires cck@.len() < 0x4000_0000, pmask < 0x10_0000,
    ensures
        r matches Some(tabs) ==> tabs_built(tabs@, cck@, pmask),
{
    let n = cck.len();
    let np = pmask as usize + 1;
    let (off, idx) = match part_rows(cck, pmask) {
        Some(r) => r,
        None => { return None; },
    };
    let mut tabs: Vec<KeyTab> = Vec::new();
    let mut p: usize = 0;
    while p < np
        invariant
            p <= np, np == pmask + 1, n == cck@.len(), n < 0x4000_0000, pmask < 0x10_0000, tabs@.len() == p,
            sections_ok(off@, np as int, idx@.len() as int),
            forall|p2: int| 0 <= p2 <= pmask ==>
                #[trigger] idx@.subrange(off@[p2] as int, off@[p2 + 1] as int) == prows(cck@, pmask, n as int, p2),
            forall|p2: int| 0 <= p2 < p ==> #[trigger] built_ok(tabs@[p2], cck@, pmask, p2 as u64) && tabs@[p2].ok,
        decreases np - p,
    {
        let a = off[p];
        let b = off[p + 1];
        let ghost sec = prows(cck@, pmask, n as int, p as int);
        proof {
            lemma_prows(cck@, pmask, n as int, p as int);
            assert(idx@.subrange(a as int, b as int) == sec);
            assert(a <= b);
            lemma_sections_mono(off@, np as int, idx@.len() as int, p as int + 1, np as int);
            assert forall|q: int| a <= q < b implies (#[trigger] idx@[q] as int) < cck@.len() by {
                assert(idx@[q] == sec[q - a]);
            }
        }
        let t = build_seeded(cck, &idx, a, b);
        if !t.ok {
            return None;
        }
        proof {
            assert forall|i: int| 0 <= i < cck@.len() && kpart(pmask, cck@[i]) == p as u64 as int implies
                #[trigger] tfind(t.ents@, t.mask, t.seed, cck@[i]) == i by {
                let q = choose|q: int| 0 <= q < sec.len() && #[trigger] sec[q] as int == i;
                assert(idx@[a + q] == sec[q]);
                assert(tfind(t.ents@, t.mask, t.seed, cck@[idx@[a + q] as int]) == idx@[a + q] as int);
            }
            assert(built_ok(t, cck@, pmask, p as u64));
        }
        let ghost t0 = tabs@;
        tabs.push(t);
        proof {
            assert forall|p2: int| 0 <= p2 < p + 1 implies #[trigger] built_ok(tabs@[p2], cck@, pmask, p2 as u64) && tabs@[p2].ok by {
                if p2 < p { assert(tabs@[p2] == t0[p2]); }
            }
        }
        p = p + 1;
    }
    proof {
        assert forall|p2: int| 0 <= p2 <= pmask implies #[trigger] built_ok(tabs@[p2], cck@, pmask, p2 as u64) && tabs@[p2].ok by {
            assert(p2 < np);
        }
        assert(tabs@.len() == pmask + 1);
    }
    proof { assert(tabs_built(tabs@, cck@, pmask)); }
    Some(tabs)
}

/// Every table built by its own task (`BuildTask`, each reading every key).
fn build_tasks(cck: &'static [i64], pmask: u64, dispatch: &mut Dispatch) -> (r: Option<Vec<KeyTab>>)
    requires cck@.len() < 0x4000_0000, pmask < 0x10_0000,
    ensures
        r matches Some(tabs) ==> tabs_built(tabs@, cck@, pmask),
{
    let np = pmask + 1;
    let mut tasks: Vec<BuildTask> = Vec::new();
    let mut p: u64 = 0;
    while p < np
        invariant p <= np, np == pmask + 1, pmask < 0x10_0000, tasks@.len() == p, cck@.len() < 0x4000_0000,
            forall|t: int| 0 <= t < p ==> (#[trigger] tasks@[t]).cck@ == cck@ && tasks@[t].p == t && tasks@[t].pmask == pmask,
        decreases np - p,
    {
        tasks.push(BuildTask { cck, p, pmask });
        p = p + 1;
    }
    let ghost tv = tasks@;
    let outs = run_all(dispatch, tasks);
    let mut t: usize = 0;
    while t < outs.len()
        invariant t <= outs@.len(), forall|t2: int| 0 <= t2 < t ==> (#[trigger] outs@[t2]).ok,
        decreases outs@.len() - t,
    {
        if !outs[t].ok {
            return None;
        }
        t = t + 1;
    }
    proof {
        assert forall|t2: int| 0 <= t2 <= pmask implies #[trigger] built_ok(outs@[t2], cck@, pmask, t2 as u64) && outs@[t2].ok by {
            assert(tv[t2].post(outs@[t2]));
        }
        assert(tabs_built(outs@, cck@, pmask));
    }
    Some(outs)
}

/// The hash map of the customer keys `cck`; `None` when a table cannot be built. Tables: the least power of two at or
/// above the worker count, one task each; `small`: tables of at most about 4096 keys (each within the caches), built by
/// the calling task (for one worker, whose scan then looks its keys up table by table, `scan::scatter_radix`).
pub fn build_slots(cck: &'static [i64], workers: usize, small: bool, dispatch: &mut Dispatch) -> (r: Option<Slots>)
    requires 1 <= workers <= MAX_WORKERS, cck@.len() < 0x4000_0000,
    ensures r matches Some(sm) ==> slots_wf(sm, cck@.len() as int) && hash_keys_ok(sm, cck@),
{
    let n = cck.len();
    let want: u64 = if small { (n / 4096) as u64 } else { workers as u64 };
    let mut np: u64 = 1;
    proof { assert(n / 4096 < 0x4_0000); }
    while np < want
        invariant 1 <= np <= 0x8_0000, want <= 0x4_0000,
        decreases 0x8_0000 - np,
    {
        np = np * 2;
    }
    let pmask = np - 1;
    let outs = if small { build_small(cck, pmask) } else { build_tasks(cck, pmask, dispatch) };
    let outs = match outs {
        Some(o) => o,
        None => { return None; },
    };
    let ghost ov = outs@;
    proof { assert(tabs_built(ov, cck@, pmask)); }
    let tabs = Arc::new(outs);
    let sm = Slots::Hash { tabs, pmask };
    proof {
        assert forall|p2: int| 0 <= p2 < ov.len() implies #[trigger] tab_wf(ov[p2]) by {
            assert(built_ok(ov[p2], cck@, pmask, p2 as u64));
        }
        assert forall|i: int| 0 <= i < cck@.len() implies #[trigger] slot_of(sm, cck@[i]) == i by {
            let pp = kpart(pmask, cck@[i]);
            lemma_and_le(mix(cck@[i]) >> 32u64, pmask);
            assert(built_ok(ov[pp], cck@, pmask, pp as u64));
        }
        assert forall|k: i64| #[trigger] slot_of(sm, k) >= 0 implies slot_of(sm, k) < cck@.len() && cck@[slot_of(sm, k)] == k by {
            let pp = kpart(pmask, k);
            lemma_and_le(mix(k) >> 32u64, pmask);
            assert(built_ok(ov[pp], cck@, pmask, pp as u64));
            lemma_find_valid(ov[pp].ents@, cck@, k, (hmix(ov[pp].seed, k) & ov[pp].mask) as int, ov[pp].ents@.len() as nat);
        }
    }
    Some(sm)
}

} // verus!
