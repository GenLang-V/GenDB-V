//! A partitioned index from `i64` keys to `u32` values: partition `q` is an `IntMap` (`common::int_map`) built by
//! one task from the entries of that partition, so the partitions are built in parallel.
//!
//! Partitions (`Plan`, `plan_part`): a dense plan splits the key range `base .. base + span` into runs of `2^shift`
//! consecutive keys (partition `(k - base) >> shift`; keys outside the range have none) and its maps take each
//! key's own low bits as home slot; a mixed plan takes the partition `(mix(k, seed) >> 48) & qmask` from a mix of the key under the plan's seed.
//! Invariant (`KeyIndex::wf`): every map is well formed and holds only keys of its own partition, so a key is held
//! iff the map of its partition holds it (`has`, `lookup`).
use vstd::prelude::*;
use crate::agent::common::int_map::*;

verus! {

/// How keys are spread over partitions (module comment); `count` partitions.
#[derive(Clone, Copy)]
pub struct Plan {
    pub dense: bool,
    pub base: i64,
    pub span: u64,
    pub shift: u64,
    pub qmask: u64,
    pub count: usize,
    pub seed: u64,
}

/// The partition of key `k` (`-1`: none).
pub open spec fn plan_part(p: Plan, k: i64) -> int {
    if p.dense {
        let off = k as int - p.base as int;
        if 0 <= off < p.span { ((off as u64) >> p.shift) as int } else { -1 }
    } else {
        ((mix_spec(k, p.seed) >> 48u64) & p.qmask) as int
    }
}

/// Every key has a partition below `count`, or none.
pub open spec fn plan_wf(p: Plan) -> bool {
    &&& p.shift < 28 && p.qmask < 0x1_0000 && 1 <= p.count <= 0x1_0000
    &&& forall|k: i64| #[trigger] plan_part(p, k) < p.count
}

/// The partition of `k`, or `usize::MAX` when it has none.
pub fn plan_part_exec(p: &Plan, k: i64) -> (q: usize)
    requires plan_wf(*p),
    ensures (q == usize::MAX && plan_part(*p, k) < 0) || (q as int == plan_part(*p, k) && q < p.count),
    no_unwind
{
    proof { assert(plan_part(*p, k) < p.count); }
    if p.dense {
        if k < p.base {
            return usize::MAX;
        }
        let off = (k as i128 - p.base as i128) as u64;
        if off >= p.span {
            return usize::MAX;
        }
        let r = off >> p.shift;
        proof { assert(r as int == plan_part(*p, k)); }
        r as usize
    } else {
        let x = mix_exec(k, p.seed);
        let r = (x >> 48u64) & p.qmask;
        proof { assert(r as int == plan_part(*p, k)); }
        r as usize
    }
}

/// Shifting right keeps the order.
pub proof fn lemma_shr_mono(x: u64, y: u64, s: u64)
    requires x <= y, s < 64,
    ensures x >> s <= y >> s,
{
    assert(x >> s <= y >> s) by (bit_vector) requires x <= y, s < 64;
}

/// The plan of `n` keys in `lo..=hi` over about `nparts` partitions: dense (runs of `2^shift` keys, `shift < 28`)
/// when the range has at most `4n + 2^16` keys, otherwise mixed over a power of two `qmask + 1` of partitions.
pub fn make_plan(lo: i64, hi: i64, n: usize, nparts: usize, seed: u64) -> (p: Plan)
    requires lo <= hi, 1 <= nparts <= 0x1_0000,
    ensures plan_wf(p), forall|k: i64| lo <= k <= hi ==> 0 <= #[trigger] plan_part(p, k),
{
    let width = (hi as i128 - lo as i128 + 1) as u128;
    let limit = 4u128 * (n as u128) + 0x1_0000u128;
    let mut q: u64 = 1;
    while (q as usize) < nparts && q < 0x8000
        invariant 1 <= q <= 0x1_0000,
        decreases 0x1_0000 - q,
    {
        q = q * 2;
    }
    if width <= limit && width < 0x1_0000_0000_0000 {
        let span = width as u64;
        // The least shift with span <= q * 2^shift (at most 27).
        let mut shift: u64 = 0;
        while shift < 27 && (span >> shift) >= q
            invariant shift <= 27,
            decreases 27 - shift,
        {
            shift = shift + 1;
        }
        let top = (span - 1) >> shift;
        if top < 0xFFFF {
            let count = top as usize + 1;
            let p = Plan { dense: true, base: lo, span, shift, qmask: 0, count, seed };
            proof {
                assert forall|k: i64| lo <= k <= hi implies 0 <= #[trigger] plan_part(p, k) by {}
                assert forall|k: i64| #[trigger] plan_part(p, k) < p.count by {
                    let off = k as int - lo as int;
                    if 0 <= off < span {
                        lemma_shr_mono(off as u64, (span - 1) as u64, shift);
                    }
                }
            }
            return p;
        }
    }
    let qm = q - 1;
    let p = Plan { dense: false, base: 0, span: 0, shift: 0, qmask: qm, count: q as usize, seed };
    proof {
        assert forall|k: i64| #[trigger] plan_part(p, k) < p.count by {
            let x = mix_spec(k, p.seed) >> 48u64;
            assert(x & qm <= qm) by (bit_vector);
        }
    }
    p
}

/// The mask of a partition's map for `m` entries: a dense run of `2^shift` keys gets one home slot per key, a mixed
/// partition at least two home slots per entry (at most `2^27`).
pub fn map_mask(p: &Plan, m: usize) -> (mask: usize)
    requires plan_wf(*p),
    ensures mask < 0x1000_0000,
{
    if p.dense {
        let sh = p.shift;
        assert(1u64 <= (1u64 << sh) && (1u64 << sh) - 1 < 0x1000_0000u64) by (bit_vector) requires sh < 28;
        ((1u64 << sh) - 1) as usize
    } else {
        let mut s: u64 = 16;
        while s / 2 < m as u64 && s < 0x400_0000u64
            invariant 16 <= s <= 0x800_0000u64,
            decreases 0x800_0000u64 - s,
        {
            s = s * 2;
        }
        (s - 1) as usize
    }
}

/// The index (see the module comment).
pub struct KeyIndex {
    pub plan: Plan,
    pub parts: Vec<IntMap>,
}

impl KeyIndex {
    pub open spec fn part(&self, k: i64) -> int {
        plan_part(self.plan, k)
    }

    /// The index holds key `k` with value `v`.
    pub open spec fn has(&self, k: i64, v: u32) -> bool {
        let q = self.part(k);
        0 <= q < self.parts@.len() && self.parts@[q].has(k, v)
    }

    pub open spec fn has_key(&self, k: i64) -> bool {
        let q = self.part(k);
        0 <= q < self.parts@.len() && self.parts@[q].has_key(k)
    }

    /// The representation invariant (module comment).
    pub open spec fn wf(&self) -> bool {
        &&& plan_wf(self.plan)
        &&& self.parts@.len() == self.plan.count
        &&& forall|q: int| 0 <= q < self.parts@.len() ==> (#[trigger] self.parts@[q]).wf()
        &&& forall|q: int, k: i64| 0 <= q < self.parts@.len() && #[trigger] self.parts@[q].has_key(k) ==> self.part(k) == q
    }

    /// The value of `k`, or `NONE` when the index does not hold `k`.
    pub fn lookup(&self, k: i64) -> (r: u32)
        requires self.wf(),
        ensures
            r == NONE ==> !self.has_key(k),
            r != NONE ==> self.has(k, r),
        no_unwind
    {
        if self.plan.dense {
            let q = plan_part_exec(&self.plan, k);
            if q >= self.parts.len() {
                return NONE;
            }
            proof { assert(self.parts@[q as int].wf()); }
            return self.parts[q].find(k);
        }
        // One mix of the key gives its partition and, in a probed map of the same seed, its filter bit and home slot.
        let x = mix_exec(k, self.plan.seed);
        let r = (x >> 48u64) & self.plan.qmask;
        proof { assert(r as int == plan_part(self.plan, k)); assert(plan_part(self.plan, k) < self.plan.count); }
        let q = r as usize;
        if q >= self.parts.len() {
            return NONE;
        }
        let m: &IntMap = &self.parts[q];
        proof { assert(m.wf()); }
        if !m.dense && m.seed == self.plan.seed {
            m.find_mixed(k, x)
        } else {
            m.find(k)
        }
    }

    /// Values of one key agree.
    pub proof fn lemma_one_value(&self, k: i64, v1: u32, v2: u32)
        requires self.wf(), self.has(k, v1), self.has(k, v2),
        ensures v1 == v2,
    {
        let q = self.part(k);
        assert(self.parts@[q].wf());
        self.parts@[q].lemma_one_value(k, v1, v2);
    }
}

} // verus!
