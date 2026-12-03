//! Phase 3 of the counting path: one task per range of customer rows `lo..hi`. Customer row `i` has the slot of
//! its key (`keys::slot_of`: `c_custkey - base` with dense slots, `i` itself with hashed slots; every slot is below
//! `nr`, `keys_in`); its `c_count` is the phase-2 count of that
//! slot (`ctot`), read from the bucket's counts. The task tallies the counts below `HS` in a histogram and lists the
//! larger ones (`big`, one entry per customer; at most `no / HS` customers can have one), so no customer order, key
//! density or count size is assumed.
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::WorkerTask;
use crate::agent::common::zeroed::*;
use crate::agent::tables::Cols;
use crate::agent::keys::*;
use crate::agent::scan::*;
use crate::agent::count::*;

verus! {

/// Histogram entries per task: counts at or above it are listed.
pub const HS: usize = 4096;

/// Every customer key lies in `base .. base + nr`.
pub open spec fn keys_in(c: Cols, sm: Slots) -> bool {
    &&& c.cck@.len() == c.nc
    &&& slots_wf(sm, c.nr as int)
    &&& forall|i: int| 0 <= i < c.nc ==> 0 <= #[trigger] slot_of(sm, c.cck@[i]) < c.nr
    &&& sm is Hash ==> forall|i: int| 0 <= i < c.nc ==> #[trigger] slot_of(sm, c.cck@[i]) == i
}

/// `c_count` of customer row `i`: the count of its slot.
pub open spec fn ctot(c: Cols, pat: Seq<u8>, sm: Slots, i: int) -> nat {
    tot(c, pat, sm, slot_of(sm, c.cck@[i]))
}

/// Number of customer rows in `[lo, hi)` with count `v`.
pub open spec fn hc(c: Cols, pat: Seq<u8>, sm: Slots, v: int, lo: int, hi: int) -> nat
    decreases hi - lo,
{
    if hi <= lo { 0 } else { hc(c, pat, sm, v, lo, hi - 1) + if ctot(c, pat, sm, hi - 1) == v { 1nat } else { 0nat } }
}

/// Number of copies of `x` in `s`.
pub open spec fn occ64(s: Seq<u64>, x: int) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { occ64(s.drop_last(), x) + if s.last() as int == x { 1nat } else { 0nat } }
}

/// The phase-2 counts: bucket `b`'s counts at index `b`.
pub open spec fn cnts_ok(c: Cols, pat: Seq<u8>, sm: Slots, nb: int, cnts: Seq<CountOut>) -> bool {
    &&& cnts.len() == nb
    &&& forall|b: int| 0 <= b < nb ==> #[trigger] bucket_counts(c, pat, sm, b, cnts[b].cnt@)
}

/// The tally of customers `lo..hi`: histogram below `HS`, list of the larger counts.
pub open spec fn tally_ok(c: Cols, pat: Seq<u8>, sm: Slots, hist: Seq<u64>, big: Seq<u64>, lo: int, hi: int) -> bool {
    &&& hist.len() == HS
    &&& forall|v: int| 0 <= v < HS ==> #[trigger] hist[v] as int == hc(c, pat, sm, v, lo, hi)
    &&& forall|v: int| v >= HS ==> #[trigger] occ64(big, v) == hc(c, pat, sm, v, lo, hi)
    &&& forall|t: int| 0 <= t < big.len() ==> #[trigger] big[t] >= HS
}

pub proof fn lemma_hc_bound(c: Cols, pat: Seq<u8>, sm: Slots, v: int, lo: int, hi: int)
    requires lo <= hi,
    ensures hc(c, pat, sm, v, lo, hi) <= hi - lo,
    decreases hi - lo,
{
    if lo < hi {
        lemma_hc_bound(c, pat, sm, v, lo, hi - 1);
    }
}

pub proof fn lemma_hc_add(c: Cols, pat: Seq<u8>, sm: Slots, v: int, a: int, b: int, d: int)
    requires a <= b <= d,
    ensures hc(c, pat, sm, v, a, d) == hc(c, pat, sm, v, a, b) + hc(c, pat, sm, v, b, d),
    decreases d - b,
{
    if b < d {
        lemma_hc_add(c, pat, sm, v, a, b, d - 1);
    }
}

/// Pushing `e` counts one more copy of `e`.
pub proof fn lemma_occ64_push(s: Seq<u64>, e: u64, x: int)
    ensures occ64(s.push(e), x) == occ64(s, x) + if e as int == x { 1nat } else { 0nat },
{
    assert(s.push(e).drop_last() =~= s);
}

/// One more element of a prefix.
pub proof fn lemma_occ64_prefix(r: Seq<u64>, s: int, x: int)
    requires 0 <= s < r.len(),
    ensures occ64(r.subrange(0, s + 1), x) == occ64(r.subrange(0, s), x) + if r[s] as int == x { 1nat } else { 0nat },
{
    assert(r.subrange(0, s + 1).drop_last() =~= r.subrange(0, s));
}

/// A prefix holds at most the copies of the whole.
pub proof fn lemma_occ64_prefix_le(r: Seq<u64>, s: int, x: int)
    requires 0 <= s <= r.len(),
    ensures occ64(r.subrange(0, s), x) <= occ64(r, x),
    decreases r.len() - s,
{
    if s < r.len() {
        lemma_occ64_prefix(r, s, x);
        lemma_occ64_prefix_le(r, s + 1, x);
    } else {
        assert(r.subrange(0, s) =~= r);
    }
}

/// A customer row of the range makes the tally of its count positive.
pub proof fn lemma_hc_pos(c: Cols, pat: Seq<u8>, sm: Slots, i: int, lo: int, hi: int)
    requires lo <= i < hi,
    ensures hc(c, pat, sm, ctot(c, pat, sm, i) as int, lo, hi) >= 1,
    decreases hi - lo,
{
    if i < hi - 1 {
        lemma_hc_pos(c, pat, sm, i, lo, hi - 1);
    }
}

/// A present value has a position.
pub proof fn lemma_occ64_pos(s: Seq<u64>, x: int)
    requires occ64(s, x) > 0,
    ensures exists|t: int| 0 <= t < s.len() && s[t] as int == x,
    decreases s.len(),
{
    if s.last() as int != x {
        lemma_occ64_pos(s.drop_last(), x);
        let t = choose|t: int| 0 <= t < s.drop_last().len() && s.drop_last()[t] as int == x;
        assert(s[t] == s.drop_last()[t]);
    } else {
        assert(s[s.len() - 1] as int == x);
    }
}

/// The count of customer row `i` from the phase-2 counts.
#[inline(always)]
fn count_of(c: &Cols, cnts: &Vec<CountOut>, nb: usize, sm: &Slots, hashed: bool, base: i64, i: usize, Ghost(pat): Ghost<Seq<u8>>) -> (v: u32)
    requires
        hashed == (*sm is Hash), !hashed ==> *sm == (Slots::Dense { base }),
        keys_in(*c, *sm), cnts_ok(*c, pat, *sm, nb as int, cnts@), i < c.nc, c.nr <= u32::MAX,
        forall|s: int| 0 <= s < c.nr ==> bucket(s) < nb,
    ensures v as int == ctot(*c, pat, *sm, i as int),
    no_unwind
{
    let s: u64 = if hashed {
        proof { assert(slot_of(*sm, c.cck@[i as int]) == i); }
        i as u64
    } else {
        proof { assert(0 <= slot_of(*sm, c.cck@[i as int]) < c.nr); }
        (c.cck[i] - base) as u64
    };
    proof {
        assert(s as int == slot_of(*sm, c.cck@[i as int]));
        assert((s >> 16u64) == s / 65536u64 && (s & 0xffffu64) == s % 65536u64) by (bit_vector);
        lemma_bucket(s as int);
    }
    let b = (s >> 16u64) as usize;
    let e = (s & 0xffffu64) as usize;
    proof {
        assert(b < nb);
        assert(bucket_counts(*c, pat, *sm, b as int, cnts@[b as int].cnt@));
        assert(slot_lo(b as int, c.nr as int) == b * 65536);
        assert(e < slot_lo(b + 1, c.nr as int) - slot_lo(b as int, c.nr as int)) by {
            if (b + 1) * 65536 < c.nr {} else {}
        }
    }
    cnts[b].cnt[e]
}

/// One task of phase 3: customer rows `lo..hi`.
pub struct TallyTask {
    pub c: Cols,
    pub cnts: Arc<Vec<CountOut>>,
    pub nb: usize,
    pub lo: usize,
    pub hi: usize,
    pub sm: Slots,
    pub pat: Ghost<Seq<u8>>,
}

/// A task's histogram and list of large counts.
pub struct TallyOut {
    pub hist: Vec<u64>,
    pub big: Vec<u64>,
}

impl WorkerTask for TallyTask {
    type Output = TallyOut;

    open spec fn pre(&self) -> bool {
        &&& keys_in(self.c, self.sm)
        &&& cnts_ok(self.c, self.pat@, self.sm, self.nb as int, self.cnts@)
        &&& self.lo <= self.hi <= self.c.nc
        &&& self.c.nr <= u32::MAX
        &&& forall|s: int| 0 <= s < self.c.nr ==> bucket(s) < self.nb
    }

    open spec fn post(&self, out: TallyOut) -> bool {
        tally_ok(self.c, self.pat@, self.sm, out.hist@, out.big@, self.lo as int, self.hi as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: TallyOut) {
        let TallyTask { c, cnts, nb, lo, hi, sm, pat } = self;
        let mut hist = zeros_u64(HS);
        let mut big: Vec<u64> = Vec::new();
        let (hashed, base) = match &sm {
            Slots::Dense { base } => (false, *base),
            Slots::Hash { .. } => (true, 0i64),
        };
        let mut i = lo;
        while i < hi
            invariant
                hashed == (sm is Hash), !hashed ==> sm == (Slots::Dense { base }),
                keys_in(c, sm), cnts_ok(c, pat@, sm, nb as int, cnts@), lo <= i <= hi <= c.nc,
                c.nr <= u32::MAX, forall|s: int| 0 <= s < c.nr ==> bucket(s) < nb,
                tally_ok(c, pat@, sm, hist@, big@, lo as int, i as int),
            decreases hi - i,
        {
            let v = count_of(&c, &*cnts, nb, &sm, hashed, base, i, Ghost(pat@)) as u64;
            let ghost (h0, g0) = (hist@, big@);
            if v < HS as u64 {
                proof { lemma_hc_bound(c, pat@, sm, v as int, lo as int, i as int); }
                hist[v as usize] = hist[v as usize] + 1;
                proof {
                    assert forall|w: int| w >= HS implies #[trigger] occ64(big@, w) == hc(c, pat@, sm, w, lo as int, i + 1) by {}
                    assert forall|w: int| 0 <= w < HS implies #[trigger] hist@[w] as int == hc(c, pat@, sm, w, lo as int, i + 1) by {
                        assert(h0[w] as int == hc(c, pat@, sm, w, lo as int, i as int));
                    }
                }
            } else {
                big.push(v);
                proof {
                    assert forall|w: int| w >= HS implies #[trigger] occ64(big@, w) == hc(c, pat@, sm, w, lo as int, i + 1) by {
                        lemma_occ64_push(g0, v, w);
                    }
                    assert forall|t: int| 0 <= t < big@.len() implies #[trigger] big@[t] >= HS by {
                        if t < g0.len() { assert(big@[t] == g0[t]); }
                    }
                }
            }
            i = i + 1;
        }
        TallyOut { hist, big }
    }
}

} // verus!
