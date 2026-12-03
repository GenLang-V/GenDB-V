//! Phase 2 of the counting path: one task per bucket `b` of `SPAN` slots, or per part of it. A task reads bucket `b`
//! of the phase-1 tasks `t0..t1` and counts the copies of each entry: `cnt[e]` is the number of counted orders rows of
//! those tasks' row ranges with slot `b * SPAN + e` (`part_counts`); over all tasks it is `tot` (`bucket_counts`),
//! for the slots `slot_lo(b) .. slot_lo(b + 1)` below `c.nr`. Parts of one bucket are added (`add_counts`). The
//! counts of one bucket (at most 256 KB) stay in the second-level cache while the task adds them up.
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::WorkerTask;
use crate::agent::common::split::{split, lemma_split};
use crate::agent::common::zeroed::*;
use crate::agent::tables::Cols;
use crate::agent::keys::*;
use crate::agent::scan::*;

verus! {

/// The number of counted orders rows with slot `i`.
pub open spec fn tot(c: Cols, pat: Seq<u8>, sm: Slots, i: int) -> nat {
    crange(c, pat, sm, i, 0, c.no as int)
}

/// The first slot of bucket `b` (clipped at `nr`).
pub open spec fn slot_lo(b: int, nr: int) -> int {
    if b * (SPAN as int) < nr { b * (SPAN as int) } else { nr }
}

/// The phase-1 outputs: task `t` of `nt` holds the buckets of the rows `split(no, nt, t) .. split(no, nt, t + 1)`.
pub open spec fn outs_ok(c: Cols, pat: Seq<u8>, sm: Slots, nb: int, outs: Seq<ScanOut>, nt: int) -> bool {
    &&& outs.len() == nt && nt >= 1
    &&& forall|t: int| 0 <= t < nt ==> (#[trigger] outs[t]).ok && bucket_ok(c, pat, sm, nb, outs[t].buf@,
            outs[t].st@, outs[t].pos@, split(c.no as int, nt, t), split(c.no as int, nt, t + 1))
}

/// The counts of bucket `b`: one per slot of the bucket, each the slot's `tot`.
pub open spec fn bucket_counts(c: Cols, pat: Seq<u8>, sm: Slots, b: int, cnt: Seq<u32>) -> bool {
    &&& cnt.len() == slot_lo(b + 1, c.nr as int) - slot_lo(b, c.nr as int)
    &&& forall|e: int| 0 <= e < cnt.len() ==> #[trigger] cnt[e] as int == tot(c, pat, sm, slot_lo(b, c.nr as int) + e)
}

/// The counts of bucket `b` over the orders rows `lo..hi` only.
pub open spec fn part_counts(c: Cols, pat: Seq<u8>, sm: Slots, b: int, cnt: Seq<u32>, lo: int, hi: int) -> bool {
    &&& cnt.len() == slot_lo(b + 1, c.nr as int) - slot_lo(b, c.nr as int)
    &&& forall|e: int| 0 <= e < cnt.len() ==> #[trigger] cnt[e] as int == crange(c, pat, sm, slot_lo(b, c.nr as int) + e, lo, hi)
}

pub proof fn lemma_crange_add(c: Cols, pat: Seq<u8>, sm: Slots, i: int, a: int, b: int, d: int)
    requires a <= b <= d,
    ensures crange(c, pat, sm, i, a, d) == crange(c, pat, sm, i, a, b) + crange(c, pat, sm, i, b, d),
    decreases d - b,
{
    if b < d {
        lemma_crange_add(c, pat, sm, i, a, b, d - 1);
    }
}

pub proof fn lemma_crange_bound(c: Cols, pat: Seq<u8>, sm: Slots, i: int, a: int, b: int)
    requires a <= b,
    ensures crange(c, pat, sm, i, a, b) <= b - a,
    decreases b - a,
{
    if a < b {
        lemma_crange_bound(c, pat, sm, i, a, b - 1);
    }
}

proof fn lemma_occ_prefix(r: Seq<u16>, s: int, x: int)
    requires 0 <= s < r.len(),
    ensures occ_of(r.subrange(0, s + 1), x) == occ_of(r.subrange(0, s), x) + if r[s] as int == x { 1nat } else { 0nat },
{
    assert(r.subrange(0, s + 1).drop_last() =~= r.subrange(0, s));
}

proof fn lemma_occ_prefix_le(r: Seq<u16>, s: int, x: int)
    requires 0 <= s <= r.len(),
    ensures occ_of(r.subrange(0, s), x) <= occ_of(r, x),
    decreases r.len() - s,
{
    if s < r.len() {
        lemma_occ_prefix(r, s, x);
        lemma_occ_prefix_le(r, s + 1, x);
    } else {
        assert(r.subrange(0, s) =~= r);
    }
}

/// The slots of bucket `b` are `b * SPAN + e` for the entries `e` of the bucket.
proof fn lemma_bucket_range(b: int, nr: int, i: int)
    requires b >= 0, nr >= 0, slot_lo(b, nr) <= i < slot_lo(b + 1, nr),
    ensures bucket(i) == b, boff(i) == i - b * (SPAN as int), i < nr, slot_lo(b, nr) == b * (SPAN as int),
{
    assert(b * (SPAN as int) <= i < (b + 1) * (SPAN as int));
}

/// Counts of bucket `b` from every phase-1 output (`cnt` zero on entry, one count per slot of the bucket).
fn count_bucket(c: &Cols, outs: &Vec<ScanOut>, nt: usize, nb: usize, b: usize, blo: usize, t0: usize, t1: usize,
    cnt: &mut Vec<u32>, Ghost(pat): Ghost<Seq<u8>>, Ghost(sm): Ghost<Slots>)
    requires
        outs_ok(*c, pat, sm, nb as int, outs@, nt as int), c.no <= u32::MAX, t0 <= t1 <= nt,
        b < nb, blo == b * SPAN, blo < c.nr, blo == slot_lo(b as int, c.nr as int),
        old(cnt)@.len() == slot_lo(b + 1, c.nr as int) - blo,
        forall|e: int| 0 <= e < old(cnt)@.len() ==> #[trigger] old(cnt)@[e] == 0u32,
    ensures
        part_counts(*c, pat, sm, b as int, final(cnt)@, split(c.no as int, nt as int, t0 as int), split(c.no as int, nt as int, t1 as int)),
    no_unwind
{
    let ghost bhi = slot_lo(b + 1, c.nr as int);
    let ghost n0 = cnt@.len();
    let ghost l0 = split(c.no as int, nt as int, t0 as int);
    proof {
        lemma_split(c.no as int, nt as int, 0, t0 as int);
        lemma_split(c.no as int, nt as int, t0 as int, nt as int);
        assert(bhi <= blo + SPAN);
    }
    let mut t: usize = t0;
    while t < t1
        invariant
            outs_ok(*c, pat, sm, nb as int, outs@, nt as int), c.no <= u32::MAX, t0 <= t <= t1, t1 <= nt,
            l0 == split(c.no as int, nt as int, t0 as int), 0 <= l0 <= split(c.no as int, nt as int, t as int),
            b < nb, blo == b * SPAN, blo < c.nr, blo == slot_lo(b as int, c.nr as int), bhi == slot_lo(b + 1, c.nr as int),
            cnt@.len() == n0, n0 == bhi - blo, t <= nt,
            forall|i: int| blo <= i < bhi ==> #[trigger] cnt@[i - blo] as int == crange(*c, pat, sm, i, l0, split(c.no as int, nt as int, t as int)),
        decreases t1 - t,
    {
        let o = &outs[t];
        let ghost lo_t = split(c.no as int, nt as int, t as int);
        let ghost hi_t = split(c.no as int, nt as int, t + 1);
        proof {
            assert(o.ok && bucket_ok(*c, pat, sm, nb as int, o.buf@, o.st@, o.pos@, lo_t, hi_t));
            lemma_split(c.no as int, nt as int, t as int, t + 1);
            lemma_split(c.no as int, nt as int, t + 1, nt as int);
            lemma_region(o.buf@, o.st@, o.pos@, nb as int, b as int);
        }
        let s0 = o.st[b];
        let s1 = o.pos[b];
        let ghost reg = region(o.buf@, o.st@, o.pos@, b as int);
        proof {
            assert forall|i: int| blo <= i < bhi implies #[trigger] cnt@[i - blo] as int
                == crange(*c, pat, sm, i, l0, lo_t) + occ_of(reg.subrange(0, 0), boff(i)) by {
                assert(reg.subrange(0, 0).len() == 0);
            }
        }
        let mut s: usize = s0;
        while s < s1
            invariant
                outs_ok(*c, pat, sm, nb as int, outs@, nt as int), c.no <= u32::MAX,
                b < nb, blo == b * SPAN, blo < c.nr, blo == slot_lo(b as int, c.nr as int), bhi == slot_lo(b + 1, c.nr as int),
                cnt@.len() == n0, n0 == bhi - blo, t < nt, s0 <= s <= s1, 0 <= l0 <= lo_t,
                o == outs@[t as int], s0 == o.st@[b as int], s1 == o.pos@[b as int],
                bucket_ok(*c, pat, sm, nb as int, o.buf@, o.st@, o.pos@, lo_t, hi_t),
                0 <= lo_t <= hi_t <= c.no, s1 <= o.buf@.len(),
                reg == region(o.buf@, o.st@, o.pos@, b as int), reg.len() == s1 - s0,
                forall|q: int| 0 <= q < s1 - s0 ==> #[trigger] reg[q] == o.buf@[s0 + q],
                forall|i: int| blo <= i < bhi ==> #[trigger] cnt@[i - blo] as int
                    == crange(*c, pat, sm, i, l0, lo_t) + occ_of(reg.subrange(0, s - s0), boff(i)),
            decreases s1 - s,
        {
            let e = o.buf[s] as usize;
            proof {
                assert(reg[s - s0] == o.buf@[s as int]);
                assert(o.st@[b as int] <= s < o.pos@[b as int]);
                assert(b * SPAN + e < c.nr);
                let i0 = blo + e;
                assert(bucket(i0) == b && boff(i0) == e) by {
                    assert(i0 == b * 65536 + e);
                }
                assert(i0 < bhi) by {
                    assert(bhi == c.nr || bhi == blo + SPAN);
                }
                assert(cnt@[i0 - blo] as int == crange(*c, pat, sm, i0, l0, lo_t) + occ_of(reg.subrange(0, s - s0), boff(i0)));
                assert(i0 - blo == e);
                lemma_occ_prefix(reg, s - s0, e as int);
                lemma_occ_prefix_le(reg, s - s0 + 1, e as int);
                assert(occ_of(reg, boff(i0)) == crange(*c, pat, sm, i0, lo_t, hi_t));
                lemma_crange_add(*c, pat, sm, i0, l0, lo_t, hi_t);
                lemma_crange_bound(*c, pat, sm, i0, l0, hi_t);
                assert(cnt@[e as int] + 1 <= hi_t);
            }
            cnt[e] = cnt[e] + 1;
            proof {
                assert forall|i: int| blo <= i < bhi implies #[trigger] cnt@[i - blo] as int
                    == crange(*c, pat, sm, i, l0, lo_t) + occ_of(reg.subrange(0, s + 1 - s0), boff(i)) by {
                    lemma_occ_prefix(reg, s - s0, boff(i));
                    lemma_bucket_range(b as int, c.nr as int, i);
                }
            }
            s = s + 1;
        }
        proof {
            assert(reg.subrange(0, s1 - s0) =~= reg);
            assert forall|i: int| blo <= i < bhi implies #[trigger] cnt@[i - blo] as int
                == crange(*c, pat, sm, i, l0, hi_t) by {
                lemma_bucket_range(b as int, c.nr as int, i);
                assert(occ_of(reg, boff(i)) == crange(*c, pat, sm, i, lo_t, hi_t));
                lemma_crange_add(*c, pat, sm, i, l0, lo_t, hi_t);
            }
        }
        t = t + 1;
    }
    proof {
        assert forall|e: int| 0 <= e < cnt@.len() implies #[trigger] cnt@[e] as int
            == crange(*c, pat, sm, slot_lo(b as int, c.nr as int) + e, l0, split(c.no as int, nt as int, t1 as int)) by {
            assert(cnt@[(blo + e) - blo] == cnt@[e]);
        }
    }
}

/// `acc` (rows `m..h`) plus `x` (rows `l..m`) of the same bucket: `acc` covers rows `l..h`.
pub fn add_counts(acc: &mut Vec<u32>, x: &Vec<u32>, Ghost(c): Ghost<Cols>, Ghost(pat): Ghost<Seq<u8>>, Ghost(sm): Ghost<Slots>,
    Ghost(b): Ghost<int>, Ghost(l): Ghost<int>, Ghost(m): Ghost<int>, Ghost(h): Ghost<int>)
    requires
        part_counts(c, pat, sm, b, old(acc)@, m, h), part_counts(c, pat, sm, b, x@, l, m), 0 <= l <= m <= h <= c.no,
        c.no <= u32::MAX,
    ensures part_counts(c, pat, sm, b, final(acc)@, l, h),
    no_unwind
{
    let n = x.len();
    let ghost lo = slot_lo(b, c.nr as int);
    let mut e: usize = 0;
    while e < n
        invariant
            n == x@.len(), acc@.len() == n, e <= n, part_counts(c, pat, sm, b, x@, l, m), 0 <= l <= m <= h <= c.no,
            c.no <= u32::MAX, lo == slot_lo(b, c.nr as int),
            forall|k: int| 0 <= k < e ==> #[trigger] acc@[k] as int == crange(c, pat, sm, lo + k, l, h),
            forall|k: int| e <= k < n ==> #[trigger] acc@[k] as int == crange(c, pat, sm, lo + k, m, h),
        decreases n - e,
    {
        proof {
            lemma_crange_add(c, pat, sm, lo + e, l, m, h);
            lemma_crange_bound(c, pat, sm, lo + e, l, h);
        }
        acc[e] = acc[e] + x[e];
        e = e + 1;
    }
}

/// One task of phase 2: bucket `b`, the rows of phase-1 tasks `t0..t1`.
pub struct CountTask {
    pub c: Cols,
    pub outs: Arc<Vec<ScanOut>>,
    pub nt: usize,
    pub b: usize,
    pub nb: usize,
    pub t0: usize,
    pub t1: usize,
    pub sm: Slots,
    pub pat: Ghost<Seq<u8>>,
}

/// The counts of one bucket (or of a part of its rows).
pub struct CountOut {
    pub cnt: Vec<u32>,
}

impl WorkerTask for CountTask {
    type Output = CountOut;

    open spec fn pre(&self) -> bool {
        &&& outs_ok(self.c, self.pat@, self.sm, self.nb as int, self.outs@, self.nt as int)
        &&& self.c.no <= u32::MAX
        &&& self.b < self.nb
        &&& self.c.nr <= u32::MAX
        &&& self.t0 <= self.t1 <= self.nt
    }

    open spec fn post(&self, out: CountOut) -> bool {
        part_counts(self.c, self.pat@, self.sm, self.b as int, out.cnt@,
            split(self.c.no as int, self.nt as int, self.t0 as int), split(self.c.no as int, self.nt as int, self.t1 as int))
    }

    fn declared_rows(&self) -> (u64, u64) {
        let b = self.b as u64;
        (b, if b < u64::MAX { b + 1 } else { b })
    }

    fn run(self) -> (out: CountOut) {
        let CountTask { c, outs, nt, b, nb, t0, t1, sm, pat } = self;
        let nr = c.nr;
        // the slots of the bucket: `blo .. bhi`
        if b >= nr / SPAN + 1 || b * SPAN >= nr {
            proof {
                assert(b * SPAN >= nr) by {
                    if b >= nr / SPAN + 1 { assert(b * 65536 >= (nr / 65536 + 1) * 65536) by (nonlinear_arith) requires b >= nr / 65536 + 1; }
                }
                assert(slot_lo(b as int, nr as int) == nr);
                assert((b + 1) * 65536 >= nr);
            }
            return CountOut { cnt: Vec::new() };
        }
        let blo = b * SPAN;
        let bhi = if nr - blo > SPAN { blo + SPAN } else { nr };
        let mut cnt = zeros_u32(bhi - blo);
        count_bucket(&c, &*outs, nt, nb, b, blo, t0, t1, &mut cnt, Ghost(pat@), Ghost(sm));
        CountOut { cnt }
    }
}

} // verus!
