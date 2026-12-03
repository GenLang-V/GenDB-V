//! The path for run lists in no key order: hash partitioning, then grouping one small partition at a time.
//!
//! Layout: `2^lg` partitions; the partition of part key `k` is `pid(k, lg)` (the top `lg` bits of the bucket hash
//! `scan::pslot`). One task per range (`PartTask`) partitions the range's runs stably by a counting sort into
//! buffers it allocates: partition `p` of range `t` is `[offs[p], offs[p + 1])`. One task per bucket of
//! consecutive partitions (`PBucketTask`) handles its partitions one by one: the partition's slices of all ranges
//! copied together and grouped by hash aggregation (`hagg::hash_groups`, one table per task reused across its
//! partitions; when the probes exceed the budget, sorted by key and equal keys combined), the groups (all entries of
//! a key are in one partition) above the threshold appended to the bucket's output; at the end the bucket's output
//! is sorted by sum, descending. Each task allocates its buffers, sized to its entries, and drops its input and
//! scratch buffers itself.
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS, WorkerTask, fork_join};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::agent::groups::*;
use crate::agent::runs::*;
use crate::agent::scan::{imax, pslot, hash_pslot};
use crate::agent::common::msort::{pairs, desc, sort_range, lemma_pairs_frame, lemma_pairs_push, lemma_pairs_split};
use crate::agent::common::ksort::{asc_k, sort_range_k};
use crate::agent::filter::{Sorted, ms_all};
use crate::agent::common::msort::copy_range;
use crate::agent::kmerge::cat_views;
use crate::agent::hagg::{hash_groups, same_groups};

verus! {

/// The partition of key `k` among `2^lg` partitions.
pub open spec fn pid(k: i64, lg: u64) -> int {
    pslot(k, (64 - lg) as u64)
}

/// The entries of `s` in partition `p`, in order.
pub open spec fn part_of(s: Seq<(int, int)>, p: int, lg: u64) -> Seq<(int, int)>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else if pid(s.last().1 as i64, lg) == p {
        part_of(s.drop_last(), p, lg).push(s.last())
    } else {
        part_of(s.drop_last(), p, lg)
    }
}

/// An entry with key `key` is in partition `p` of `src` exactly when `src` has one and `key` belongs to `p`.
pub proof fn lemma_part_has(src: Seq<(int, int)>, p: int, lg: u64, key: int)
    requires i64::MIN <= key <= i64::MAX,
    ensures
        (exists|j: int| 0 <= j < part_of(src, p, lg).len() && #[trigger] part_of(src, p, lg)[j].1 == key)
            == ((exists|i: int| 0 <= i < src.len() && #[trigger] src[i].1 == key) && pid(key as i64, lg) == p),
    decreases src.len(),
{
    if src.len() > 0 {
        let d = src.drop_last();
        let e = src.last();
        lemma_part_has(d, p, lg, key);
        let pd = part_of(d, p, lg);
        let ps = part_of(src, p, lg);
        if exists|i: int| 0 <= i < d.len() && #[trigger] d[i].1 == key {
            let i = choose|i: int| 0 <= i < d.len() && #[trigger] d[i].1 == key;
            assert(src[i] == d[i]);
        }
        if exists|i: int| 0 <= i < src.len() && #[trigger] src[i].1 == key {
            let i = choose|i: int| 0 <= i < src.len() && #[trigger] src[i].1 == key;
            if i < d.len() { assert(d[i] == src[i]); }
        }
        if pid(e.1 as i64, lg) == p {
            assert(ps == pd.push(e));
            if exists|j: int| 0 <= j < pd.len() && #[trigger] pd[j].1 == key {
                let j = choose|j: int| 0 <= j < pd.len() && #[trigger] pd[j].1 == key;
                assert(ps[j] == pd[j]);
            }
            if exists|j: int| 0 <= j < ps.len() && #[trigger] ps[j].1 == key {
                let j = choose|j: int| 0 <= j < ps.len() && #[trigger] ps[j].1 == key;
                if j < pd.len() { assert(pd[j] == ps[j]); } else { assert(ps[j] == e); }
            }
            assert(ps[pd.len() as int] == e);
            assert(src[src.len() - 1] == e);
        } else {
            assert(ps == pd);
            assert(src[src.len() - 1] == e);
        }
    }
}

/// A partitioned list: partition `p` is `(v, k)[offs[p], offs[p + 1])`, the entries of `src` in partition `p`.
pub struct PartOut {
    pub v: Vec<i128>,
    pub k: Vec<i64>,
    pub n: usize,
    pub offs: Vec<usize>,
    pub src: Ghost<Seq<(int, int)>>,
}

/// The partitioned list's facts with `np = 2^lg` partitions.
pub open spec fn part_ok(o: PartOut, np: int, lg: u64) -> bool {
    &&& o.v@.len() == o.k@.len() && o.n <= o.v@.len()
    &&& o.offs@.len() == np + 1 && o.offs@[0] == 0 && o.offs@[np] == o.n
    &&& forall|p: int, q: int| 0 <= p <= q <= np ==> o.offs@[p] <= o.offs@[q]
    &&& forall|p: int| 0 <= p < np ==> pairs(o.v@, o.k@, o.offs@[p] as int, o.offs@[p + 1] as int) == part_of(o.src@, p, lg)
}

/// Every key of `s` is an `i64`.
pub open spec fn keys_i64(s: Seq<(int, int)>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> i64::MIN <= #[trigger] s[i].1 <= i64::MAX
}

/// The number of entries of `s` in the partitions below `r`.
pub open spec fn psum(s: Seq<(int, int)>, r: int, lg: u64) -> int
    decreases r,
{
    if r <= 0 { 0 } else { psum(s, r - 1, lg) + part_of(s, r - 1, lg).len() }
}

/// One more entry: its partition gains it.
pub proof fn lemma_part_push(s: Seq<(int, int)>, e: (int, int), p: int, lg: u64)
    ensures part_of(s.push(e), p, lg) == if pid(e.1 as i64, lg) == p { part_of(s, p, lg).push(e) } else { part_of(s, p, lg) },
{
    assert(s.push(e).drop_last() =~= s);
    assert(s.push(e).last() == e);
}

/// `psum` after one more entry.
pub proof fn lemma_psum_push(s: Seq<(int, int)>, e: (int, int), r: int, lg: u64)
    ensures psum(s.push(e), r, lg) == psum(s, r, lg) + if 0 <= pid(e.1 as i64, lg) < r { 1int } else { 0int },
    decreases r,
{
    if r > 0 {
        lemma_psum_push(s, e, r - 1, lg);
        lemma_part_push(s, e, r - 1, lg);
    }
}

/// A partition index is below `2^lg`.
pub proof fn lemma_pid_range(k: i64, lg: u64)
    requires 1 <= lg <= 24,
    ensures 0 <= pid(k, lg) < (1u64 << lg) as int,
{
    crate::agent::scan::lemma_slot_bucket(k, lg);
}

/// All partitions together hold every entry.
pub proof fn lemma_psum_all(s: Seq<(int, int)>, lg: u64)
    requires 1 <= lg <= 24,
    ensures psum(s, (1u64 << lg) as int, lg) == s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        let d = s.drop_last();
        let e = s.last();
        let np = (1u64 << lg) as int;
        lemma_psum_all(d, lg);
        assert(psum(d, np, lg) == d.len());
        lemma_pid_range(e.1 as i64, lg);
        assert(0 <= pid(e.1 as i64, lg) < np);
        lemma_psum_push(d, e, np, lg);
        assert(d.push(e) =~= s);
        assert(psum(d.push(e), np, lg) == psum(d, np, lg) + 1);
        assert(psum(s, np, lg) == psum(d.push(e), np, lg));
        assert(s.len() == d.len() + 1);
    } else {
        lemma_psum_empty(s, (1u64 << lg) as int, lg);
    }
}

/// No entry, no count.
pub proof fn lemma_psum_empty(s: Seq<(int, int)>, r: int, lg: u64)
    requires s.len() == 0,
    ensures psum(s, r, lg) == 0,
    decreases r,
{
    if r > 0 {
        lemma_psum_empty(s, r - 1, lg);
    }
}

/// `psum` does not decrease.
pub proof fn lemma_psum_mono(s: Seq<(int, int)>, a: int, b: int, lg: u64)
    requires 0 <= a <= b,
    ensures psum(s, a, lg) <= psum(s, b, lg),
    decreases b - a,
{
    if b > a {
        lemma_psum_mono(s, a, b - 1, lg);
    }
}

/// A prefix has at most as many entries in each partition.
pub proof fn lemma_part_prefix(s: Seq<(int, int)>, i: int, p: int, lg: u64)
    requires 0 <= i <= s.len(),
    ensures part_of(s.take(i), p, lg).len() <= part_of(s, p, lg).len(),
    decreases s.len() - i,
{
    if i < s.len() {
        lemma_part_prefix(s, i + 1, p, lg);
        assert(s.take(i + 1) =~= s.take(i).push(s[i]));
        lemma_part_push(s.take(i), s[i], p, lg);
    } else {
        assert(s.take(i) =~= s);
    }
}

/// A partition has at most as many entries as the list.
pub proof fn lemma_part_len(s: Seq<(int, int)>, p: int, lg: u64)
    ensures part_of(s, p, lg).len() <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_part_len(s.drop_last(), p, lg);
    }
}

/// Partition one list into `np = 2^lg` partitions (the task allocates the targets, of the list's length, and the
/// offsets and cursors, `np + 1` each).
pub struct PartTask {
    pub list: Sorted,
    pub lg: u64,
    pub np: usize,
}

impl WorkerTask for PartTask {
    type Output = PartOut;

    open spec fn pre(&self) -> bool {
        &&& self.list.wf()
        &&& 1 <= self.lg <= 24 && self.np == (1u64 << self.lg) as int
    }

    open spec fn post(&self, out: PartOut) -> bool {
        &&& part_ok(out, self.np as int, self.lg)
        &&& out.src@ == self.list.view()
    }

    fn declared_rows(&self) -> (u64, u64) {
        (0, self.list.n as u64)
    }

    fn run(self) -> (out: PartOut) {
        let PartTask { list, lg, np } = self;
        let Sorted { v, k, n } = list;
        let ghost inp = pairs(v@, k@, 0, n as int);
        proof {
            assert((1u64 << lg) <= 0x100_0000u64) by (bit_vector) requires 1 <= lg <= 24;
        }
        // the task's buffers: the targets (one slot per entry), the offsets and the cursors (zero counts)
        let mut ov: Vec<i128> = vec![0i128; n];
        let mut ok: Vec<i64> = vec![0i64; n];
        let mut offs: Vec<usize> = vec![0usize; np + 1];
        let mut pos: Vec<usize> = vec![0usize; np + 1];
        let shift: u64 = 64 - lg;
        let olen = ov.len();
        proof {
            assert(inp.take(0) =~= Seq::<(int, int)>::empty());
            assert forall|q: int| 0 <= q < np implies #[trigger] part_of(inp.take(0), q, lg).len() == pos@[q + 1] by {}
        }
        // counts: pos[q + 1] is the number of entries of partition q
        let mut i: usize = 0;
        while i < n
            invariant
                n <= v@.len(), v@.len() == k@.len(), inp == pairs(v@, k@, 0, n as int),
                1 <= lg <= 24, np == (1u64 << lg) as int, np <= 0x100_0000, shift == 64 - lg,
                pos@.len() == np + 1, i <= n,
                forall|q: int| 0 <= q < np ==> #[trigger] part_of(inp.take(i as int), q, lg).len() == pos@[q + 1],
            decreases n - i,
        {
            let key = k[i];
            let p = hash_pslot(key, shift) as usize;
            let ghost e = (v@[i as int] as int, key as int);
            proof {
                lemma_pid_range(key, lg);
                assert(inp[i as int] == e);
                assert(inp.take(i + 1) =~= inp.take(i as int).push(e));
                assert((key as int) as i64 == key);
                lemma_part_len(inp.take(i as int), p as int, lg);
            }
            let c = pos[p + 1];
            let ghost pos0 = pos@;
            pos[p + 1] = c + 1;
            proof {
                assert forall|q: int| 0 <= q < np implies #[trigger] part_of(inp.take(i + 1), q, lg).len() == pos@[q + 1] by {
                    lemma_part_push(inp.take(i as int), e, q, lg);
                    if q != p { assert(pos@[q + 1] == pos0[q + 1]); }
                }
            }
            i = i + 1;
        }
        proof {
            assert(inp.take(n as int) =~= inp);
            lemma_psum_all(inp, lg);
        }
        // offsets, and the write cursors
        offs[0] = 0;
        let mut r: usize = 0;
        while r < np
            invariant
                n <= v@.len(), v@.len() == k@.len(), inp == pairs(v@, k@, 0, n as int),
                1 <= lg <= 24, np == (1u64 << lg) as int, np <= 0x100_0000, psum(inp, np as int, lg) == n,
                pos@.len() == np + 1, offs@.len() == np + 1, r <= np,
                forall|x: int| 0 <= x <= r ==> #[trigger] offs@[x] == psum(inp, x, lg),
                forall|x: int| 0 <= x < r ==> #[trigger] pos@[x] == offs@[x],
                forall|q: int| r <= q < np ==> #[trigger] part_of(inp, q, lg).len() == pos@[q + 1],
            decreases np - r,
        {
            proof {
                lemma_psum_mono(inp, r + 1, np as int, lg);
                assert(part_of(inp, r as int, lg).len() == pos@[r + 1]);
            }
            let o = offs[r];
            let c = pos[r + 1];
            let ghost offs0 = offs@;
            let ghost pos0 = pos@;
            offs[r + 1] = o + c;
            pos[r] = o;
            proof {
                assert forall|x: int| 0 <= x <= r + 1 implies #[trigger] offs@[x] == psum(inp, x, lg) by {
                    if x <= r { assert(offs@[x] == offs0[x]); }
                }
                assert forall|x: int| 0 <= x < r + 1 implies #[trigger] pos@[x] == offs@[x] by {
                    if x < r { assert(pos@[x] == pos0[x] && offs@[x] == offs0[x]); }
                }
                assert forall|q: int| r + 1 <= q < np implies #[trigger] part_of(inp, q, lg).len() == pos@[q + 1] by {
                    assert(pos@[q + 1] == pos0[q + 1]);
                }
            }
            r = r + 1;
        }
        let ghost offv = offs@;
        proof {
            assert forall|a: int, b: int| 0 <= a <= b <= np implies offv[a] <= offv[b] by {
                lemma_psum_mono(inp, a, b, lg);
            }
            assert(inp.take(0) =~= Seq::<(int, int)>::empty());
            assert forall|q: int| 0 <= q < np implies #[trigger] pos@[q] == offv[q] + part_of(inp.take(0), q, lg).len()
                && pairs(ov@, ok@, offv[q] as int, pos@[q] as int) == part_of(inp.take(0), q, lg) by {
                assert(pairs(ov@, ok@, offv[q] as int, offv[q] as int) =~= Seq::<(int, int)>::empty());
            }
        }
        // scatter: entry i goes to the cursor of its partition
        let mut i: usize = 0;
        while i < n
            invariant
                n <= v@.len(), v@.len() == k@.len(), inp == pairs(v@, k@, 0, n as int),
                1 <= lg <= 24, np == (1u64 << lg) as int, np <= 0x100_0000, shift == 64 - lg,
                pos@.len() == np + 1, offs@ == offv, offv.len() == np + 1, i <= n,
                olen == ov@.len(), ov@.len() == ok@.len(), ov@.len() >= n,
                offv[np as int] == n, offv[0] == 0,
                forall|a: int, b: int| 0 <= a <= b <= np ==> offv[a] <= offv[b],
                forall|q: int| 0 <= q < np ==> #[trigger] part_of(inp, q, lg).len() == offv[q + 1] - offv[q],
                forall|q: int| 0 <= q < np ==> #[trigger] pos@[q] == offv[q] + part_of(inp.take(i as int), q, lg).len()
                    && pairs(ov@, ok@, offv[q] as int, pos@[q] as int) == part_of(inp.take(i as int), q, lg),
            decreases n - i,
        {
            let key = k[i];
            let p = hash_pslot(key, shift) as usize;
            let ghost e = (v@[i as int] as int, key as int);
            proof {
                lemma_pid_range(key, lg);
                assert(inp[i as int] == e);
                assert(inp.take(i + 1) =~= inp.take(i as int).push(e));
                assert((key as int) as i64 == key);
                lemma_part_push(inp.take(i as int), e, p as int, lg);
                lemma_part_prefix(inp, i + 1, p as int, lg);
                assert(pos@[p as int] < offv[p + 1]);
                assert(offv[p + 1] <= offv[np as int]);
            }
            let o = pos[p];
            let ghost ov0 = ov@;
            let ghost ok0 = ok@;
            let ghost pos0 = pos@;
            ov[o] = v[i];
            ok[o] = key;
            pos[p] = o + 1;
            proof {
                assert forall|q: int| 0 <= q < np implies #[trigger] pos@[q] == offv[q] + part_of(inp.take(i + 1), q, lg).len()
                    && pairs(ov@, ok@, offv[q] as int, pos@[q] as int) == part_of(inp.take(i + 1), q, lg) by {
                    lemma_part_push(inp.take(i as int), e, q, lg);
                    if q != p {
                        assert(pos@[q] == pos0[q]);
                        assert(pos0[q] <= offv[q + 1]) by {
                            lemma_part_prefix(inp, i as int, q, lg);
                        }
                        if q < p {
                            assert(offv[q + 1] <= offv[p as int]);
                        } else {
                            assert(offv[p + 1] <= offv[q]);
                        }
                        lemma_pairs_frame(ov0, ok0, ov@, ok@, offv[q] as int, pos0[q] as int);
                    } else {
                        lemma_pairs_frame(ov0, ok0, ov@, ok@, offv[q] as int, o as int);
                        lemma_pairs_push(ov@, ok@, offv[q] as int, o as int);
                    }
                }
            }
            i = i + 1;
        }
        let out = PartOut { v: ov, k: ok, n, offs, src: Ghost(inp) };
        proof {
            assert(inp.take(n as int) =~= inp);
            assert forall|q: int| 0 <= q < np implies pairs(out.v@, out.k@, out.offs@[q] as int, out.offs@[q + 1] as int)
                == part_of(out.src@, q, lg) by {
                assert(pos@[q] == offv[q + 1]);
            }
        }
        out
    }
}

/// Copy pairs `[lo, hi)` of `(sv, sk)` to `[off, off + hi - lo)` of `(dv, dk)`.
fn copy_part(sv: &Vec<i128>, sk: &Vec<i64>, lo: usize, hi: usize, dv: &mut Vec<i128>, dk: &mut Vec<i64>, off: usize)
    requires
        lo <= hi <= sv@.len(), hi <= sk@.len(), off + (hi - lo) <= old(dv)@.len(), old(dv)@.len() == old(dk)@.len(),
    ensures
        final(dv)@.len() == old(dv)@.len(), final(dk)@.len() == old(dk)@.len(),
        pairs(final(dv)@, final(dk)@, off as int, off + (hi - lo)) == pairs(sv@, sk@, lo as int, hi as int),
        forall|i: int| 0 <= i < final(dv)@.len() && !(off <= i < off + (hi - lo)) ==> final(dv)@[i] == old(dv)@[i] && final(dk)@[i] == old(dk)@[i],
    no_unwind
{
    let ghost dv0 = dv@;
    let ghost dk0 = dk@;
    let dl = dv.len();
    let mut q = lo;
    while q < hi
        invariant
            dl == dv@.len(),
            lo <= q <= hi <= sv@.len(), hi <= sk@.len(), off + (hi - lo) <= dv@.len(), dv@.len() == dk@.len(),
            dv@.len() == dv0.len(), dk@.len() == dk0.len(),
            forall|x: int| lo <= x < q ==> dv@[off + x - lo] == sv@[x] && dk@[off + x - lo] == sk@[x],
            forall|x: int| 0 <= x < dv@.len() && !(off <= x < off + (q - lo)) ==> dv@[x] == dv0[x] && dk@[x] == dk0[x],
        decreases hi - q,
    {
        let o = off + (q - lo);
        dv[o] = sv[q];
        dk[o] = sk[q];
        q = q + 1;
    }
    assert(pairs(dv@, dk@, off as int, off + (hi - lo)) =~= pairs(sv@, sk@, lo as int, hi as int));
}

/// Key `key` is an `i64` whose partition is in `[p0, p1)`.
pub open spec fn in_parts(key: int, p0: int, p1: int, lg: u64) -> bool {
    &&& i64::MIN <= key <= i64::MAX
    &&& p0 <= pid(key as i64, lg) < p1
}

/// A partition keeps a key's sum and presence when the key belongs to it, and has none of it otherwise; its mass is
/// at most the list's.
pub proof fn lemma_part_sum(s: Seq<(int, int)>, p: int, lg: u64, key: int)
    requires keys_i64(s),
    ensures
        rs_sum(part_of(s, p, lg), key) == if in_parts(key, p, p + 1, lg) { rs_sum(s, key) } else { 0 },
        rs_has(part_of(s, p, lg), key) == (in_parts(key, p, p + 1, lg) && rs_has(s, key)),
        rs_abs(part_of(s, p, lg)) <= rs_abs(s),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(!rs_has(s, key));
    } else {
        let d = s.drop_last();
        let e = s.last();
        assert(keys_i64(d)) by {
            assert forall|i: int| 0 <= i < d.len() implies i64::MIN <= #[trigger] d[i].1 <= i64::MAX by { assert(d[i] == s[i]); }
        }
        lemma_part_sum(d, p, lg, key);
        assert(d.push(e) =~= s);
        lemma_part_push(d, e, p, lg);
        lemma_rs_push(d, e, key);
        lemma_abs_push(d, e);
        assert(s[s.len() - 1] == e);
        assert((e.1 as i64) as int == e.1);
        if pid(e.1 as i64, lg) == p {
            lemma_rs_push(part_of(d, p, lg), e, key);
            lemma_abs_push(part_of(d, p, lg), e);
        }
        if rs_has(s, key) && !in_parts(key, p, p + 1, lg) {
            if e.1 == key {
                assert(pid(e.1 as i64, lg) != p);
            }
        }
    }
}

/// The sources of the first `t` partitioned lists, concatenated.
pub open spec fn cat_src(ps: Seq<PartOut>, t: int) -> Seq<(int, int)>
    decreases t,
{
    if t <= 0 { Seq::empty() } else { cat_src(ps, t - 1) + ps[t - 1].src@ }
}

/// Partition `p` of list `i`.
pub open spec fn pslice(ps: Seq<PartOut>, i: int, p: int) -> Seq<(int, int)> {
    pairs(ps[i].v@, ps[i].k@, ps[i].offs@[p] as int, ps[i].offs@[p + 1] as int)
}

/// Partition `p` of the first `t` lists, in list order.
pub open spec fn bseq(ps: Seq<PartOut>, p: int, t: int) -> Seq<(int, int)>
    decreases t,
{
    if t <= 0 { Seq::empty() } else { bseq(ps, p, t - 1) + pslice(ps, t - 1, p) }
}

/// The number of entries of partitions `[0, r)` of the first `t` lists.
pub open spec fn colsum(ps: Seq<PartOut>, r: int, t: int) -> int
    decreases r,
{
    if r <= 0 { 0 } else { colsum(ps, r - 1, t) + bseq(ps, r - 1, t).len() }
}

/// Every list is partitioned into `2^lg` partitions and has `i64` keys.
pub open spec fn parts_ok(ps: Seq<PartOut>, lg: u64) -> bool {
    &&& 1 <= lg <= 24
    &&& forall|t: int| 0 <= t < ps.len() ==> part_ok(#[trigger] ps[t], (1u64 << lg) as int, lg) && keys_i64(ps[t].src@)
}

/// Partition `p` of the first `t` lists has the sums and keys of their concatenation for the keys of `p`, none
/// other, at most its mass and at most its length.
pub proof fn lemma_bseq(ps: Seq<PartOut>, p: int, t: int, lg: u64)
    requires parts_ok(ps, lg), 0 <= p < (1u64 << lg) as int, 0 <= t <= ps.len(),
    ensures
        forall|key: int| #[trigger] rs_sum(bseq(ps, p, t), key) == if in_parts(key, p, p + 1, lg) { rs_sum(cat_src(ps, t), key) } else { 0 },
        forall|key: int| #[trigger] rs_has(bseq(ps, p, t), key) == (in_parts(key, p, p + 1, lg) && rs_has(cat_src(ps, t), key)),
        rs_abs(bseq(ps, p, t)) <= rs_abs(cat_src(ps, t)),
        bseq(ps, p, t).len() <= cat_src(ps, t).len(),
    decreases t,
{
    if t > 0 {
        lemma_bseq(ps, p, t - 1, lg);
        let o = ps[t - 1];
        assert(part_ok(o, (1u64 << lg) as int, lg) && keys_i64(o.src@));
        assert(pslice(ps, t - 1, p) == part_of(o.src@, p, lg));
        let a = bseq(ps, p, t - 1);
        let c = cat_src(ps, t - 1);
        assert forall|key: int| #[trigger] rs_sum(bseq(ps, p, t), key) == if in_parts(key, p, p + 1, lg) { rs_sum(cat_src(ps, t), key) } else { 0 } by {
            lemma_rs_concat(a, part_of(o.src@, p, lg), key);
            lemma_rs_concat(c, o.src@, key);
            lemma_part_sum(o.src@, p, lg, key);
        }
        assert forall|key: int| #[trigger] rs_has(bseq(ps, p, t), key) == (in_parts(key, p, p + 1, lg) && rs_has(cat_src(ps, t), key)) by {
            lemma_rs_concat(a, part_of(o.src@, p, lg), key);
            lemma_rs_concat(c, o.src@, key);
            lemma_part_sum(o.src@, p, lg, key);
        }
        lemma_part_sum(o.src@, p, lg, 0);
        lemma_abs_concat(a, part_of(o.src@, p, lg));
        lemma_abs_concat(c, o.src@);
        lemma_part_len(o.src@, p, lg);
    }
}

/// One more list adds its partition counts.
pub proof fn lemma_colsum_step(ps: Seq<PartOut>, r: int, t: int, lg: u64)
    requires parts_ok(ps, lg), 0 <= r <= (1u64 << lg) as int, 0 <= t < ps.len(),
    ensures colsum(ps, r, t + 1) == colsum(ps, r, t) + psum(ps[t].src@, r, lg),
    decreases r,
{
    if r > 0 {
        lemma_colsum_step(ps, r - 1, t, lg);
        assert(part_ok(ps[t], (1u64 << lg) as int, lg));
        assert(pslice(ps, t, r - 1) == part_of(ps[t].src@, r - 1, lg));
    }
}

/// All partitions of the first `t` lists hold all their entries.
pub proof fn lemma_colsum_all(ps: Seq<PartOut>, t: int, lg: u64)
    requires parts_ok(ps, lg), 0 <= t <= ps.len(),
    ensures colsum(ps, (1u64 << lg) as int, t) == cat_src(ps, t).len(),
    decreases t,
{
    if t <= 0 {
        lemma_colsum_zero(ps, (1u64 << lg) as int, lg);
    } else {
        lemma_colsum_all(ps, t - 1, lg);
        lemma_colsum_step(ps, (1u64 << lg) as int, t - 1, lg);
        lemma_psum_all(ps[t - 1].src@, lg);
    }
}

/// No list, no entry.
pub proof fn lemma_colsum_zero(ps: Seq<PartOut>, r: int, lg: u64)
    ensures colsum(ps, r, 0) == 0,
    decreases r,
{
    if r > 0 {
        lemma_colsum_zero(ps, r - 1, lg);
    }
}

/// `colsum` does not decrease with the partition bound.
pub proof fn lemma_colsum_mono(ps: Seq<PartOut>, a: int, b: int, t: int)
    requires 0 <= a <= b,
    ensures colsum(ps, a, t) <= colsum(ps, b, t),
    decreases b - a,
{
    if b > a {
        lemma_colsum_mono(ps, a, b - 1, t);
    }
}

/// The partitions `[p0, p1)` of every partitioned list: their groups above `thr`, sorted by sum, descending.
/// The task allocates its buffers of `m` pairs (the partitions' total size) and its hash table (`hagg`: keys, sums,
/// epochs, `tl` slots, `2^tlg` home slots; live slots in `ord`).
pub struct PBucketTask {
    pub parts: Arc<Vec<PartOut>>,
    pub p0: usize,
    pub p1: usize,
    pub thr: i128,
    pub m: usize,
    pub lg: u64,
    pub tl: usize,
    pub tlg: u64,
}

/// A bucket's result: the passing groups sorted by sum, and (ghost) all its groups.
pub struct PBucketOut {
    pub list: Sorted,
    pub groups: Ghost<Seq<(int, int)>>,
}

impl PBucketTask {
    /// What the task needs.
    pub open spec fn ready(&self) -> bool {
        let ps = (*self.parts)@;
        &&& parts_ok(ps, self.lg)
        &&& self.p0 <= self.p1 <= (1u64 << self.lg) as int
        &&& rs_abs(cat_src(ps, ps.len() as int)) <= imax()
        &&& self.m == colsum(ps, self.p1 as int, ps.len() as int) - colsum(ps, self.p0 as int, ps.len() as int)
        &&& 1 <= self.tlg <= 40
    }

    /// The groups of the keys of partitions `[p0, p1)`, those above the threshold sorted by sum.
    pub open spec fn done(&self, out: PBucketOut) -> bool {
        let ps = (*self.parts)@;
        let rr = cat_src(ps, ps.len() as int);
        let g = out.groups@;
        &&& out.list.wf() && desc(out.list.view())
        &&& out.list.view().to_multiset() == above(g, self.thr as int).to_multiset()
        &&& distinct(g)
        &&& forall|q: int| 0 <= q < g.len() ==> in_parts(#[trigger] g[q].1, self.p0 as int, self.p1 as int, self.lg)
        &&& forall|key: int| #[trigger] rs_sum(g, key) == if in_parts(key, self.p0 as int, self.p1 as int, self.lg) { rs_sum(rr, key) } else { 0 }
        &&& forall|key: int| #[trigger] rs_has(g, key) == (in_parts(key, self.p0 as int, self.p1 as int, self.lg) && rs_has(rr, key))
    }
}

impl WorkerTask for PBucketTask {
    type Output = PBucketOut;

    open spec fn pre(&self) -> bool {
        self.ready()
    }

    open spec fn post(&self, out: PBucketOut) -> bool {
        self.done(out)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.p0 as u64, self.p1 as u64)
    }

    fn run(self) -> (out: PBucketOut) {
        broadcast use vstd::multiset::group_multiset_axioms, vstd::seq_lib::group_to_multiset_ensures;
        let ghost task = self;
        let PBucketTask { parts, p0, p1, thr, m, lg, tl, tlg } = self;
        let ps: &Vec<PartOut> = &*parts;
        let ghost psv = ps@;
        let nl = ps.len();
        let ghost np = (1u64 << lg) as int;
        let ghost rr = cat_src(psv, nl as int);
        // the task's buffers: one partition's entries (`av`, `ak`), sort scratch, the bucket's output, and the hash
        // table (epochs 0: no live slot)
        let mut av: Vec<i128> = vec![0i128; m];
        let mut ak: Vec<i64> = vec![0i64; m];
        let mut bv: Vec<i128> = vec![0i128; m];
        let mut bk: Vec<i64> = vec![0i64; m];
        let mut ov: Vec<i128> = vec![0i128; m];
        let mut ok: Vec<i64> = vec![0i64; m];
        let mut tk: Vec<i64> = vec![0i64; tl];
        let mut ts: Vec<i128> = vec![0i128; tl];
        let mut te: Vec<u32> = vec![0u32; tl];
        let mut ord: Vec<usize> = vec![0usize; m];
        let mut ep: u32 = 1;
        let cap = av.len();
        let mut fo: usize = 0;
        let ghost mut gacc: Seq<(int, int)> = Seq::empty();
        proof {
            assert(pairs(ov@, ok@, 0, 0) =~= Seq::<(int, int)>::empty());
            assert(above(gacc, thr as int) =~= Seq::<(int, int)>::empty());
            assert((1u64 << lg) <= 0x100_0000u64) by (bit_vector) requires 1 <= lg <= 24;
        }
        let mut p = p0;
        while p < p1
            invariant
                ps@ == psv, nl == psv.len(), parts_ok(psv, lg), p0 <= p <= p1, p1 <= np, np == (1u64 << lg) as int,
                np <= 0x100_0000,
                rr == cat_src(psv, nl as int), rs_abs(rr) <= imax(),
                cap == av@.len(), ak@.len() == cap, bv@.len() == cap, bk@.len() == cap, ov@.len() == cap, ok@.len() == cap,
                tk@.len() == te@.len(), ts@.len() == te@.len(), ord@.len() == cap, 1 <= tlg <= 40,
                ep as int == p - p0 + 1, forall|s: int| 0 <= s < te@.len() ==> #[trigger] te@[s] < ep,
                m == colsum(psv, p1 as int, nl as int) - colsum(psv, p0 as int, nl as int), m <= cap,
                fo <= colsum(psv, p as int, nl as int) - colsum(psv, p0 as int, nl as int),
                pairs(ov@, ok@, 0, fo as int) == above(gacc, thr as int),
                distinct(gacc),
                forall|q: int| 0 <= q < gacc.len() ==> in_parts(#[trigger] gacc[q].1, p0 as int, p as int, lg),
                forall|key: int| #[trigger] rs_sum(gacc, key) == if in_parts(key, p0 as int, p as int, lg) { rs_sum(rr, key) } else { 0 },
                forall|key: int| #[trigger] rs_has(gacc, key) == (in_parts(key, p0 as int, p as int, lg) && rs_has(rr, key)),
            decreases p1 - p,
        {
            proof {
                lemma_colsum_mono(psv, p + 1, p1 as int, nl as int);
                lemma_colsum_mono(psv, p0 as int, p as int, nl as int);
                lemma_bseq(psv, p as int, nl as int, lg);
            }
            // partition p of every list, in list order
            let mut mp: usize = 0;
            let mut t: usize = 0;
            proof {
                assert(pairs(av@, ak@, 0, 0) =~= bseq(psv, p as int, 0));
            }
            while t < nl
                invariant
                    ps@ == psv, nl == psv.len(), parts_ok(psv, lg), p < p1, p1 <= np, np == (1u64 << lg) as int,
                    cap == av@.len(), ak@.len() == cap, t <= nl,
                    bseq(psv, p as int, nl as int).len() <= cap,
                    mp == bseq(psv, p as int, t as int).len(),
                    pairs(av@, ak@, 0, mp as int) == bseq(psv, p as int, t as int),
                decreases nl - t,
            {
                let l = &ps[t];
                proof {
                    assert(part_ok(*l, np, lg));
                    assert(l.offs@[p as int] <= l.offs@[p + 1] <= l.offs@[np]);
                    lemma_bseq_len_mono(psv, p as int, t + 1, nl as int);
                }
                let lo = l.offs[p];
                let hi = l.offs[p + 1];
                let ghost av0 = av@;
                let ghost ak0 = ak@;
                copy_part(&l.v, &l.k, lo, hi, &mut av, &mut ak, mp);
                proof {
                    lemma_pairs_frame(av0, ak0, av@, ak@, 0, mp as int);
                    lemma_pairs_split(av@, ak@, 0, mp as int, mp + (hi - lo));
                    assert(pslice(psv, t as int, p as int) == pairs(l.v@, l.k@, lo as int, hi as int));
                }
                mp = mp + (hi - lo);
                t = t + 1;
            }
            let ghost b = bseq(psv, p as int, nl as int);
            proof {
                lemma_bseq(psv, p as int, nl as int, lg);
            }
            // the groups: by hash; by key order when the hash gives up (see `hagg`)
            proof {
                assert(pairs(av@, ak@, 0, mp as int) == b);
            }
            let budget = if mp <= usize::MAX / 16 { mp * 8 + 64 } else { usize::MAX };
            let hr = hash_groups(&mut av, &mut ak, mp, &mut tk, &mut ts, &mut te, &mut ord, ep, tlg, budget);
            proof {
                assert((ep as int) < 0x100_0002);
            }
            ep = ep + 1;
            let g = match hr {
                Some(g) => g,
                None => {
                    let in_order = is_asc(&av, &ak, mp);
                    if !in_order {
                        sort_range_k(&mut av, &mut ak, &mut bv, &mut bk, 0, mp);
                    }
                    let ghost sorted = pairs(av@, ak@, 0, mp as int);
                    proof {
                        assert(asc_k(sorted) && sorted.to_multiset() == b.to_multiset());
                        lemma_rs_perm(b, sorted);
                    }
                    let g = combine_runs(&mut av, &mut ak, mp);
                    proof {
                        let gq = pairs(av@, ak@, 0, g as int);
                        lemma_strict_distinct(gq);
                        assert forall|key: int| #[trigger] rs_sum(gq, key) == rs_sum(b, key) by {
                            assert(rs_sum(gq, key) == rs_sum(sorted, key));
                        }
                        assert forall|key: int| #[trigger] rs_has(gq, key) == rs_has(b, key) by {
                            assert(rs_has(gq, key) == rs_has(sorted, key));
                        }
                    }
                    g
                },
            };
            let ghost gp = pairs(av@, ak@, 0, g as int);
            proof {
                assert(distinct(gp) && same_groups(gp, b));
                assert forall|s: int| 0 <= s < te@.len() implies #[trigger] te@[s] < ep by {}
            }
            let f = keep_above(&mut av, &mut ak, g, thr);
            proof {
                lemma_above_len(gp, thr as int);
            }
            // append to the bucket's output
            let ghost ov0 = ov@;
            let ghost ok0 = ok@;
            copy_part(&av, &ak, 0, f, &mut ov, &mut ok, fo);
            proof {
                lemma_pairs_frame(ov0, ok0, ov@, ok@, 0, fo as int);
                lemma_pairs_split(ov@, ok@, 0, fo as int, fo + f);
                lemma_above_concat(gacc, gp, thr as int);
                assert forall|q: int| 0 <= q < gp.len() implies in_parts(#[trigger] gp[q].1, p as int, p + 1, lg) by {
                    assert(rs_has(gp, gp[q].1));
                    assert(rs_has(b, gp[q].1));
                }
                let g2 = gacc + gp;
                assert forall|i: int, j: int| 0 <= i < g2.len() && 0 <= j < g2.len() && i != j
                    implies (#[trigger] g2[i]).1 != (#[trigger] g2[j]).1 by {
                    if i < gacc.len() && j < gacc.len() {
                        assert(g2[i] == gacc[i] && g2[j] == gacc[j]);
                    } else if i >= gacc.len() && j >= gacc.len() {
                        assert(g2[i] == gp[i - gacc.len()] && g2[j] == gp[j - gacc.len()]);
                    } else if i < gacc.len() {
                        assert(g2[i] == gacc[i] && g2[j] == gp[j - gacc.len()]);
                        assert(in_parts(gacc[i].1, p0 as int, p as int, lg));
                        assert(in_parts(gp[j - gacc.len()].1, p as int, p + 1, lg));
                    } else {
                        assert(g2[j] == gacc[j] && g2[i] == gp[i - gacc.len()]);
                        assert(in_parts(gacc[j].1, p0 as int, p as int, lg));
                        assert(in_parts(gp[i - gacc.len()].1, p as int, p + 1, lg));
                    }
                }
                assert forall|q: int| 0 <= q < g2.len() implies in_parts(#[trigger] g2[q].1, p0 as int, p + 1, lg) by {
                    if q < gacc.len() { assert(g2[q] == gacc[q]); } else { assert(g2[q] == gp[q - gacc.len()]); }
                }
                assert forall|key: int| #[trigger] rs_sum(g2, key) == if in_parts(key, p0 as int, p + 1, lg) { rs_sum(rr, key) } else { 0 } by {
                    lemma_rs_concat(gacc, gp, key);
                    assert(rs_sum(gp, key) == rs_sum(b, key));
                }
                assert forall|key: int| #[trigger] rs_has(g2, key) == (in_parts(key, p0 as int, p + 1, lg) && rs_has(rr, key)) by {
                    lemma_rs_concat(gacc, gp, key);
                    assert(rs_has(gp, key) == rs_has(b, key));
                }
            }
            fo = fo + f;
            proof {
                gacc = gacc + gp;
            }
            p = p + 1;
        }
        let ghost passing = pairs(ov@, ok@, 0, fo as int);
        sort_range(&mut ov, &mut ok, &mut bv, &mut bk, 0, fo);
        let out = PBucketOut { list: Sorted { v: ov, k: ok, n: fo }, groups: Ghost(gacc) };
        proof {
            assert(out.list.view() == pairs(ov@, ok@, 0, fo as int));
        }
        out
    }
}

/// Partition `p` grows with the number of lists.
pub proof fn lemma_bseq_len_mono(ps: Seq<PartOut>, p: int, t: int, u: int)
    requires 0 <= t <= u,
    ensures bseq(ps, p, t).len() <= bseq(ps, p, u).len(),
    decreases u - t,
{
    if u > t {
        lemma_bseq_len_mono(ps, p, t, u - 1);
    }
}

/// Runs below which the partitioning runs on the calling thread, and runs per bucket task.
pub const PAR_RUNS: usize = 262_144;
pub const BUCKET_RUNS: usize = 131_072;

/// Group the lists (`total` runs in all) by hash partitions: per bucket of partitions the groups above `thr` sorted
/// by sum, descending, and (ghost) all groups: distinct keys, the sums and keys of the concatenated lists.
pub fn group_parts(lists: Vec<Sorted>, total: usize, thr: i128, workers: usize,
    dispatch: &mut Dispatch) -> (r: Result<(Vec<Sorted>, Ghost<Seq<(int, int)>>), WorkerFailure>)
    requires
        1 <= lists@.len() <= MAX_WORKERS, 1 <= workers <= MAX_WORKERS,
        forall|t: int| 0 <= t < lists@.len() ==> (#[trigger] lists@[t]).wf(),
        total == cat_views(lists@, lists@.len() as int).len(),
        rs_abs(cat_views(lists@, lists@.len() as int)) <= imax(),
    ensures
        r matches Ok((outs, g)) ==> {
            &&& outs@.len() >= 1
            &&& forall|i: int| 0 <= i < outs@.len() ==> (#[trigger] outs@[i]).wf() && desc(outs@[i].view())
            &&& ms_all(outs@) == above(g@, thr as int).to_multiset()
            &&& distinct(g@)
            &&& forall|key: int| #[trigger] rs_sum(g@, key) == rs_sum(cat_views(lists@, lists@.len() as int), key)
            &&& forall|key: int| #[trigger] rs_has(g@, key) == rs_has(cat_views(lists@, lists@.len() as int), key)
        },
{
    broadcast use vstd::multiset::group_multiset_axioms, vstd::seq_lib::group_to_multiset_ensures;
    let nl = lists.len();
    let ghost ls = lists@;
    let ghost all = cat_views(ls, nl as int);
    // tasks only where there is enough work for them
    let par = total >= PAR_RUNS && nl >= 2;
    let nb = if total / BUCKET_RUNS < 1 { 1 } else if total / BUCKET_RUNS < workers { total / BUCKET_RUNS } else { workers };
    // 2^lg partitions, about 2048 entries each (at most 2^10)
    let mut lg: u64 = 1;
    let mut npc: usize = 2;
    proof {
        assert((1u64 << 1u64) == 2u64) by (bit_vector);
    }
    while lg < 10 && npc * 2048 < total
        invariant 1 <= lg <= 10, npc as int == (1u64 << lg) as int, npc <= 1024,
        decreases 10 - lg,
    {
        proof {
            assert((1u64 << ((lg + 1) as u64)) == 2 * (1u64 << lg)) by (bit_vector) requires lg < 10;
            assert((1u64 << lg) <= 512u64) by (bit_vector) requires 1 <= lg < 10;
        }
        lg = lg + 1;
        npc = npc * 2;
    }
    let np: usize = npc;
    let mut tasks: Vec<PartTask> = Vec::new();
    let mut lists = lists;
    let mut t: usize = 0;
    while t < nl
        invariant
            t <= nl, nl == ls.len(), lists@.len() == nl - t, tasks@.len() == t,
            1 <= lg <= 10, np == (1u64 << lg) as int, np <= 1024,
            forall|i: int| 0 <= i < nl - t ==> #[trigger] lists@[i] == ls[i + t],
            forall|i: int| 0 <= i < ls.len() ==> (#[trigger] ls[i]).wf(),
            forall|i: int| 0 <= i < t ==> (#[trigger] tasks@[i]).pre() && tasks@[i].list == ls[i] && tasks@[i].lg == lg
                && tasks@[i].np == np,
        decreases nl - t,
    {
        let ghost lb = lists@;
        let l = lists.remove(0);
        proof {
            assert(l == ls[t as int]) by { assert(lb[0] == ls[0 + t]); }
            assert forall|i: int| 0 <= i < nl - (t + 1) implies #[trigger] lists@[i] == ls[i + (t + 1)] by {
                assert(lists@[i] == lb[i + 1]);
                assert(lb[i + 1] == ls[(i + 1) + t]);
            }
        }
        let task = PartTask { list: l, lg, np };
        let ghost t0 = tasks@;
        tasks.push(task);
        proof {
            assert forall|i: int| 0 <= i < t + 1 implies (#[trigger] tasks@[i]).pre() && tasks@[i].list == ls[i] && tasks@[i].lg == lg
                && tasks@[i].np == np by {
                if i < t { assert(tasks@[i] == t0[i]); }
            }
        }
        t = t + 1;
    }
    let ghost tg = tasks@;
    let parts = if !par {
        let mut tasks = tasks;
        let mut v: Vec<PartOut> = Vec::new();
        let mut t: usize = 0;
        while t < nl
            invariant
                t <= nl, tasks@.len() == nl - t, v@.len() == t, tg.len() == nl,
                forall|i: int| 0 <= i < nl - t ==> #[trigger] tasks@[i] == tg[i + t],
                forall|i: int| 0 <= i < t ==> tg[i].post(#[trigger] v@[i]),
                forall|i: int| 0 <= i < nl ==> (#[trigger] tg[i]).pre(),
            decreases nl - t,
        {
            let ghost tb = tasks@;
            let task = tasks.remove(0);
            proof {
                assert(task == tg[t as int]) by { assert(tb[0] == tg[0 + t]); }
                assert forall|i: int| 0 <= i < nl - (t + 1) implies #[trigger] tasks@[i] == tg[i + (t + 1)] by {
                    assert(tasks@[i] == tb[i + 1]);
                    assert(tb[i + 1] == tg[(i + 1) + t]);
                }
            }
            let o = task.run();
            let ghost v0 = v@;
            v.push(o);
            proof {
                assert forall|i: int| 0 <= i < t + 1 implies tg[i].post(#[trigger] v@[i]) by {
                    if i < t { assert(v@[i] == v0[i]); }
                }
            }
            t = t + 1;
        }
        v
    } else {
        match fork_join(dispatch, tasks) {
            Ok(o) => o,
            Err(e) => return Err(e),
        }
    };
    let ghost psv = parts@;
    proof {
        assert forall|i: int| 0 <= i < nl implies tg[i].post(#[trigger] psv[i]) by {}
        assert forall|i: int| 0 <= i < nl implies part_ok(#[trigger] psv[i], np as int, lg) && keys_i64(psv[i].src@)
            && psv[i].src@ == ls[i].view() by {
            assert(tg[i].post(psv[i]));
            assert forall|x: int| 0 <= x < psv[i].src@.len() implies i64::MIN <= #[trigger] psv[i].src@[x].1 <= i64::MAX by {
                assert(psv[i].src@[x].1 == ls[i].k@[x] as int);
            }
        }
        assert(parts_ok(psv, lg));
        lemma_cat_src_views(psv, ls, nl as int);
        lemma_colsum_all(psv, nl as int, lg);
    }
    // partition sizes, and buckets of consecutive partitions of about equal size
    let mut sizes: Vec<usize> = Vec::new();
    let mut p: usize = 0;
    while p < np
        invariant
            p <= np, np == (1u64 << lg) as int, np <= 1024, parts@ == psv, nl == psv.len(), parts_ok(psv, lg),
            colsum(psv, np as int, nl as int) == total,
            sizes@.len() == p,
            forall|q: int| 0 <= q < p ==> #[trigger] sizes@[q] == bseq(psv, q, nl as int).len(),
        decreases np - p,
    {
        let mut c: usize = 0;
        let mut t: usize = 0;
        proof {
            lemma_colsum_mono(psv, p + 1, np as int, nl as int);
            lemma_colsum_mono(psv, 0, p as int, nl as int);
        }
        while t < nl
            invariant
                t <= nl, p < np, np == (1u64 << lg) as int, parts@ == psv, nl == psv.len(), parts_ok(psv, lg),
                c == bseq(psv, p as int, t as int).len(), bseq(psv, p as int, nl as int).len() <= total,
            decreases nl - t,
        {
            let o = &parts[t];
            proof {
                assert(part_ok(*o, np as int, lg));
                assert(o.offs@[p as int] <= o.offs@[p + 1]);
                lemma_bseq_len_mono(psv, p as int, t + 1, nl as int);
            }
            c = c + (o.offs[p + 1] - o.offs[p]);
            t = t + 1;
        }
        sizes.push(c);
        p = p + 1;
    }
    let parts = Arc::new(parts);
    let per = total / nb;
    let mut tasks: Vec<PBucketTask> = Vec::new();
    let ghost mut bounds: Seq<(int, int)> = Seq::empty();
    let mut p0: usize = 0;
    let mut j: usize = 0;
    while j < nb
        invariant
            j <= nb, nb <= MAX_WORKERS, p0 <= np, np == (1u64 << lg) as int, np <= 1024,
            (*parts)@ == psv, nl == psv.len(), parts_ok(psv, lg), rs_abs(cat_src(psv, nl as int)) <= imax(),
            colsum(psv, np as int, nl as int) == total, sizes@.len() == np,
            forall|q: int| 0 <= q < np ==> #[trigger] sizes@[q] == bseq(psv, q, nl as int).len(),
            tasks@.len() == j, bounds.len() == j,
            forall|x: int| 0 <= x < j ==> (#[trigger] tasks@[x]).ready() && tasks@[x].thr == thr && tasks@[x].lg == lg
                && (*tasks@[x].parts)@ == psv && tasks@[x].p0 == bounds[x].0 && tasks@[x].p1 == bounds[x].1,
            j == 0 ==> p0 == 0,
            j > 0 ==> bounds[0].0 == 0 && bounds[j - 1].1 == p0,
            forall|x: int| 0 < x < j ==> #[trigger] bounds[x].0 == bounds[x - 1].1,
            j == nb ==> p0 == np,
        decreases nb - j,
    {
        let mut p1 = p0;
        let mut m: usize = 0;
        while p1 < np && (m < per || j + 1 == nb)
            invariant
                j < nb, p0 <= p1 <= np, np == (1u64 << lg) as int, np <= 1024, nl == psv.len(), parts_ok(psv, lg),
                colsum(psv, np as int, nl as int) == total, sizes@.len() == np,
                forall|q: int| 0 <= q < np ==> #[trigger] sizes@[q] == bseq(psv, q, nl as int).len(),
                m == colsum(psv, p1 as int, nl as int) - colsum(psv, p0 as int, nl as int),
            decreases np - p1,
        {
            proof {
                lemma_colsum_mono(psv, p1 + 1, np as int, nl as int);
                lemma_colsum_mono(psv, 0, p0 as int, nl as int);
                lemma_colsum_zero_r(psv, nl as int);
            }
            m = m + sizes[p1];
            p1 = p1 + 1;
        }
        // the hash table: at least 1.5 home slots per entry of the bucket's largest partition, and room past the
        // home slots for all of them
        let mut mx: usize = 0;
        let mut q = p0;
        while q < p1
            invariant p0 <= q <= p1, p1 <= np, sizes@.len() == np,
            decreases p1 - q,
        {
            if sizes[q] > mx {
                mx = sizes[q];
            }
            q = q + 1;
        }
        let want: u64 = if (mx as u64) < 0x1_0000_0000_0000u64 { mx as u64 + (mx as u64) / 2 } else { mx as u64 };
        let mut tlg: u64 = 1;
        while tlg < 40 && (1u64 << tlg) < want
            invariant 1 <= tlg <= 40,
            decreases 40 - tlg,
        {
            tlg = tlg + 1;
        }
        let hs: u64 = 1u64 << tlg;
        proof {
            assert((1u64 << tlg) <= 0x100_0000_0000u64) by (bit_vector) requires tlg <= 40;
        }
        let slots: u64 = if (mx as u64) < 0x1_0000_0000_0000u64 { hs + mx as u64 + 1 } else { hs };
        let tl: usize = if slots <= usize::MAX as u64 { slots as usize } else { usize::MAX };
        let task = PBucketTask { parts: parts.clone(), p0, p1, thr, m, lg, tl, tlg };
        let ghost t0 = tasks@;
        let ghost b0 = bounds;
        tasks.push(task);
        proof {
            bounds = bounds.push((p0 as int, p1 as int));
            assert forall|x: int| 0 <= x < j + 1 implies (#[trigger] tasks@[x]).ready() && tasks@[x].thr == thr && tasks@[x].lg == lg
                && (*tasks@[x].parts)@ == psv && tasks@[x].p0 == bounds[x].0 && tasks@[x].p1 == bounds[x].1 by {
                if x < j { assert(tasks@[x] == t0[x] && bounds[x] == b0[x]); }
            }
            assert forall|x: int| 0 < x < j + 1 implies #[trigger] bounds[x].0 == bounds[x - 1].1 by {
                if x < j { assert(bounds[x] == b0[x] && bounds[x - 1] == b0[x - 1]); }
            }
        }
        p0 = p1;
        j = j + 1;
    }
    let ghost tb = tasks@;
    let outs = if nb == 1 {
        let mut tasks = tasks;
        let only = tasks.pop().unwrap();
        assert(only == tb[0]);
        let o = only.run();
        let mut v: Vec<PBucketOut> = Vec::new();
        v.push(o);
        v
    } else {
        match fork_join(dispatch, tasks) {
            Ok(o) => o,
            Err(e) => return Err(e),
        }
    };
    proof {
        assert forall|x: int| 0 <= x < nb implies (#[trigger] tb[x]).done(outs@[x]) by {
            assert(tb[x].post(outs@[x]));
        }
        assert forall|x: int| 0 <= x < nb implies (#[trigger] tb[x]).p0 <= tb[x].p1 by {
            assert(tb[x].ready());
        }
    }
    // the buckets' lists in bucket order, and (ghost) their groups
    let ghost rr = cat_src(psv, nl as int);
    let mut res: Vec<Sorted> = Vec::new();
    let ghost mut gall: Seq<(int, int)> = Seq::empty();
    let mut outs = outs;
    let mut j: usize = 0;
    proof {
        assert(above(gall, thr as int) =~= Seq::<(int, int)>::empty());
        assert(ms_all(res@) =~= vstd::multiset::Multiset::<(int, int)>::empty());
        assert(above(gall, thr as int).to_multiset() =~= vstd::multiset::Multiset::<(int, int)>::empty());
    }
    while j < nb
        invariant
            j <= nb, outs@.len() == nb - j, tb.len() == nb, bounds.len() == nb,
            forall|x: int| 0 <= x < nb - j ==> (#[trigger] tb[x + j]).done(outs@[x]),
            forall|x: int| 0 <= x < nb ==> (#[trigger] tb[x]).thr == thr && tb[x].lg == lg && (*tb[x].parts)@ == psv
                && tb[x].p0 == bounds[x].0 && tb[x].p1 == bounds[x].1 && tb[x].p0 <= tb[x].p1,
            bounds[0].0 == 0, forall|x: int| 0 < x < nb ==> #[trigger] bounds[x].0 == bounds[x - 1].1,
            rr == cat_src(psv, nl as int), nl == psv.len(),
            res@.len() == j,
            forall|i: int| 0 <= i < j ==> (#[trigger] res@[i]).wf() && desc(res@[i].view()),
            ms_all(res@) == above(gall, thr as int).to_multiset(),
            distinct(gall),
            forall|q: int| 0 <= q < gall.len() ==> in_parts(#[trigger] gall[q].1, 0, if j == 0 { 0 } else { bounds[j - 1].1 }, lg),
            forall|key: int| #[trigger] rs_sum(gall, key) == if in_parts(key, 0, if j == 0 { 0 } else { bounds[j - 1].1 }, lg) { rs_sum(rr, key) } else { 0 },
            forall|key: int| #[trigger] rs_has(gall, key) == (in_parts(key, 0, if j == 0 { 0 } else { bounds[j - 1].1 }, lg) && rs_has(rr, key)),
        decreases nb - j,
    {
        let ghost ob = outs@;
        let o = outs.remove(0);
        let ghost task = tb[j as int];
        let ghost g = o.groups@;
        let ghost lo = if j == 0 { 0 } else { bounds[j - 1].1 };
        proof {
            assert(tb[0 + j].done(ob[0]));
            assert(o == ob[0]);
            assert(task.p0 == lo) by {
                if j > 0 { assert(bounds[j as int].0 == bounds[j - 1].1); }
            }
            let hi = bounds[j as int].1;
            let g2 = gall + g;
            assert forall|i: int, k2: int| 0 <= i < g2.len() && 0 <= k2 < g2.len() && i != k2
                implies (#[trigger] g2[i]).1 != (#[trigger] g2[k2]).1 by {
                if i < gall.len() && k2 < gall.len() {
                    assert(g2[i] == gall[i] && g2[k2] == gall[k2]);
                } else if i >= gall.len() && k2 >= gall.len() {
                    assert(g2[i] == g[i - gall.len()] && g2[k2] == g[k2 - gall.len()]);
                } else if i < gall.len() {
                    assert(g2[i] == gall[i] && g2[k2] == g[k2 - gall.len()]);
                    assert(in_parts(gall[i].1, 0, lo, lg));
                    assert(in_parts(g[k2 - gall.len()].1, lo, hi, lg));
                } else {
                    assert(g2[k2] == gall[k2] && g2[i] == g[i - gall.len()]);
                    assert(in_parts(gall[k2].1, 0, lo, lg));
                    assert(in_parts(g[i - gall.len()].1, lo, hi, lg));
                }
            }
            assert forall|q: int| 0 <= q < g2.len() implies in_parts(#[trigger] g2[q].1, 0, hi, lg) by {
                if q < gall.len() { assert(g2[q] == gall[q]); } else { assert(g2[q] == g[q - gall.len()]); }
            }
            assert forall|key: int| #[trigger] rs_sum(g2, key) == if in_parts(key, 0, hi, lg) { rs_sum(rr, key) } else { 0 } by {
                lemma_rs_concat(gall, g, key);
            }
            assert forall|key: int| #[trigger] rs_has(g2, key) == (in_parts(key, 0, hi, lg) && rs_has(rr, key)) by {
                lemma_rs_concat(gall, g, key);
            }
            lemma_above_concat(gall, g, thr as int);
            vstd::seq_lib::lemma_multiset_commutative(above(gall, thr as int), above(g, thr as int));
            crate::agent::filter::lemma_ms_all_push(res@, o.list);
            assert forall|x: int| 0 <= x < nb - (j + 1) implies (#[trigger] tb[x + (j + 1)]).done(outs@[x]) by {
                assert(outs@[x] == ob[x + 1]);
                assert(tb[(x + 1) + j].done(ob[x + 1]));
            }
        }
        let ghost r0 = res@;
        res.push(o.list);
        proof {
            assert forall|i: int| 0 <= i < j + 1 implies (#[trigger] res@[i]).wf() && desc(res@[i].view()) by {
                if i < j { assert(res@[i] == r0[i]); }
            }
            gall = gall + g;
        }
        j = j + 1;
    }
    proof {
        // every key of the lists lies in a partition below np = bounds[nb - 1].1
        assert(bounds[nb - 1].1 == np) by {
            assert(tb[nb - 1].p1 == bounds[nb - 1].1);
        }
        lemma_keys_cat(psv, nl as int);
        assert forall|key: int| #[trigger] rs_sum(gall, key) == rs_sum(all, key) by {
            if !in_parts(key, 0, np as int, lg) {
                if rs_has(rr, key) {
                    let i = choose|i: int| 0 <= i < rr.len() && #[trigger] rr[i].1 == key;
                    lemma_pid_range(key as i64, lg);
                }
                crate::agent::runs::lemma_rs_absent(rr, key);
            }
        }
        assert forall|key: int| #[trigger] rs_has(gall, key) == rs_has(all, key) by {
            if rs_has(rr, key) {
                let i = choose|i: int| 0 <= i < rr.len() && #[trigger] rr[i].1 == key;
                lemma_pid_range(key as i64, lg);
            }
        }
    }
    Ok((res, Ghost(gall)))
}

/// `colsum` at bound 0.
pub proof fn lemma_colsum_zero_r(ps: Seq<PartOut>, t: int)
    ensures colsum(ps, 0, t) == 0,
{
}

/// The concatenated sources are the concatenated lists.
pub proof fn lemma_cat_src_views(ps: Seq<PartOut>, ls: Seq<Sorted>, t: int)
    requires 0 <= t <= ps.len(), t <= ls.len(), forall|i: int| 0 <= i < t ==> (#[trigger] ps[i]).src@ == ls[i].view(),
    ensures cat_src(ps, t) == cat_views(ls, t),
    decreases t,
{
    if t > 0 {
        lemma_cat_src_views(ps, ls, t - 1);
    }
}

/// The concatenated sources have `i64` keys.
pub proof fn lemma_keys_cat(ps: Seq<PartOut>, t: int)
    requires 0 <= t <= ps.len(), forall|i: int| 0 <= i < ps.len() ==> keys_i64((#[trigger] ps[i]).src@),
    ensures keys_i64(cat_src(ps, t)),
    decreases t,
{
    if t > 0 {
        lemma_keys_cat(ps, t - 1);
        let a = cat_src(ps, t - 1);
        let b = ps[t - 1].src@;
        assert(keys_i64(b));
        assert forall|i: int| 0 <= i < (a + b).len() implies i64::MIN <= #[trigger] (a + b)[i].1 <= i64::MAX by {
            if i < a.len() { assert((a + b)[i] == a[i]); } else { assert((a + b)[i] == b[i - a.len()]); }
        }
    }
}

} // verus!
