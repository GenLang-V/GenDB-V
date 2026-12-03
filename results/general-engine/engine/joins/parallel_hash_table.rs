//! Parallel build of a chained hash table over a bucket list: the same table as `from_block::build_table`
//! (`from_block::table_ok`: `head[b]` the last entry of bucket `b`, `next[i]` the previous entry of `i`'s bucket), built in
//! three `fork_join` rounds instead of one serial pass with a random write per entry. The buckets are cut into `nt`
//! slices of `w` buckets. (0) Contiguous entry chunks count their entries per slice. (A) One task per slice scans every
//! entry in order and chains only the entries of its slice: its heads stay in a slice-sized array (cache resident) and
//! its links are written in entry order into a buffer of exactly its count. (B) The entry chunks again: entry `i` of
//! slice `t` takes link number `ocount(t, 0, i)` of slice `t`, read through a per-slice cursor started at the counts of
//! the earlier chunks. The calling thread only concatenates the chunks' links and the slices' heads.
//!
//! Meaning: `prev_in(bk, b, i)` is the last entry before `i` in bucket `b`; a table with `head[b] = prev_in(bk, b, m)`
//! and `next[i] = prev_in(bk, bk[i], i)` is `table_ok` (`lemma_table_prev`).
use vstd::prelude::*;
use std::sync::Arc;
use crate::agent::joins::from_block::{table_ok, table_upto, build_table, CHAIN_END};
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::work::{filled, put, TaskBuffer};

verus! {

/// Fewest entries for the parallel build: below it the serial pass is faster (its head array stays in cache, and the
/// rounds add spawns and the calling-thread initialization of their buffers; sec Q6 with 0.85M entries was slower).
pub const PT_MIN: usize = 0x0040_0000;

/// Most bucket slices (and entry chunks).
pub const PT_SLICES: usize = 16;

/// The last entry before `i` in bucket `b` (`CHAIN_END`: none).
pub open spec fn prev_in(bk: Seq<u32>, b: int, i: int) -> u32
    decreases i,
{
    if i <= 0 {
        CHAIN_END
    } else if bk[i - 1] as int == b {
        (i - 1) as u32
    } else {
        prev_in(bk, b, i - 1)
    }
}

pub open spec fn owns(b: u32, w: int, t: int) -> bool {
    w > 0 && (b as int) / w == t
}

pub open spec fn ocount(bk: Seq<u32>, w: int, t: int, lo: int, hi: int) -> nat
    decreases hi - lo,
{
    if hi <= lo {
        0
    } else {
        ocount(bk, w, t, lo, hi - 1) + if owns(bk[hi - 1], w, t) { 1nat } else { 0nat }
    }
}

pub proof fn lemma_ocount_step(bk: Seq<u32>, w: int, t: int, lo: int, i: int)
    requires lo <= i,
    ensures ocount(bk, w, t, lo, i + 1) == ocount(bk, w, t, lo, i) + if owns(bk[i], w, t) { 1nat } else { 0nat },
{
}

pub proof fn lemma_ocount_add(bk: Seq<u32>, w: int, t: int, lo: int, mid: int, hi: int)
    requires lo <= mid <= hi,
    ensures ocount(bk, w, t, lo, mid) + ocount(bk, w, t, mid, hi) == ocount(bk, w, t, lo, hi),
    decreases hi - mid,
{
    if hi > mid {
        lemma_ocount_add(bk, w, t, lo, mid, hi - 1);
        lemma_ocount_step(bk, w, t, lo, hi - 1);
        lemma_ocount_step(bk, w, t, mid, hi - 1);
    }
}

pub proof fn lemma_ocount_le(bk: Seq<u32>, w: int, t: int, lo: int, hi: int)
    requires lo <= hi,
    ensures ocount(bk, w, t, lo, hi) <= hi - lo,
    decreases hi - lo,
{
    if hi > lo {
        lemma_ocount_le(bk, w, t, lo, hi - 1);
    }
}

pub proof fn lemma_ocount_mono(bk: Seq<u32>, w: int, t: int, lo: int, i: int, j: int)
    requires lo <= i <= j,
    ensures ocount(bk, w, t, lo, i) <= ocount(bk, w, t, lo, j),
{
    lemma_ocount_add(bk, w, t, lo, i, j);
}

pub proof fn lemma_ocount_lt(bk: Seq<u32>, w: int, t: int, i: int, m: int)
    requires 0 <= i < m, owns(bk[i], w, t),
    ensures ocount(bk, w, t, 0, i) < ocount(bk, w, t, 0, m),
{
    lemma_ocount_step(bk, w, t, 0, i);
    lemma_ocount_mono(bk, w, t, 0, i + 1, m);
}

pub proof fn lemma_prev(bk: Seq<u32>, b: int, i: int)
    requires 0 <= i <= bk.len(), bk.len() < CHAIN_END,
    ensures
        prev_in(bk, b, i) == CHAIN_END ==> forall|j: int| 0 <= j < i ==> #[trigger] bk[j] as int != b,
        prev_in(bk, b, i) != CHAIN_END ==> {
            &&& (prev_in(bk, b, i) as int) < i
            &&& bk[prev_in(bk, b, i) as int] as int == b
            &&& forall|j: int| prev_in(bk, b, i) < j < i ==> #[trigger] bk[j] as int != b
        },
    decreases i,
{
    if i > 0 {
        lemma_prev(bk, b, i - 1);
        if bk[i - 1] as int != b {
            assert forall|j: int| prev_in(bk, b, i) < j < i implies #[trigger] bk[j] as int != b by {
                if j < i - 1 {
                }
            }
        }
    }
}

pub proof fn lemma_table_prev(bk: Seq<u32>, bmask: u64, head: Seq<u32>, next: Seq<u32>)
    requires
        bk.len() < CHAIN_END,
        bmask < 0x4000_0000,
        forall|i: int| 0 <= i < bk.len() ==> (#[trigger] bk[i]) as int <= bmask,
        head.len() == bmask as int + 1,
        next.len() == bk.len(),
        forall|b: int| 0 <= b < head.len() ==> #[trigger] head[b] == prev_in(bk, b, bk.len() as int),
        forall|i: int| 0 <= i < bk.len() ==> #[trigger] next[i] == prev_in(bk, bk[i] as int, i),
    ensures table_ok(bk, bmask, head, next),
{
    let m = bk.len() as int;
    assert forall|b: int| 0 <= b < head.len() && #[trigger] head[b] == CHAIN_END implies
        forall|i: int| 0 <= i < m ==> #[trigger] bk[i] as int != b by {
        lemma_prev(bk, b, m);
    }
    assert forall|b: int| 0 <= b < head.len() && #[trigger] head[b] != CHAIN_END implies {
        &&& head[b] < m
        &&& bk[head[b] as int] as int == b
        &&& forall|i: int| head[b] < i < m ==> #[trigger] bk[i] as int != b
    } by {
        lemma_prev(bk, b, m);
    }
    assert forall|i: int| 0 <= i < m && #[trigger] next[i] == CHAIN_END implies
        forall|i2: int| 0 <= i2 < i ==> #[trigger] bk[i2] != bk[i] by {
        lemma_prev(bk, bk[i] as int, i);
        assert forall|i2: int| 0 <= i2 < i implies #[trigger] bk[i2] != bk[i] by {
            assert(bk[i2] as int != bk[i] as int);
        }
    }
    assert forall|i: int| 0 <= i < m && #[trigger] next[i] != CHAIN_END implies {
        &&& next[i] < i
        &&& bk[next[i] as int] == bk[i]
        &&& forall|i2: int| next[i] < i2 < i ==> #[trigger] bk[i2] != bk[i]
    } by {
        lemma_prev(bk, bk[i] as int, i);
        assert forall|i2: int| next[i] < i2 < i implies #[trigger] bk[i2] != bk[i] by {
            assert(bk[i2] as int != bk[i] as int);
        }
    }
    assert(table_upto(bk, bmask, head, next, m));
}

proof fn lemma_slice(b: int, w: int, nt: int)
    requires 0 <= b < nt * w, w > 0,
    ensures 0 <= b / w < nt, (b / w) * w <= b < (b / w) * w + w,
{
    assert(0 <= b / w) by (nonlinear_arith) requires 0 <= b, w > 0;
    assert(b / w < nt) by (nonlinear_arith) requires 0 <= b < nt * w, w > 0;
    assert((b / w) * w <= b < (b / w) * w + w) by (nonlinear_arith) requires 0 <= b, w > 0;
}

proof fn lemma_owns_range(b: int, w: int, t: int)
    requires 0 <= b, w > 0, 0 <= t,
    ensures (b / w == t) == (t * w <= b && b < t * w + w),
{
    if t * w <= b && b < t * w + w {
        assert(b / w == t) by (nonlinear_arith) requires t * w <= b, b < t * w + w, w > 0;
    }
    if b / w == t {
        assert(t * w <= b && b < t * w + w) by (nonlinear_arith) requires b / w == t, w > 0, 0 <= b;
    }
}

// ------------------------------------------------------------------------------------------- round 0: counts

/// The entries of chunk `lo .. hi` per slice.
pub struct CountTask {
    pub bk: Arc<Vec<u32>>,
    pub lo: usize,
    pub hi: usize,
    pub w: usize,
    pub nt: usize,
    pub out: Vec<usize>,
}

impl WorkerTask for CountTask {
    type Output = Vec<usize>;

    open spec fn pre(&self) -> bool {
        &&& self.lo <= self.hi <= (*self.bk)@.len()
        &&& self.w > 0
        &&& self.out@.len() == self.nt
        &&& forall|t: int| 0 <= t < self.nt ==> #[trigger] self.out@[t] == 0
        &&& forall|i: int| 0 <= i < (*self.bk)@.len() ==> ((#[trigger] (*self.bk)@[i]) as int) < self.nt * self.w
    }

    open spec fn post(&self, out: Vec<usize>) -> bool {
        &&& out@.len() == self.nt
        &&& forall|t: int| 0 <= t < self.nt ==>
            #[trigger] out@[t] as int == ocount((*self.bk)@, self.w as int, t, self.lo as int, self.hi as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: Vec<usize>) {
        let CountTask { bk, lo, hi, w, nt, out } = self;
        let mut out = out;
        let b: &Vec<u32> = &*bk;
        let ghost s = b@;
        let mut i: usize = lo;
        while i < hi
            invariant
                lo <= i <= hi,
                hi <= s.len(),
                s == b@,
                w > 0,
                out@.len() == nt,
                forall|j: int| 0 <= j < s.len() ==> ((#[trigger] s[j]) as int) < nt * w,
                forall|t: int| 0 <= t < nt ==> #[trigger] out@[t] as int == ocount(s, w as int, t, lo as int, i as int),
            decreases hi - i,
        {
            let x = b[i] as usize;
            proof { lemma_slice(x as int, w as int, nt as int); }
            let t = x / w;
            let c = out[t];
            proof {
                lemma_ocount_le(s, w as int, t as int, lo as int, i as int);
                assert forall|t2: int| 0 <= t2 < nt implies
                    ocount(s, w as int, t2, lo as int, i + 1) == ocount(s, w as int, t2, lo as int, i as int)
                        + if t2 == t as int { 1nat } else { 0nat } by {
                    lemma_ocount_step(s, w as int, t2, lo as int, i as int);
                }
            }
            put(&mut out, t, c + 1);
            i = i + 1;
        }
        out
    }
}

// ------------------------------------------------------------------------------------------- round A: one slice

/// The chains of slice `t`: every entry in order, only those of the slice linked.
pub struct SliceTask {
    pub bk: Arc<Vec<u32>>,
    pub m: usize,
    pub w: usize,
    pub t: usize,
    pub lhead: Vec<u32>,
    pub lnext: TaskBuffer<u32>,
}

/// The slice's heads and links after entries `0 .. i`.
pub open spec fn slice_ok(s: Seq<u32>, w: int, t: int, i: int, lhead: Seq<u32>, ln: Seq<u32>) -> bool {
    &&& lhead.len() == w
    &&& forall|j: int| 0 <= j < w ==> #[trigger] lhead[j] == prev_in(s, t * w + j, i)
    &&& ln.len() == ocount(s, w, t, 0, i)
    &&& forall|e: int| 0 <= e < i && owns(s[e], w, t) ==> ln[ocount(s, w, t, 0, e) as int] == #[trigger] prev_in(s, s[e] as int, e)
}

impl WorkerTask for SliceTask {
    type Output = (Vec<u32>, TaskBuffer<u32>);

    open spec fn pre(&self) -> bool {
        &&& self.m == (*self.bk)@.len()
        &&& self.m < CHAIN_END
        &&& self.w > 0
        &&& self.t * self.w + self.w < usize::MAX
        &&& self.lhead@.len() == self.w
        &&& forall|j: int| 0 <= j < self.w ==> #[trigger] self.lhead@[j] == CHAIN_END
        &&& self.lnext.wf()
        &&& self.lnext.view().len() == 0
        &&& self.lnext.capacity() == ocount((*self.bk)@, self.w as int, self.t as int, 0, self.m as int)
    }

    open spec fn post(&self, out: (Vec<u32>, TaskBuffer<u32>)) -> bool {
        &&& out.1.wf()
        &&& slice_ok((*self.bk)@, self.w as int, self.t as int, self.m as int, out.0@, out.1.view())
    }

    fn declared_rows(&self) -> (u64, u64) {
        (0, self.m as u64)
    }

    fn run(self) -> (out: (Vec<u32>, TaskBuffer<u32>)) {
        let SliceTask { bk, m, w, t, lhead, lnext } = self;
        let mut lhead = lhead;
        let mut lnext = lnext;
        let b: &Vec<u32> = &*bk;
        let ghost s = b@;
        let ghost wi = w as int;
        let ghost ti = t as int;
        let base = t * w;
        let cap = lnext.slots();
        proof {
            assert forall|j: int| 0 <= j < w implies #[trigger] lhead@[j] == prev_in(s, ti * wi + j, 0) by {}
        }
        let mut i: usize = 0;
        while i < m
            invariant
                i <= m,
                m == s.len(),
                m < CHAIN_END,
                s == b@,
                w > 0,
                base == t * w,
                base + w < usize::MAX,
                wi == w,
                ti == t,
                lnext.wf(),
                cap == lnext.capacity(),
                lnext.capacity() == ocount(s, wi, ti, 0, m as int),
                slice_ok(s, wi, ti, i as int, lhead@, lnext.view()),
            decreases m - i,
        {
            let x = b[i];
            let ghost h0 = lhead@;
            let ghost l0 = lnext.view();
            proof {
                lemma_ocount_step(s, wi, ti, 0, i as int);
                lemma_owns_range(x as int, wi, ti);
            }
            if x as usize >= base && (x as usize) < base + w {
                let j = x as usize - base;
                let p = lhead[j];
                proof { lemma_ocount_lt(s, wi, ti, i as int, m as int); }
                lnext.push(p);
                put(&mut lhead, j, i as u32);
                proof {
                    assert forall|j2: int| 0 <= j2 < w implies #[trigger] lhead@[j2] == prev_in(s, ti * wi + j2, i + 1) by {
                        if j2 != j as int {
                            assert(lhead@[j2] == h0[j2]);
                            assert(s[i as int] as int != ti * wi + j2);
                        }
                    }
                    assert forall|e: int| 0 <= e < i + 1 && owns(s[e], wi, ti) implies
                        lnext.view()[ocount(s, wi, ti, 0, e) as int] == #[trigger] prev_in(s, s[e] as int, e) by {
                        if e < i {
                            lemma_ocount_mono(s, wi, ti, 0, e + 1, i as int);
                            lemma_ocount_step(s, wi, ti, 0, e);
                            assert(lnext.view()[ocount(s, wi, ti, 0, e) as int] == l0[ocount(s, wi, ti, 0, e) as int]);
                        } else {
                            assert(h0[j as int] == prev_in(s, ti * wi + j, i as int));
                        }
                    }
                }
            } else {
                proof {
                    assert forall|j2: int| 0 <= j2 < w implies #[trigger] lhead@[j2] == prev_in(s, ti * wi + j2, i + 1) by {
                        assert(s[i as int] as int != ti * wi + j2);
                    }
                    assert forall|e: int| 0 <= e < i + 1 && owns(s[e], wi, ti) implies
                        lnext.view()[ocount(s, wi, ti, 0, e) as int] == #[trigger] prev_in(s, s[e] as int, e) by {
                        assert(e < i);
                    }
                }
            }
            i = i + 1;
        }
        (lhead, lnext)
    }
}

// ------------------------------------------------------------------------------------------- round B: links

/// The links of chunk `lo .. hi`: entry `i` of slice `t` takes link `ocount(t, 0, i)` of that slice.
pub struct LinkTask {
    pub bk: Arc<Vec<u32>>,
    pub links: Arc<Vec<Vec<u32>>>,
    pub lo: usize,
    pub hi: usize,
    pub w: usize,
    pub nt: usize,
    pub cur: Vec<usize>,
    pub out: Vec<u32>,
}

pub open spec fn links_ok(s: Seq<u32>, w: int, nt: int, links: Seq<Vec<u32>>) -> bool {
    &&& links.len() == nt
    &&& forall|t: int| 0 <= t < nt ==> (#[trigger] links[t])@.len() == ocount(s, w, t, 0, s.len() as int)
    &&& forall|e: int| 0 <= e < s.len() ==>
        links[(s[e] as int) / w]@[ocount(s, w, (s[e] as int) / w, 0, e) as int] == #[trigger] prev_in(s, s[e] as int, e)
}

impl WorkerTask for LinkTask {
    type Output = Vec<u32>;

    open spec fn pre(&self) -> bool {
        &&& self.lo <= self.hi <= (*self.bk)@.len()
        &&& self.w > 0
        &&& forall|i: int| 0 <= i < (*self.bk)@.len() ==> ((#[trigger] (*self.bk)@[i]) as int) < self.nt * self.w
        &&& links_ok((*self.bk)@, self.w as int, self.nt as int, (*self.links)@)
        &&& self.cur@.len() == self.nt
        &&& forall|t: int| 0 <= t < self.nt ==> #[trigger] self.cur@[t] as int == ocount((*self.bk)@, self.w as int, t, 0, self.lo as int)
        &&& self.out@.len() == self.hi - self.lo
    }

    open spec fn post(&self, out: Vec<u32>) -> bool {
        &&& out@.len() == self.hi - self.lo
        &&& forall|i: int| self.lo <= i < self.hi ==>
            #[trigger] out@[i - self.lo] == prev_in((*self.bk)@, (*self.bk)@[i] as int, i)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: Vec<u32>) {
        let LinkTask { bk, links, lo, hi, w, nt, cur, out } = self;
        let mut cur = cur;
        let mut out = out;
        let b: &Vec<u32> = &*bk;
        let lk: &Vec<Vec<u32>> = &*links;
        let ghost s = b@;
        let mut i: usize = lo;
        while i < hi
            invariant
                lo <= i <= hi,
                hi <= s.len(),
                s == b@,
                w > 0,
                forall|j: int| 0 <= j < s.len() ==> ((#[trigger] s[j]) as int) < nt * w,
                links_ok(s, w as int, nt as int, lk@),
                cur@.len() == nt,
                forall|t: int| 0 <= t < nt ==> #[trigger] cur@[t] as int == ocount(s, w as int, t, 0, i as int),
                out@.len() == hi - lo,
                forall|i2: int| lo <= i2 < i ==> #[trigger] out@[i2 - lo] == prev_in(s, s[i2] as int, i2),
            decreases hi - i,
        {
            let x = b[i] as usize;
            proof { lemma_slice(x as int, w as int, nt as int); }
            let t = x / w;
            let c = cur[t];
            proof {
                assert(owns(s[i as int], w as int, t as int));
                lemma_ocount_lt(s, w as int, t as int, i as int, s.len() as int);
                assert(lk@[t as int]@.len() == ocount(s, w as int, t as int, 0, s.len() as int));
                assert(lk@[(s[i as int] as int) / (w as int)]@[ocount(s, w as int, (s[i as int] as int) / (w as int), 0, i as int) as int]
                    == prev_in(s, s[i as int] as int, i as int));
                lemma_ocount_le(s, w as int, t as int, 0, i as int);
            }
            let p = lk[t][c];
            put(&mut out, i - lo, p);
            proof {
                assert forall|t2: int| 0 <= t2 < nt implies
                    ocount(s, w as int, t2, 0, i + 1) == ocount(s, w as int, t2, 0, i as int)
                        + if t2 == t as int { 1nat } else { 0nat } by {
                    lemma_ocount_step(s, w as int, t2, 0, i as int);
                }
            }
            put(&mut cur, t, c + 1);
            i = i + 1;
        }
        out
    }
}

// ------------------------------------------------------------------------------------------- driver

fn copy_usize(v: &Vec<usize>) -> (r: Vec<usize>)
    ensures r@ == v@,
{
    let n = v.len();
    let mut r: Vec<usize> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant n == v@.len(), i <= n, r@ == v@.subrange(0, i as int),
        decreases n - i,
    {
        r.push(v[i]);
        proof { assert(v@.subrange(0, i + 1) =~= v@.subrange(0, i as int).push(v@[i as int])); }
        i = i + 1;
    }
    proof { assert(v@.subrange(0, n as int) =~= v@); }
    r
}

fn chunk_lo(q: usize, seg: usize, m: usize) -> (r: usize)
    ensures r <= m, r as int == (if (q as int) * (seg as int) <= m as int { (q as int) * (seg as int) } else { m as int }),
{
    match q.checked_mul(seg) {
        Some(x) => if x <= m { x } else { m },
        None => m,
    }
}

pub fn build_table_par(bk: &Arc<Vec<u32>>, bmask: u64, workers: usize, dispatch: &mut Dispatch) -> (r: (Vec<u32>, Vec<u32>))
    requires
        (**bk)@.len() < CHAIN_END,
        bmask < 0x4000_0000,
        1 <= workers <= MAX_WORKERS,
        forall|i: int| 0 <= i < (**bk)@.len() ==> (#[trigger] (**bk)@[i]) as int <= bmask,
    ensures table_ok((**bk)@, bmask, r.0@, r.1@),
{
    let bv: &Vec<u32> = &**bk;
    let m = bv.len();
    if m < PT_MIN || workers < 4 {
        return build_table(bv, bmask);
    }
    match par_table(bk, bmask, workers, dispatch) {
        Some(r) => r,
        None => build_table(bv, bmask),
    }
}

fn par_table(bk: &Arc<Vec<u32>>, bmask: u64, workers: usize, dispatch: &mut Dispatch) -> (r: Option<(Vec<u32>, Vec<u32>)>)
    requires
        (**bk)@.len() < CHAIN_END,
        bmask < 0x4000_0000,
        1 <= workers <= MAX_WORKERS,
        forall|i: int| 0 <= i < (**bk)@.len() ==> (#[trigger] (**bk)@[i]) as int <= bmask,
    ensures r matches Some(x) ==> table_ok((**bk)@, bmask, x.0@, x.1@),
{
    let bv: &Vec<u32> = &**bk;
    let ghost s = bv@;
    let m = bv.len();
    let nb: usize = (bmask + 1) as usize;
    let nt: usize = if workers < PT_SLICES { workers } else { PT_SLICES };
    let w: usize = nb / nt + 1;
    proof {
        assert(nb as int == bmask as int + 1);
        assert((nb / nt) * nt <= nb) by (nonlinear_arith) requires nt >= 1;
        assert(nb < (nb / nt) * nt + nt) by (nonlinear_arith) requires nt >= 1;
        assert(nt * w == (nb / nt) * nt + nt) by (nonlinear_arith) requires w == nb / nt + 1;
        assert(nb < nt * w);
        assert(nt * w <= 0x4000_0000 * 2 + 64);
        assert forall|i: int| 0 <= i < m implies ((#[trigger] s[i]) as int) < nt * w by {
            assert(s[i] as int <= bmask);
        }
    }
    let seg: usize = m / nt + 1;
    // round 0: counts per chunk and slice
    let mut ctasks: Vec<CountTask> = Vec::with_capacity(nt);
    let mut q: usize = 0;
    while q < nt
        invariant
            q <= nt,
            nt <= MAX_WORKERS,
            m == s.len(),
            s == (**bk)@,
            w > 0,
            forall|i: int| 0 <= i < m ==> ((#[trigger] s[i]) as int) < nt * w,
            ctasks@.len() == q,
            forall|c: int| 0 <= c < q ==> (#[trigger] ctasks@[c]).pre(),
            forall|c: int| 0 <= c < q ==> (*(#[trigger] ctasks@[c]).bk)@ == s && ctasks@[c].nt == nt && ctasks@[c].w == w
                && ctasks@[c].lo as int == (if c * seg <= m { c * seg } else { m as int })
                && ctasks@[c].hi as int == (if (c + 1) * seg <= m { (c + 1) * seg } else { m as int }),
        decreases nt - q,
    {
        let lo = chunk_lo(q, seg, m);
        let hi = chunk_lo(q + 1, seg, m);
        proof {
            assert(q * seg <= (q + 1) * seg) by (nonlinear_arith) requires seg >= 0;
        }
        let out = filled(nt, 0usize);
        ctasks.push(CountTask { bk: bk.clone(), lo, hi, w, nt, out });
        q = q + 1;
    }
    let ghost ct = ctasks@;
    let couts = match fork_join(dispatch, ctasks) {
        Ok(o) => o,
        Err(_) => { return None; },
    };
    proof {
        assert forall|c2: int| 0 <= c2 < nt implies (#[trigger] couts@[c2])@.len() == nt
            && forall|t: int| 0 <= t < nt ==> #[trigger] couts@[c2]@[t] as int == ocount(s, w as int, t, ct[c2].lo as int, ct[c2].hi as int) by {
            assert(ct[c2].post(couts@[c2]));
        }
    }
    let ghost lob = Seq::new(nt as nat + 1, |c: int| if c * seg <= m { c * seg } else { m as int });
    proof {
        assert((nt as int) * seg >= m) by (nonlinear_arith) requires seg == m / nt + 1, nt >= 1;
        assert(lob[nt as int] == m);
        assert(lob[0] == 0);
        assert forall|c: int| 0 <= c < nt implies #[trigger] lob[c] <= lob[c + 1] by {
            assert(c * seg <= (c + 1) * seg) by (nonlinear_arith) requires seg >= 0;
        }
        assert forall|c: int| 0 <= c < nt implies ct[c].lo == #[trigger] lob[c] && ct[c].hi == lob[c + 1] by {}
        assert forall|c2: int| 0 <= c2 < nt implies (#[trigger] couts@[c2])@.len() == nt
            && forall|t: int| 0 <= t < nt ==> #[trigger] couts@[c2]@[t] as int == ocount(s, w as int, t, lob[c2], lob[c2 + 1]) by {
            assert(ct[c2].lo == lob[c2] && ct[c2].hi == lob[c2 + 1]);
        }
    }
    // cursors: the counts of the earlier chunks; totals per slice
    let mut tot: Vec<usize> = filled(nt, 0usize);
    let mut curs: Vec<Vec<usize>> = Vec::with_capacity(nt);
    let mut c: usize = 0;
    while c < nt
        invariant
            c <= nt,
            nt <= MAX_WORKERS,
            m == s.len(),
            m < CHAIN_END,
            w > 0,
            couts@.len() == nt,
            lob.len() == nt + 1,
            lob[0] == 0,
            forall|c2: int| 0 <= c2 < nt ==> #[trigger] lob[c2] <= lob[c2 + 1],
            forall|c2: int| 0 <= c2 <= nt ==> 0 <= #[trigger] lob[c2] <= m,
            forall|c2: int| 0 <= c2 < nt ==> (#[trigger] couts@[c2])@.len() == nt
                && forall|t: int| 0 <= t < nt ==> #[trigger] couts@[c2]@[t] as int == ocount(s, w as int, t, lob[c2], lob[c2 + 1]),
            tot@.len() == nt,
            forall|t: int| 0 <= t < nt ==> #[trigger] tot@[t] as int == ocount(s, w as int, t, 0, lob[c as int]),
            curs@.len() == c,
            forall|c2: int| 0 <= c2 < c ==> (#[trigger] curs@[c2])@.len() == nt
                && forall|t: int| 0 <= t < nt ==> #[trigger] curs@[c2]@[t] as int == ocount(s, w as int, t, 0, lob[c2]),
        decreases nt - c,
    {
        curs.push(copy_usize(&tot));
        let co = &couts[c];
        let mut t: usize = 0;
        while t < nt
            invariant
                c < nt,
                t <= nt,
                m == s.len(),
                m < CHAIN_END,
                lob.len() == nt + 1,
                lob[0] == 0,
                0 <= lob[c as int] <= lob[c + 1] <= m,
                co@.len() == nt,
                forall|t2: int| 0 <= t2 < nt ==> #[trigger] co@[t2] as int == ocount(s, w as int, t2, lob[c as int], lob[c + 1]),
                tot@.len() == nt,
                forall|t2: int| 0 <= t2 < t ==> #[trigger] tot@[t2] as int == ocount(s, w as int, t2, 0, lob[c + 1]),
                forall|t2: int| t <= t2 < nt ==> #[trigger] tot@[t2] as int == ocount(s, w as int, t2, 0, lob[c as int]),
            decreases nt - t,
        {
            proof {
                lemma_ocount_add(s, w as int, t as int, 0, lob[c as int], lob[c + 1]);
                lemma_ocount_le(s, w as int, t as int, 0, lob[c + 1]);
            }
            let v = tot[t] + co[t];
            tot.set(t, v);
            t = t + 1;
        }
        c = c + 1;
    }
    proof { assert(lob[nt as int] == m); }
    // round A: one task per slice
    let mut stasks: Vec<SliceTask> = Vec::with_capacity(nt);
    let mut t: usize = 0;
    while t < nt
        invariant
            t <= nt,
            nt <= MAX_WORKERS,
            m == s.len(),
            m < CHAIN_END,
            s == (**bk)@,
            w > 0,
            nt * w <= 0x4000_0000 * 2 + 64,
            tot@.len() == nt,
            forall|t2: int| 0 <= t2 < nt ==> #[trigger] tot@[t2] as int == ocount(s, w as int, t2, 0, m as int),
            stasks@.len() == t,
            forall|t2: int| 0 <= t2 < t ==> (#[trigger] stasks@[t2]).pre() && (*stasks@[t2].bk)@ == s && stasks@[t2].t == t2
                && stasks@[t2].w == w && stasks@[t2].m == m,
        decreases nt - t,
    {
        proof {
            assert(t * w + w <= nt * w) by (nonlinear_arith) requires t < nt, w > 0;
        }
        let lhead = filled(w, CHAIN_END);
        let lnext: TaskBuffer<u32> = TaskBuffer::new(tot[t], 0u32);
        stasks.push(SliceTask { bk: bk.clone(), m, w, t, lhead, lnext });
        t = t + 1;
    }
    let ghost st = stasks@;
    let souts = match fork_join(dispatch, stasks) {
        Ok(o) => o,
        Err(_) => { return None; },
    };
    proof {
        assert forall|t2: int| 0 <= t2 < nt - 0 implies (#[trigger] souts@[t2]).1.wf()
            && slice_ok(s, w as int, 0 + t2, m as int, souts@[t2].0@, souts@[t2].1.view()) by {
            assert(st[t2].post(souts@[t2]));
        }
    }
    // the slices' heads, concatenated and cut to `nb` buckets; their links for round B
    let mut head: Vec<u32> = Vec::with_capacity(nt * w);
    let mut links: Vec<Vec<u32>> = Vec::with_capacity(nt);
    let mut souts = souts;
    let mut t: usize = 0;
    while t < nt
        invariant
            t <= nt,
            m == s.len(),
            w > 0,
            souts@.len() == nt - t,
            forall|t2: int| 0 <= t2 < nt - t ==> (#[trigger] souts@[t2]).1.wf()
                && slice_ok(s, w as int, t + t2, m as int, souts@[t2].0@, souts@[t2].1.view()),
            head@.len() == t * w,
            forall|x: int| 0 <= x < t * w ==> #[trigger] head@[x] == prev_in(s, x, m as int),
            links@.len() == t,
            forall|t2: int| 0 <= t2 < t ==> (#[trigger] links@[t2])@.len() == ocount(s, w as int, t2, 0, m as int)
                && forall|e: int| 0 <= e < m && owns(s[e], w as int, t2) ==>
                    links@[t2]@[ocount(s, w as int, t2, 0, e) as int] == #[trigger] prev_in(s, s[e] as int, e),
        decreases nt - t,
    {
        proof {
            assert(souts@[0].1.wf() && slice_ok(s, w as int, t + 0, m as int, souts@[0].0@, souts@[0].1.view()));
        }
        let ghost so0 = souts@;
        let (lh, ln) = souts.remove(0);
        proof {
            assert forall|t2: int| 0 <= t2 < nt - (t + 1) implies (#[trigger] souts@[t2]).1.wf()
                && slice_ok(s, w as int, (t + 1) + t2, m as int, souts@[t2].0@, souts@[t2].1.view()) by {
                assert(souts@[t2] == so0[t2 + 1]);
            }
        }
        let ghost h0 = head@;
        let mut lh = lh;
        head.append(&mut lh);
        let lv = ln.into_vec();
        proof {
            assert(t * w + w == (t + 1) * w) by (nonlinear_arith);
            assert forall|x: int| 0 <= x < (t + 1) * w implies #[trigger] head@[x] == prev_in(s, x, m as int) by {
                if x >= t * w {
                    assert(head@[x] == so0[0].0@[x - t * w]);
                    assert(so0[0].0@[x - t * w] == prev_in(s, (t as int) * (w as int) + (x - t * w), m as int));
                } else {
                    assert(head@[x] == h0[x]);
                }
            }
        }
        links.push(lv);
        t = t + 1;
    }
    proof {
        assert(nb <= nt * w);
    }
    head.truncate(nb);
    // round B: links per chunk
    let ghost lkv = links@;
    proof {
        assert forall|e: int| 0 <= e < s.len() implies
            lkv[(s[e] as int) / (w as int)]@[ocount(s, w as int, (s[e] as int) / (w as int), 0, e) as int] == #[trigger] prev_in(s, s[e] as int, e) by {
            lemma_slice(s[e] as int, w as int, nt as int);
            assert(owns(s[e], w as int, (s[e] as int) / (w as int)));
        }
        assert(links_ok(s, w as int, nt as int, lkv));
    }
    let la: Arc<Vec<Vec<u32>>> = Arc::new(links);
    let mut ltasks: Vec<LinkTask> = Vec::with_capacity(nt);
    let mut curs = curs;
    let mut c: usize = 0;
    while c < nt
        invariant
            c <= nt,
            nt <= MAX_WORKERS,
            m == s.len(),
            s == (**bk)@,
            w > 0,
            forall|i: int| 0 <= i < m ==> ((#[trigger] s[i]) as int) < nt * w,
            (*la)@ == lkv,
            links_ok(s, w as int, nt as int, lkv),
            lob.len() == nt + 1,
            forall|c2: int| 0 <= c2 < nt ==> #[trigger] lob[c2] <= lob[c2 + 1],
            forall|c2: int| 0 <= c2 <= nt ==> 0 <= #[trigger] lob[c2] <= m,
            forall|c2: int| 0 <= c2 <= nt ==> #[trigger] lob[c2] == (if c2 * seg <= m { c2 * seg } else { m as int }),
            curs@.len() == nt - c,
            forall|c2: int| 0 <= c2 < nt - c ==> (#[trigger] curs@[c2])@.len() == nt
                && forall|t2: int| 0 <= t2 < nt ==> #[trigger] curs@[c2]@[t2] as int == ocount(s, w as int, t2, 0, lob[c + c2]),
            ltasks@.len() == c,
            forall|c2: int| 0 <= c2 < c ==> (#[trigger] ltasks@[c2]).pre() && (*ltasks@[c2].bk)@ == s
                && ltasks@[c2].lo == lob[c2] && ltasks@[c2].hi == lob[c2 + 1],
        decreases nt - c,
    {
        let lo = chunk_lo(c, seg, m);
        let hi = chunk_lo(c + 1, seg, m);
        proof {
            assert(lo == lob[c as int]);
            assert(hi == lob[c + 1]);
            assert(curs@[0]@.len() == nt);
        }
        let ghost cv0 = curs@;
        let cur = curs.remove(0);
        proof {
            assert forall|c2: int| 0 <= c2 < nt - (c + 1) implies (#[trigger] curs@[c2])@.len() == nt
                && forall|t2: int| 0 <= t2 < nt ==> #[trigger] curs@[c2]@[t2] as int == ocount(s, w as int, t2, 0, lob[(c + 1) + c2]) by {
                assert(curs@[c2] == cv0[c2 + 1]);
            }
        }
        let out = filled(hi - lo, 0u32);
        ltasks.push(LinkTask { bk: bk.clone(), links: la.clone(), lo, hi, w, nt, cur, out });
        c = c + 1;
    }
    let ghost lt = ltasks@;
    let louts = match fork_join(dispatch, ltasks) {
        Ok(o) => o,
        Err(_) => { return None; },
    };
    proof {
        assert forall|c2: int| 0 <= c2 < nt - 0 implies (#[trigger] louts@[c2])@.len() == lob[0 + c2 + 1] - lob[0 + c2]
            && forall|i: int| lob[0 + c2] <= i < lob[0 + c2 + 1] ==> #[trigger] louts@[c2]@[i - lob[0 + c2]] == prev_in(s, s[i] as int, i) by {
            assert(lt[c2].post(louts@[c2]));
        }
    }
    let mut next: Vec<u32> = Vec::with_capacity(m);
    let mut louts = louts;
    let mut c: usize = 0;
    while c < nt
        invariant
            c <= nt,
            m == s.len(),
            lob.len() == nt + 1,
            lob[0] == 0,
            lob[nt as int] == m,
            forall|c2: int| 0 <= c2 < nt ==> #[trigger] lob[c2] <= lob[c2 + 1],
            louts@.len() == nt - c,
            forall|c2: int| 0 <= c2 < nt - c ==> (#[trigger] louts@[c2])@.len() == lob[c + c2 + 1] - lob[c + c2]
                && forall|i: int| lob[c + c2] <= i < lob[c + c2 + 1] ==> #[trigger] louts@[c2]@[i - lob[c + c2]] == prev_in(s, s[i] as int, i),
            next@.len() == lob[c as int],
            forall|i: int| 0 <= i < lob[c as int] ==> #[trigger] next@[i] == prev_in(s, s[i] as int, i),
        decreases nt - c,
    {
        let ghost lo0 = louts@;
        let mut o = louts.remove(0);
        proof {
            assert forall|c2: int| 0 <= c2 < nt - (c + 1) implies (#[trigger] louts@[c2])@.len() == lob[(c + 1) + c2 + 1] - lob[(c + 1) + c2]
                && forall|i: int| lob[(c + 1) + c2] <= i < lob[(c + 1) + c2 + 1] ==> #[trigger] louts@[c2]@[i - lob[(c + 1) + c2]] == prev_in(s, s[i] as int, i) by {
                assert(louts@[c2] == lo0[c2 + 1]);
            }
        }
        let ghost n0 = next@;
        let ghost ov = o@;
        next.append(&mut o);
        proof {
            assert forall|i: int| 0 <= i < lob[c + 1] implies #[trigger] next@[i] == prev_in(s, s[i] as int, i) by {
                if i >= lob[c as int] {
                    assert(next@[i] == ov[i - lob[c as int]]);
                    assert(lo0[0]@[i - lob[c + 0]] == prev_in(s, s[i] as int, i));
                } else {
                    assert(next@[i] == n0[i]);
                }
            }
        }
        c = c + 1;
    }
    proof {
        lemma_table_prev(s, bmask, head@, next@);
    }
    Some((head, next))
}

} // verus!
