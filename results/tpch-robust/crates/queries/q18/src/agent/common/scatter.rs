//! Hash partitioning of a key column, in any row order: every key falls in one of `nt` groups (`grp_of`) and, in
//! its group, in one of `nq` partitions (`sub_of`), two independent hashes, so no division is needed.
//!
//! One worker task per row range `lo..hi`:
//! - `CountTask` counts the rows of each partition (`pcount`);
//! - from the counts the calling thread lays out, per worker and group, one vector holding the group's partitions
//!   one after the other (`layout_ok`: partition `(t, q)` at `st[t][q] .. st[t][q] + cnt[t][q]` of vector `t`);
//! - `common::runscatter` writes the `(key, value)` rows, one pair per run of equal keys;
//! - `RowScatter` writes each row's `(key, row)`: afterwards a segment lists, ascending, exactly the rows of the
//!   range in its partition with their keys (`rows_ok`).
//! General: no query, table or column is named.
use vstd::prelude::*;
use crate::gendb_entry::parallel::WorkerTask;
use crate::agent::common::hashing::*;
use crate::agent::common::keysum::*;

verus! {

/// Group of key `k` among `nt`.
pub open spec fn grp_of(k: i64, nt: u64) -> int { part_of(k, nt) }

/// Partition of key `k` in its group, among `nq`.
pub open spec fn sub_of(k: i64, nq: u64) -> int { sub_part_of(k, nq) }

/// Key `k` falls in partition `(t, q)`.
pub open spec fn in_part(k: i64, nt: u64, nq: u64, t: int, q: int) -> bool {
    grp_of(k, nt) == t && sub_of(k, nq) == q
}

/// Number of rows `lo..hi` whose key falls in partition `(t, q)`.
pub open spec fn pcount(keys: Seq<i64>, nt: u64, nq: u64, t: int, q: int, lo: int, hi: int) -> nat
    decreases hi - lo,
{
    if hi <= lo { 0 } else { pcount(keys, nt, nq, t, q, lo, hi - 1) + if in_part(keys[hi - 1], nt, nq, t, q) { 1nat } else { 0nat } }
}

/// `pcount` is at most the range length and grows with the range.
pub proof fn lemma_pcount(keys: Seq<i64>, nt: u64, nq: u64, t: int, q: int, lo: int, mid: int, hi: int)
    requires lo <= mid <= hi,
    ensures
        pcount(keys, nt, nq, t, q, lo, hi) <= hi - lo,
        pcount(keys, nt, nq, t, q, lo, mid) <= pcount(keys, nt, nq, t, q, lo, hi),
    decreases hi - lo,
{
    if hi > mid {
        lemma_pcount(keys, nt, nq, t, q, lo, mid, hi - 1);
    } else if hi > lo {
        lemma_pcount(keys, nt, nq, t, q, lo, mid - 1, hi - 1);
    }
}

/// Rows `lo..hi` of group `t` in its partitions `0..qn`: `pcount(.., t, 0, ..) + .. + pcount(.., t, qn - 1, ..)`.
pub open spec fn sumq(keys: Seq<i64>, nt: u64, nq: u64, t: int, qn: int, lo: int, hi: int) -> int
    decreases qn,
{
    if qn <= 0 { 0 } else { sumq(keys, nt, nq, t, qn - 1, lo, hi) + pcount(keys, nt, nq, t, qn - 1, lo, hi) }
}

/// One more row: `sumq` grows by one when the row's key lies in group `t` and one of the partitions `0..qn`.
pub proof fn lemma_sumq_step(keys: Seq<i64>, nt: u64, nq: u64, t: int, qn: int, lo: int, hi: int)
    requires lo < hi, 0 <= qn, parts_ok(nt, nq),
    ensures sumq(keys, nt, nq, t, qn, lo, hi) == sumq(keys, nt, nq, t, qn, lo, hi - 1)
        + (if grp_of(keys[hi - 1], nt) == t && sub_of(keys[hi - 1], nq) < qn { 1int } else { 0int }),
    decreases qn,
{
    if qn > 0 {
        lemma_sumq_step(keys, nt, nq, t, qn - 1, lo, hi);
    } else {
        lemma_sub_range(keys[hi - 1], nq);
    }
}

/// `sumq` counts at most the range's rows.
pub proof fn lemma_sumq_bound(keys: Seq<i64>, nt: u64, nq: u64, t: int, qn: int, lo: int, hi: int)
    requires lo <= hi, 0 <= qn, parts_ok(nt, nq),
    ensures 0 <= sumq(keys, nt, nq, t, qn, lo, hi) <= hi - lo,
    decreases hi - lo,
{
    if hi > lo {
        lemma_sumq_step(keys, nt, nq, t, qn, lo, hi);
        lemma_sumq_bound(keys, nt, nq, t, qn, lo, hi - 1);
    } else {
        lemma_sumq_zero(keys, nt, nq, t, qn, lo, hi);
    }
}

proof fn lemma_sumq_zero(keys: Seq<i64>, nt: u64, nq: u64, t: int, qn: int, lo: int, hi: int)
    requires hi <= lo, 0 <= qn,
    ensures sumq(keys, nt, nq, t, qn, lo, hi) == 0,
    decreases qn,
{
    if qn > 0 { lemma_sumq_zero(keys, nt, nq, t, qn - 1, lo, hi); }
}

/// A row of counts sums to `sumq`.
pub proof fn lemma_sum_row_counts(c: Seq<usize>, keys: Seq<i64>, nt: u64, nq: u64, t: int, qn: int, lo: int, hi: int)
    requires 0 <= qn <= c.len(), forall|q: int| 0 <= q < qn ==> #[trigger] c[q] as int == pcount(keys, nt, nq, t, q, lo, hi),
    ensures sum_row(c, qn) == sumq(keys, nt, nq, t, qn, lo, hi),
    decreases qn,
{
    if qn > 0 { lemma_sum_row_counts(c, keys, nt, nq, t, qn - 1, lo, hi); }
}

/// A `nt` x `nq` table of counts.
pub open spec fn table_shape(c: Seq<Vec<usize>>, nt: u64, nq: u64) -> bool {
    &&& c.len() == nt
    &&& forall|t: int| 0 <= t < nt ==> (#[trigger] c[t])@.len() == nq
}

/// The partition hashes' ranges.
pub open spec fn parts_ok(nt: u64, nq: u64) -> bool {
    1 <= nt <= PARTS_MAX && 1 <= nq <= PARTS_MAX
}

/// Most groups, and most partitions per group.
pub const PARTS_MAX: u64 = 65536;

// ------------------------------------------------------------------------------------------------ counting

/// Count the rows `lo..hi` of each partition.
pub struct CountTask {
    pub keys: &'static [i64],
    pub lo: usize,
    pub hi: usize,
    pub nt: u64,
    pub nq: u64,
    pub counts: Vec<Vec<usize>>,
}

pub open spec fn count_pre(c: CountTask) -> bool {
    &&& c.lo <= c.hi <= c.keys@.len()
    &&& parts_ok(c.nt, c.nq)
    &&& table_shape(c.counts@, c.nt, c.nq)
    &&& forall|t: int, q: int| 0 <= t < c.nt && 0 <= q < c.nq ==> #[trigger] c.counts@[t]@[q] == 0
}

pub open spec fn count_post(c: CountTask, out: Vec<Vec<usize>>) -> bool {
    &&& table_shape(out@, c.nt, c.nq)
    &&& forall|t: int, q: int| 0 <= t < c.nt && 0 <= q < c.nq ==>
            #[trigger] out@[t]@[q] as int == pcount(c.keys@, c.nt, c.nq, t, q, c.lo as int, c.hi as int)
}

impl WorkerTask for CountTask {
    type Output = Vec<Vec<usize>>;

    open spec fn pre(&self) -> bool { count_pre(*self) }

    open spec fn post(&self, out: Vec<Vec<usize>>) -> bool { count_post(*self, out) }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: Vec<Vec<usize>>) {
        let keys = self.keys;
        let (lo, hi, nt, nq) = (self.lo, self.hi, self.nt, self.nq);
        let mut counts = self.counts;
        let mut i = lo;
        while i < hi
            invariant
                lo <= i <= hi, hi <= keys@.len(), keys@ == self.keys@, lo == self.lo, hi == self.hi,
                nt == self.nt, nq == self.nq, parts_ok(nt, nq),
                table_shape(counts@, nt, nq),
                forall|t: int, q: int| 0 <= t < nt && 0 <= q < nq ==>
                    #[trigger] counts@[t]@[q] as int == pcount(keys@, nt, nq, t, q, lo as int, i as int),
            decreases hi - i,
        {
            let k = keys[i];
            let t = part_exec(k, nt);
            let q = sub_exec(k, nq);
            let ghost before = counts@;
            proof {
                lemma_pcount(keys@, nt, nq, t as int, q as int, lo as int, i as int, i as int);
                assert(counts@[t as int]@.len() == nq);
            }
            let c = counts[t][q];
            counts[t][q] = c + 1;
            proof {
                assert forall|t2: int, q2: int| 0 <= t2 < nt && 0 <= q2 < nq implies
                    #[trigger] counts@[t2]@[q2] as int == pcount(keys@, nt, nq, t2, q2, lo as int, i + 1) by {
                    if t2 != t as int {
                        assert(counts@[t2] == before[t2]);
                    } else if q2 != q as int {
                        assert(counts@[t2]@[q2] == before[t2]@[q2]);
                    }
                }
                assert forall|t2: int| 0 <= t2 < nt implies (#[trigger] counts@[t2])@.len() == nq by {
                    if t2 != t as int { assert(counts@[t2] == before[t2]); }
                }
            }
            i = i + 1;
        }
        counts
    }
}

// ------------------------------------------------------------------------------------------------ layout

/// Partition `(t, q)` occupies `st[t][q] .. st[t][q] + cnt[t][q]` of group vector `t` (length `lens[t]`), the
/// partitions of a group one after the other.
pub open spec fn layout_ok(st: Seq<Seq<usize>>, cnt: Seq<Seq<usize>>, lens: Seq<int>, nt: u64, nq: u64) -> bool {
    &&& st.len() == nt && cnt.len() == nt && lens.len() == nt
    &&& forall|t: int| 0 <= t < nt ==> (#[trigger] st[t]).len() == nq && cnt[t].len() == nq
    &&& forall|t: int, q: int| 0 <= t < nt && 0 <= q < nq ==> #[trigger] st[t][q] + cnt[t][q] <= lens[t]
    &&& forall|t: int, q1: int, q2: int| 0 <= t < nt && 0 <= q1 < q2 < nq ==>
            #[trigger] st[t][q1] + cnt[t][q1] <= #[trigger] st[t][q2]
}

/// The nested views of a table.
pub open spec fn tview(c: Seq<Vec<usize>>) -> Seq<Seq<usize>> { c.map_values(|v: Vec<usize>| v@) }

/// The nested views' length and rows.
pub proof fn lemma_tview(c: Seq<Vec<usize>>)
    ensures tview(c).len() == c.len(), forall|i: int| 0 <= i < c.len() ==> #[trigger] tview(c)[i] == c[i]@,
{
}

/// The layout of one worker's counts: per group, the start of each partition and the group's length.
pub fn lay_out(counts: &Vec<Vec<usize>>, nt: u64, nq: u64, Ghost(bound): Ghost<int>) -> (r: (Vec<Vec<usize>>, Vec<usize>))
    requires
        parts_ok(nt, nq), table_shape(counts@, nt, nq), bound <= usize::MAX,
        forall|t: int| 0 <= t < nt ==> #[trigger] sum_row(counts@[t]@, nq as int) <= bound,
    ensures
        table_shape(r.0@, nt, nq), r.1@.len() == nt,
        layout_ok(tview(r.0@), tview(counts@), r.1@.map_values(|x: usize| x as int), nt, nq),
        forall|t: int| 0 <= t < nt ==> #[trigger] r.1@[t] as int == sum_row(counts@[t]@, nq as int),
{
    let mut st: Vec<Vec<usize>> = Vec::new();
    let mut lens: Vec<usize> = Vec::new();
    let mut t: u64 = 0;
    while t < nt
        invariant
            t <= nt, parts_ok(nt, nq), table_shape(counts@, nt, nq), bound <= usize::MAX,
            forall|u: int| 0 <= u < nt ==> #[trigger] sum_row(counts@[u]@, nq as int) <= bound,
            st@.len() == t, lens@.len() == t,
            forall|u: int| 0 <= u < t ==> (#[trigger] st@[u])@.len() == nq,
            forall|u: int| 0 <= u < t ==> #[trigger] lens@[u] as int == sum_row(counts@[u]@, nq as int),
            forall|u: int, q: int| 0 <= u < t && 0 <= q < nq ==> #[trigger] st@[u]@[q] as int == sum_row(counts@[u]@, q),
        decreases nt - t,
    {
        let row = &counts[t as usize];
        let mut s: Vec<usize> = Vec::with_capacity(nq as usize);
        let mut acc: usize = 0;
        let nqu = nq as usize;
        let mut q: usize = 0;
        proof { assert(row@.len() == nq); }
        while q < nqu
            invariant
                nqu as int == nq as int, q <= nq, row@ == counts@[t as int]@, row@.len() == nq, s@.len() == q,
                acc as int == sum_row(row@, q as int),
                sum_row(row@, nq as int) <= bound, bound <= usize::MAX,
                forall|q2: int| 0 <= q2 < q ==> #[trigger] s@[q2] as int == sum_row(row@, q2),
            decreases nq - q,
        {
            s.push(acc);
            proof {
                lemma_sum_row_mono(row@, q as int + 1, nq as int);
                assert(sum_row(row@, q as int + 1) == sum_row(row@, q as int) + row@[q as int] as int);
            }
            acc = acc + row[q];
            q = q + 1;
        }
        let ghost before_st = st@;
        let ghost before_lens = lens@;
        st.push(s);
        lens.push(acc);
        proof {
            assert forall|u: int| 0 <= u < t + 1 implies (#[trigger] st@[u])@.len() == nq by {
                if u < t { assert(st@[u] == before_st[u]); }
            }
            assert forall|u: int| 0 <= u < t + 1 implies #[trigger] lens@[u] as int == sum_row(counts@[u]@, nq as int) by {
                if u < t { assert(lens@[u] == before_lens[u]); }
            }
            assert forall|u: int, q2: int| 0 <= u < t + 1 && 0 <= q2 < nq implies #[trigger] st@[u]@[q2] as int == sum_row(counts@[u]@, q2) by {
                if u < t { assert(st@[u] == before_st[u]); }
            }
        }
        t = t + 1;
    }
    proof {
        let sts = tview(st@);
        let cs = tview(counts@);
        let ls = lens@.map_values(|x: usize| x as int);
        assert forall|u: int, q: int| 0 <= u < nt && 0 <= q < nq implies #[trigger] sts[u][q] + cs[u][q] <= ls[u] by {
            lemma_sum_row_mono(counts@[u]@, q + 1, nq as int);
        }
        assert forall|u: int, q1: int, q2: int| 0 <= u < nt && 0 <= q1 < q2 < nq implies
            #[trigger] sts[u][q1] + cs[u][q1] <= #[trigger] sts[u][q2] by {
            lemma_sum_row_mono(counts@[u]@, q1 + 1, q2);
        }
    }
    (st, lens)
}

/// `c[0] + .. + c[q - 1]`.
pub open spec fn sum_row(c: Seq<usize>, q: int) -> int
    decreases q,
{
    if q <= 0 { 0 } else { sum_row(c, q - 1) + c[q - 1] as int }
}

/// Prefix sums grow.
pub proof fn lemma_sum_row_mono(c: Seq<usize>, a: int, b: int)
    requires 0 <= a <= b,
    ensures sum_row(c, a) <= sum_row(c, b),
    decreases b - a,
{
    if b > a {
        lemma_sum_row_mono(c, a, b - 1);
    }
}

// ------------------------------------------------------------------------------------------------ (key, value) pairs

/// Bound of a stored value (`|v| <= VAL_LIMIT`, e.g. a numeric(15, s) coefficient).
pub open spec fn val_limit() -> int { 1_000_000_000_000_000 }

/// The values of rows `lo..hi` lie within the bound.
pub open spec fn vals_within(vals: Seq<i128>, lo: int, hi: int) -> bool {
    forall|j: int| lo <= j < hi ==> -val_limit() <= #[trigger] vals[j] <= val_limit()
}

/// The group vectors' lengths.
pub open spec fn lens_of<T>(o: Seq<Vec<T>>) -> Seq<int> { o.map_values(|v: Vec<T>| v@.len() as int) }

/// The ghost parameters of a scatter: its range, partition counts and layout.
pub ghost struct PairGhost {
    pub lo: int,
    pub hi: int,
    pub nt: u64,
    pub nq: u64,
    pub st: Seq<Seq<usize>>,
    pub cnt: Seq<Seq<usize>>,
}

// ------------------------------------------------------------------------------------------------ (key, row) pairs

/// The segment `st .. cur` of partition `(t, q)` lists, ascending, rows of `lo..i` in the partition with their keys,
/// and every such row (`rows_ok`), each row from `lo`.
pub open spec fn seg_rows(keys: Seq<i64>, lo: int, i: int, ok: Seq<i64>, orow: Seq<usize>,
    nt: u64, nq: u64, t: int, q: int, st: int, cur: int) -> bool
{
    &&& forall|e: int| st <= e < cur ==> lo <= #[trigger] orow[e] < i && ok[e] == keys[orow[e] as int]
            && in_part(keys[orow[e] as int], nt, nq, t, q)
    &&& forall|e1: int, e2: int| st <= e1 < e2 < cur ==> #[trigger] orow[e1] < #[trigger] orow[e2]
    &&& forall|j: int| lo <= j < i && #[trigger] in_part(keys[j], nt, nq, t, q) ==> exists|e: int| st <= e < cur && orow[e] == j
}

/// Scatter the rows `lo..hi` (key and row number) into their partitions' segments.
pub struct RowScatter {
    pub keys: &'static [i64],
    pub lo: usize,
    pub hi: usize,
    pub nt: u64,
    pub nq: u64,
    pub cursor: Vec<Vec<usize>>,
    pub outk: Vec<Vec<i64>>,
    pub outr: Vec<Vec<usize>>,
    pub st: Ghost<Seq<Seq<usize>>>,
    pub cnt: Ghost<Seq<Seq<usize>>>,
}

/// The output: the group vectors of keys and rows.
pub struct RowsOut {
    pub outk: Vec<Vec<i64>>,
    pub outr: Vec<Vec<usize>>,
}

pub open spec fn rows_pre(s: RowScatter) -> bool {
    &&& s.lo <= s.hi <= s.keys@.len()
    &&& parts_ok(s.nt, s.nq)
    &&& table_shape(s.cursor@, s.nt, s.nq) && tview(s.cursor@) == s.st@
    &&& s.outk@.len() == s.nt && s.outr@.len() == s.nt
    &&& forall|t: int| 0 <= t < s.nt ==> (#[trigger] s.outk@[t])@.len() == s.outr@[t]@.len()
    &&& layout_ok(s.st@, s.cnt@, lens_of(s.outk@), s.nt, s.nq)
    &&& forall|t: int, q: int| 0 <= t < s.nt && 0 <= q < s.nq ==>
            #[trigger] s.cnt@[t][q] as int == pcount(s.keys@, s.nt, s.nq, t, q, s.lo as int, s.hi as int)
}

pub open spec fn rows_post(s: RowScatter, o: RowsOut) -> bool {
    &&& o.outk@.len() == s.nt && o.outr@.len() == s.nt
    &&& lens_of(o.outk@) == lens_of(s.outk@)
    &&& forall|t: int| 0 <= t < s.nt ==> (#[trigger] o.outk@[t])@.len() == o.outr@[t]@.len()
    &&& forall|t: int, q: int| 0 <= t < s.nt && 0 <= q < s.nq ==>
            #[trigger] seg_rows(s.keys@, s.lo as int, s.hi as int, o.outk@[t]@, o.outr@[t]@, s.nt, s.nq, t, q,
                s.st@[t][q] as int, s.st@[t][q] + s.cnt@[t][q])
}

impl WorkerTask for RowScatter {
    type Output = RowsOut;

    open spec fn pre(&self) -> bool { rows_pre(*self) }

    open spec fn post(&self, o: RowsOut) -> bool { rows_post(*self, o) }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (o: RowsOut) {
        let keys = self.keys;
        let (lo, hi, nt, nq) = (self.lo, self.hi, self.nt, self.nq);
        let ghost st = self.st@;
        let ghost cnt = self.cnt@;
        let ghost lens = lens_of(self.outk@);
        let mut cursor = self.cursor;
        let mut outk = self.outk;
        let mut outr = self.outr;
        proof {
            assert forall|t: int, q: int| 0 <= t < nt && 0 <= q < nq implies #[trigger] seg_rows(keys@, lo as int, lo as int,
                outk@[t]@, outr@[t]@, nt, nq, t, q, st[t][q] as int, cursor@[t]@[q] as int) by {
                assert(cursor@[t]@[q] == st[t][q]);
            }
        }
        let mut i = lo;
        while i < hi
            invariant
                lo <= i <= hi, hi <= keys@.len(),
                keys@ == self.keys@, lo == self.lo, hi == self.hi, nt == self.nt, nq == self.nq,
                st == self.st@, cnt == self.cnt@, lens == lens_of(self.outk@),
                parts_ok(nt, nq),
                table_shape(cursor@, nt, nq),
                outk@.len() == nt, outr@.len() == nt, lens_of(outk@) == lens,
                forall|t: int| 0 <= t < nt ==> (#[trigger] outk@[t])@.len() == outr@[t]@.len(),
                layout_ok(st, cnt, lens, nt, nq),
                forall|t: int, q: int| 0 <= t < nt && 0 <= q < nq ==>
                    #[trigger] cnt[t][q] as int == pcount(keys@, nt, nq, t, q, lo as int, hi as int),
                forall|t: int, q: int| 0 <= t < nt && 0 <= q < nq ==>
                    #[trigger] cursor@[t]@[q] as int == st[t][q] + pcount(keys@, nt, nq, t, q, lo as int, i as int),
                forall|t: int, q: int| 0 <= t < nt && 0 <= q < nq ==>
                    #[trigger] seg_rows(keys@, lo as int, i as int, outk@[t]@, outr@[t]@, nt, nq, t, q, st[t][q] as int, cursor@[t]@[q] as int),
            decreases hi - i,
        {
            let k = keys[i];
            let t = part_exec(k, nt);
            let q = sub_exec(k, nq);
            proof {
                assert(in_part(k, nt, nq, t as int, q as int));
                assert(cursor@[t as int]@.len() == nq);
                lemma_pcount(keys@, nt, nq, t as int, q as int, lo as int, i as int + 1, hi as int);
            }
            let c = cursor[t][q];
            proof {
                assert(c < st[t as int][q as int] + cnt[t as int][q as int]);
                assert(st[t as int][q as int] + cnt[t as int][q as int] <= lens[t as int]);
            }
            let len_t = outk[t].len();
            let ghost ok0 = outk@;
            let ghost or0 = outr@;
            let ghost cur0 = cursor@;
            outk[t][c] = k;
            outr[t][c] = i;
            cursor[t][q] = c + 1;
            proof {
                lemma_row_step(PairGhost { lo: lo as int, hi: hi as int, nt, nq, st, cnt }, keys@, i as int, k, t as int, q as int, c as int, ok0, or0, cur0, outk@, outr@, cursor@);
            }
            i = i + 1;
        }
        proof {
            assert forall|t: int, q: int| 0 <= t < nt && 0 <= q < nq implies #[trigger] seg_rows(keys@, lo as int, hi as int,
                outk@[t]@, outr@[t]@, nt, nq, t, q, st[t][q] as int, st[t][q] + cnt[t][q]) by {
                assert(cursor@[t]@[q] as int == st[t][q] + cnt[t][q]);
                assert(seg_rows(keys@, lo as int, i as int, outk@[t]@, outr@[t]@, nt, nq, t, q, st[t][q] as int, cursor@[t]@[q] as int));
            }
        }
        RowsOut { outk, outr }
    }
}

/// One row `i` of key `k` (partition `(t, q)`), written at `c` of group vector `t`, keeps the scatter invariant.
proof fn lemma_row_step(sc: PairGhost, keys: Seq<i64>, i: int, k: i64, t: int, q: int, c: int,
    ok0: Seq<Vec<i64>>, or0: Seq<Vec<usize>>, cur0: Seq<Vec<usize>>,
    ok1: Seq<Vec<i64>>, or1: Seq<Vec<usize>>, cur1: Seq<Vec<usize>>)
    requires
        0 <= sc.lo <= i < sc.hi, sc.hi <= keys.len(), sc.hi <= usize::MAX, keys[i] == k,
        parts_ok(sc.nt, sc.nq), 0 <= t < sc.nt, 0 <= q < sc.nq, in_part(k, sc.nt, sc.nq, t, q),
        table_shape(cur0, sc.nt, sc.nq),
        ok0.len() == sc.nt, or0.len() == sc.nt,
        forall|u: int| 0 <= u < sc.nt ==> (#[trigger] ok0[u])@.len() == or0[u]@.len(),
        layout_ok(sc.st, sc.cnt, lens_of(ok0), sc.nt, sc.nq),
        forall|u: int, r: int| 0 <= u < sc.nt && 0 <= r < sc.nq ==>
            #[trigger] sc.cnt[u][r] as int == pcount(keys, sc.nt, sc.nq, u, r, sc.lo, sc.hi),
        forall|u: int, r: int| 0 <= u < sc.nt && 0 <= r < sc.nq ==>
            #[trigger] cur0[u]@[r] as int == sc.st[u][r] + pcount(keys, sc.nt, sc.nq, u, r, sc.lo, i),
        forall|u: int, r: int| 0 <= u < sc.nt && 0 <= r < sc.nq ==>
            #[trigger] seg_rows(keys, sc.lo, i, ok0[u]@, or0[u]@, sc.nt, sc.nq, u, r, sc.st[u][r] as int, cur0[u]@[r] as int),
        c == cur0[t]@[q],
        c < ok0[t]@.len(), c + 1 <= usize::MAX,
        ok1.len() == ok0.len(), or1.len() == or0.len(), cur1.len() == cur0.len(),
        forall|u: int| 0 <= u < ok0.len() && u != t ==> #[trigger] ok1[u] == ok0[u],
        forall|u: int| 0 <= u < or0.len() && u != t ==> #[trigger] or1[u] == or0[u],
        forall|u: int| 0 <= u < cur0.len() && u != t ==> #[trigger] cur1[u] == cur0[u],
        ok1[t]@ == ok0[t]@.update(c, k), or1[t]@ == or0[t]@.update(c, i as usize),
        cur1[t]@ == cur0[t]@.update(q, (c + 1) as usize),
    ensures
        table_shape(cur1, sc.nt, sc.nq),
        ok1.len() == sc.nt, or1.len() == sc.nt, lens_of(ok1) == lens_of(ok0),
        forall|u: int| 0 <= u < sc.nt ==> (#[trigger] ok1[u])@.len() == or1[u]@.len(),
        forall|u: int, r: int| 0 <= u < sc.nt && 0 <= r < sc.nq ==>
            #[trigger] cur1[u]@[r] as int == sc.st[u][r] + pcount(keys, sc.nt, sc.nq, u, r, sc.lo, i + 1),
        forall|u: int, r: int| 0 <= u < sc.nt && 0 <= r < sc.nq ==>
            #[trigger] seg_rows(keys, sc.lo, i + 1, ok1[u]@, or1[u]@, sc.nt, sc.nq, u, r, sc.st[u][r] as int, cur1[u]@[r] as int),
{
    let (nt, nq, lo) = (sc.nt, sc.nq, sc.lo);
    let st = sc.st;
    let cnt = sc.cnt;
    assert(lens_of(ok1) =~= lens_of(ok0)) by {
        assert forall|u: int| 0 <= u < ok1.len() implies lens_of(ok1)[u] == lens_of(ok0)[u] by {
            if u == t { assert(ok1[u]@.len() == ok0[u]@.len()); }
        }
    }
    assert forall|u: int| 0 <= u < nt implies (#[trigger] cur1[u])@.len() == nq by {}
    assert forall|u: int| 0 <= u < nt implies (#[trigger] ok1[u])@.len() == or1[u]@.len() by {}
    assert forall|u: int, r: int| 0 <= u < nt && 0 <= r < nq implies
        #[trigger] cur1[u]@[r] as int == st[u][r] + pcount(keys, nt, nq, u, r, lo, i + 1) by {
        assert(pcount(keys, nt, nq, u, r, lo, i + 1) == pcount(keys, nt, nq, u, r, lo, i)
            + if in_part(keys[i], nt, nq, u, r) { 1nat } else { 0nat });
        assert(cur0[u]@[r] as int == st[u][r] + pcount(keys, nt, nq, u, r, lo, i));
        if u == t && r == q {
            assert(cur1[u]@[r] as int == c + 1);
        } else if u == t {
            assert(cur1[u]@[r] == cur0[u]@[r]);
            assert(!in_part(keys[i], nt, nq, u, r));
        } else {
            assert(cur1[u] == cur0[u]);
            assert(!in_part(keys[i], nt, nq, u, r));
        }
    }
    assert forall|u: int, r: int| 0 <= u < nt && 0 <= r < nq implies
        #[trigger] seg_rows(keys, lo, i + 1, ok1[u]@, or1[u]@, nt, nq, u, r, st[u][r] as int, cur1[u]@[r] as int) by {
        let s0 = st[u][r] as int;
        let e0 = cur0[u]@[r] as int;
        let (k0, r0) = (ok0[u]@, or0[u]@);
        let (k1, r1) = (ok1[u]@, or1[u]@);
        let e1 = cur1[u]@[r] as int;
        assert(seg_rows(keys, lo, i, k0, r0, nt, nq, u, r, s0, e0));
        lemma_pcount(keys, nt, nq, u, r, lo, i, sc.hi);
        if u == t && r == q {
            assert(e1 == c + 1 && e0 == c);
            assert forall|e: int| s0 <= e < e1 implies lo <= #[trigger] r1[e] < i + 1 && k1[e] == keys[r1[e] as int]
                && in_part(keys[r1[e] as int], nt, nq, u, r) by {
                if e < c { assert(r1[e] == r0[e] && k1[e] == k0[e]); }
            }
            assert forall|e1x: int, e2x: int| s0 <= e1x < e2x < e1 implies #[trigger] r1[e1x] < #[trigger] r1[e2x] by {
                if e2x < c { assert(r1[e1x] == r0[e1x] && r1[e2x] == r0[e2x]); } else { assert(r1[e1x] == r0[e1x]); }
            }
            assert forall|j: int| lo <= j < i + 1 && #[trigger] in_part(keys[j], nt, nq, u, r) implies
                exists|e: int| s0 <= e < e1 && r1[e] == j by {
                if j < i {
                    let e = choose|e: int| s0 <= e < e0 && r0[e] == j;
                    assert(r1[e] == j);
                } else {
                    assert(r1[c] == j);
                }
            }
        } else {
            assert(!in_part(keys[i], nt, nq, u, r)) by {
                if u == t { assert(sub_of(keys[i], nq) == q); }
            }
            if u == t {
                if r < q {
                    assert(st[u][r] + cnt[u][r] <= st[u][q]);
                } else {
                    assert(st[u][q] + cnt[u][q] <= st[u][r]);
                    lemma_pcount(keys, nt, nq, u, q, lo, i + 1, sc.hi);
                }
                assert(e1 == e0);
                assert forall|e: int| s0 <= e < e0 implies r1[e] == r0[e] && k1[e] == k0[e] by {
                    assert(e != c);
                }
            } else {
                assert(ok1[u] == ok0[u] && or1[u] == or0[u] && cur1[u] == cur0[u]);
            }
            assert forall|j: int| lo <= j < i + 1 && #[trigger] in_part(keys[j], nt, nq, u, r) implies
                exists|e: int| s0 <= e < e1 && r1[e] == j by {
                let e = choose|e: int| s0 <= e < e0 && r0[e] == j;
                assert(r1[e] == j);
            }
        }
    }
}

/// Take vector `i` out of a vector of vectors (leaving an empty one).
pub fn take_at<T>(v: &mut Vec<Vec<T>>, i: usize) -> (r: Vec<T>)
    requires i < old(v)@.len(),
    ensures
        r == old(v)@[i as int], final(v)@.len() == old(v)@.len(),
        forall|j: int| 0 <= j < old(v)@.len() && j != i ==> final(v)@[j] == old(v)@[j],
{
    let mut tmp: Vec<T> = Vec::new();
    std::mem::swap(&mut v[i], &mut tmp);
    tmp
}

} // verus!
