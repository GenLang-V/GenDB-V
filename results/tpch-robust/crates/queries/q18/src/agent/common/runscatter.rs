//! Run-collapsing hash partitioning of `(key, value)` rows (see `common::scatter` for the partitions and the layout):
//! consecutive rows of a range with equal keys form a run of at most `RUN_MAX` rows, and a run becomes one pair
//! `(key, sum of its values)` in its key's partition. On rows clustered by key this writes one pair per key instead
//! of one per row; on rows in any other order it writes one pair per row, as a plain scatter would. The run cap keeps
//! a pair's value within `RUN_MAX` times the value bound, so it fits an `i64`.
//!
//! `rl(i)` is the length of the run open before row `i`, `ends(i)` that row `i` closes its run (the range's last row,
//! a different key next, or `RUN_MAX` rows); `rcount` counts the closing rows of a partition (`RunCountTask`), which
//! is the partition's number of pairs. After `RunScatter` every key of a partition has, over the partition's
//! segment, the sum of its values over the range, and occurs in the segment iff it occurs in the range (`seg_runs`).
//! General: no query, table or column is named.
use vstd::prelude::*;
use crate::gendb_entry::parallel::WorkerTask;
use crate::agent::common::hashing::*;
use crate::agent::common::keysum::*;
use crate::agent::common::scatter::*;

verus! {

/// Most rows of one run.
pub const RUN_MAX: usize = 4096;

/// Bound of a pair's value: `RUN_MAX` values within `val_limit`.
pub open spec fn run_limit() -> int { 4096 * val_limit() }

/// The length of the run open before row `i` of the range `lo..hi` (0: row `i` starts a run).
pub open spec fn rl(keys: Seq<i64>, lo: int, hi: int, i: int) -> int
    decreases i - lo,
{
    if i <= lo {
        0
    } else {
        let p = rl(keys, lo, hi, i - 1);
        if i >= hi || keys[i] != keys[i - 1] || p + 1 >= RUN_MAX { 0 } else { p + 1 }
    }
}

/// Row `i` closes its run.
pub open spec fn ends(keys: Seq<i64>, lo: int, hi: int, i: int) -> bool {
    i + 1 >= hi || keys[i + 1] != keys[i] || rl(keys, lo, hi, i) + 1 >= RUN_MAX
}

/// `rl` after row `i` follows `ends`; runs are shorter than `RUN_MAX`; an open run continues the previous row's key.
pub proof fn lemma_rl(keys: Seq<i64>, lo: int, hi: int, i: int)
    requires lo <= i,
    ensures
        rl(keys, lo, hi, i + 1) == if ends(keys, lo, hi, i) { 0 } else { rl(keys, lo, hi, i) + 1 },
        0 <= rl(keys, lo, hi, i) < RUN_MAX,
        rl(keys, lo, hi, i) > 0 ==> i > lo && !ends(keys, lo, hi, i - 1) && i < hi && keys[i] == keys[i - 1],
    decreases i - lo,
{
    if i > lo {
        lemma_rl(keys, lo, hi, i - 1);
    }
}

/// Closing rows of partition `(t, q)` among the rows `lo..i` of the range `lo..hi`.
pub open spec fn rcount(keys: Seq<i64>, lo: int, hi: int, nt: u64, nq: u64, t: int, q: int, i: int) -> nat
    decreases i - lo,
{
    if i <= lo { 0 } else {
        rcount(keys, lo, hi, nt, nq, t, q, i - 1)
            + if ends(keys, lo, hi, i - 1) && in_part(keys[i - 1], nt, nq, t, q) { 1nat } else { 0nat }
    }
}

/// `rcount` is at most the rows counted and grows with them.
pub proof fn lemma_rcount(keys: Seq<i64>, lo: int, hi: int, nt: u64, nq: u64, t: int, q: int, mid: int, i: int)
    requires lo <= mid <= i,
    ensures
        rcount(keys, lo, hi, nt, nq, t, q, i) <= i - lo,
        rcount(keys, lo, hi, nt, nq, t, q, mid) <= rcount(keys, lo, hi, nt, nq, t, q, i),
    decreases i - lo,
{
    if i > mid {
        lemma_rcount(keys, lo, hi, nt, nq, t, q, mid, i - 1);
    } else if i > lo {
        lemma_rcount(keys, lo, hi, nt, nq, t, q, mid - 1, i - 1);
    }
}

/// The pairs of group `t` in its partitions `0..qn`.
pub open spec fn sumr(keys: Seq<i64>, lo: int, hi: int, nt: u64, nq: u64, t: int, qn: int, i: int) -> int
    decreases qn,
{
    if qn <= 0 { 0 } else { sumr(keys, lo, hi, nt, nq, t, qn - 1, i) + rcount(keys, lo, hi, nt, nq, t, qn - 1, i) }
}

/// One more row: `sumr` grows by one when the row closes a run of group `t` in one of the partitions `0..qn`.
pub proof fn lemma_sumr_step(keys: Seq<i64>, lo: int, hi: int, nt: u64, nq: u64, t: int, qn: int, i: int)
    requires lo < i, 0 <= qn, parts_ok(nt, nq),
    ensures sumr(keys, lo, hi, nt, nq, t, qn, i) == sumr(keys, lo, hi, nt, nq, t, qn, i - 1)
        + (if ends(keys, lo, hi, i - 1) && grp_of(keys[i - 1], nt) == t && sub_of(keys[i - 1], nq) < qn { 1int } else { 0int }),
    decreases qn,
{
    if qn > 0 {
        lemma_sumr_step(keys, lo, hi, nt, nq, t, qn - 1, i);
    } else {
        lemma_sub_range(keys[i - 1], nq);
    }
}

proof fn lemma_sumr_zero(keys: Seq<i64>, lo: int, hi: int, nt: u64, nq: u64, t: int, qn: int, i: int)
    requires i <= lo, 0 <= qn,
    ensures sumr(keys, lo, hi, nt, nq, t, qn, i) == 0,
    decreases qn,
{
    if qn > 0 { lemma_sumr_zero(keys, lo, hi, nt, nq, t, qn - 1, i); }
}

/// `sumr` counts at most the range's rows.
pub proof fn lemma_sumr_bound(keys: Seq<i64>, lo: int, hi: int, nt: u64, nq: u64, t: int, qn: int, i: int)
    requires lo <= i, 0 <= qn, parts_ok(nt, nq),
    ensures 0 <= sumr(keys, lo, hi, nt, nq, t, qn, i) <= i - lo,
    decreases i - lo,
{
    if i > lo {
        lemma_sumr_step(keys, lo, hi, nt, nq, t, qn, i);
        lemma_sumr_bound(keys, lo, hi, nt, nq, t, qn, i - 1);
    } else {
        lemma_sumr_zero(keys, lo, hi, nt, nq, t, qn, i);
    }
}

/// A row of run counts sums to `sumr`.
pub proof fn lemma_sum_row_runs(c: Seq<usize>, keys: Seq<i64>, lo: int, hi: int, nt: u64, nq: u64, t: int, qn: int, i: int)
    requires 0 <= qn <= c.len(), forall|q: int| 0 <= q < qn ==> #[trigger] c[q] as int == rcount(keys, lo, hi, nt, nq, t, q, i),
    ensures sum_row(c, qn) == sumr(keys, lo, hi, nt, nq, t, qn, i),
    decreases qn,
{
    if qn > 0 { lemma_sum_row_runs(c, keys, lo, hi, nt, nq, t, qn - 1, i); }
}

// ------------------------------------------------------------------------------------------------ counting

/// Count the pairs (closing rows of runs) of each partition among the rows `lo..hi`.
pub struct RunCountTask {
    pub keys: &'static [i64],
    pub lo: usize,
    pub hi: usize,
    pub nt: u64,
    pub nq: u64,
    pub counts: Vec<Vec<usize>>,
}

pub open spec fn rcount_pre(c: RunCountTask) -> bool {
    &&& c.lo <= c.hi <= c.keys@.len()
    &&& parts_ok(c.nt, c.nq)
    &&& table_shape(c.counts@, c.nt, c.nq)
    &&& forall|t: int, q: int| 0 <= t < c.nt && 0 <= q < c.nq ==> #[trigger] c.counts@[t]@[q] == 0
}

pub open spec fn rcount_post(c: RunCountTask, out: Vec<Vec<usize>>) -> bool {
    &&& table_shape(out@, c.nt, c.nq)
    &&& forall|t: int, q: int| 0 <= t < c.nt && 0 <= q < c.nq ==>
            #[trigger] out@[t]@[q] as int == rcount(c.keys@, c.lo as int, c.hi as int, c.nt, c.nq, t, q, c.hi as int)
}

impl WorkerTask for RunCountTask {
    type Output = Vec<Vec<usize>>;

    open spec fn pre(&self) -> bool { rcount_pre(*self) }

    open spec fn post(&self, out: Vec<Vec<usize>>) -> bool { rcount_post(*self, out) }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: Vec<Vec<usize>>) {
        let keys = self.keys;
        let (lo, hi, nt, nq) = (self.lo, self.hi, self.nt, self.nq);
        let mut counts = self.counts;
        let mut run: usize = 0;
        let mut i = lo;
        while i < hi
            invariant
                lo <= i <= hi, hi <= keys@.len(), keys@ == self.keys@, lo == self.lo, hi == self.hi,
                nt == self.nt, nq == self.nq, parts_ok(nt, nq),
                run as int == rl(keys@, lo as int, hi as int, i as int),
                table_shape(counts@, nt, nq),
                forall|t: int, q: int| 0 <= t < nt && 0 <= q < nq ==>
                    #[trigger] counts@[t]@[q] as int == rcount(keys@, lo as int, hi as int, nt, nq, t, q, i as int),
            decreases hi - i,
        {
            let k = keys[i];
            proof { lemma_rl(keys@, lo as int, hi as int, i as int); }
            let closes = i + 1 >= hi || keys[i + 1] != k || run + 1 >= RUN_MAX;
            proof { assert(closes == ends(keys@, lo as int, hi as int, i as int)); }
            if closes {
                let t = part_exec(k, nt);
                let q = sub_exec(k, nq);
                let ghost before = counts@;
                proof {
                    lemma_rcount(keys@, lo as int, hi as int, nt, nq, t as int, q as int, i as int, i as int);
                    assert(counts@[t as int]@.len() == nq);
                }
                let c = counts[t][q];
                counts[t][q] = c + 1;
                run = 0;
                proof {
                    assert forall|t2: int, q2: int| 0 <= t2 < nt && 0 <= q2 < nq implies
                        #[trigger] counts@[t2]@[q2] as int == rcount(keys@, lo as int, hi as int, nt, nq, t2, q2, i + 1) by {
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
            } else {
                run = run + 1;
            }
            i = i + 1;
        }
        counts
    }
}

// ------------------------------------------------------------------------------------------------ scattering

/// Every value of the group vectors lies within the pair bound.
pub open spec fn pairs_within(outv: Seq<Vec<i64>>) -> bool {
    forall|t: int, e: int| 0 <= t < outv.len() && 0 <= e < outv[t]@.len() ==> -run_limit() <= #[trigger] outv[t]@[e] <= run_limit()
}

/// The value the open run adds to key `v`: `csum` when the run (of length `run`) is of key `v`.
pub open spec fn open_part(keys: Seq<i64>, i: int, run: int, csum: int, v: i64) -> int {
    if run > 0 && keys[i - 1] == v { csum } else { 0 }
}

/// Over the segment of partition `(t, q)` written up to `cur` (from `st`), every key of the partition has, with the
/// open run, its sum over the rows `lo..i`, and occurs iff it occurs in the rows.
pub open spec fn seg_runs(keys: Seq<i64>, vals: Seq<i128>, lo: int, i: int, run: int, csum: int, ok: Seq<i64>, ov: Seq<i64>,
    nt: u64, nq: u64, t: int, q: int, st: int, cur: int) -> bool
{
    forall|v: i64| #[trigger] in_part(v, nt, nq, t, q) ==>
        ksum(ok, widen(ov), v, st, cur) + open_part(keys, i, run, csum, v) == ksum(keys, vals, v, lo, i)
        && (kcount(ok, v, st, cur) > 0 || (run > 0 && keys[i - 1] == v)) == (kcount(keys, v, lo, i) > 0)
}

/// The finished segment: sums and occurrence over the whole range.
pub open spec fn seg_sums(keys: Seq<i64>, vals: Seq<i128>, lo: int, hi: int, ok: Seq<i64>, ov: Seq<i64>,
    nt: u64, nq: u64, t: int, q: int, st: int, cur: int) -> bool
{
    forall|v: i64| #[trigger] in_part(v, nt, nq, t, q) ==>
        ksum(ok, widen(ov), v, st, cur) == ksum(keys, vals, v, lo, hi)
        && (kcount(ok, v, st, cur) > 0) == (kcount(keys, v, lo, hi) > 0)
}

/// Scatter the `(key, value)` rows `lo..hi`, one pair per run, into their partitions' segments.
pub struct RunScatter {
    pub keys: &'static [i64],
    pub vals: &'static [i128],
    pub lo: usize,
    pub hi: usize,
    pub nt: u64,
    pub nq: u64,
    pub cursor: Vec<Vec<usize>>,
    pub outk: Vec<Vec<i64>>,
    pub outv: Vec<Vec<i64>>,
    pub st: Ghost<Seq<Seq<usize>>>,
    pub cnt: Ghost<Seq<Seq<usize>>>,
}

/// The output: the group vectors of keys and values.
pub struct PairsOut {
    pub outk: Vec<Vec<i64>>,
    pub outv: Vec<Vec<i64>>,
}

pub open spec fn runs_pre(s: RunScatter) -> bool {
    &&& s.lo <= s.hi <= s.keys@.len() && s.vals@.len() == s.keys@.len()
    &&& vals_within(s.vals@, s.lo as int, s.hi as int)
    &&& parts_ok(s.nt, s.nq)
    &&& table_shape(s.cursor@, s.nt, s.nq) && tview(s.cursor@) == s.st@
    &&& s.outk@.len() == s.nt && s.outv@.len() == s.nt
    &&& forall|t: int| 0 <= t < s.nt ==> (#[trigger] s.outk@[t])@.len() == s.outv@[t]@.len()
    &&& pairs_within(s.outv@)
    &&& layout_ok(s.st@, s.cnt@, lens_of(s.outk@), s.nt, s.nq)
    &&& forall|t: int, q: int| 0 <= t < s.nt && 0 <= q < s.nq ==>
            #[trigger] s.cnt@[t][q] as int == rcount(s.keys@, s.lo as int, s.hi as int, s.nt, s.nq, t, q, s.hi as int)
}

/// What the scatter guarantees: same vector lengths, bounded values, and every partition's segment sums.
pub open spec fn runs_post(s: RunScatter, o: PairsOut) -> bool {
    &&& o.outk@.len() == s.nt && o.outv@.len() == s.nt
    &&& lens_of(o.outk@) == lens_of(s.outk@)
    &&& forall|t: int| 0 <= t < s.nt ==> (#[trigger] o.outk@[t])@.len() == o.outv@[t]@.len()
    &&& pairs_within(o.outv@)
    &&& forall|t: int, q: int| 0 <= t < s.nt && 0 <= q < s.nq ==>
            #[trigger] seg_sums(s.keys@, s.vals@, s.lo as int, s.hi as int, o.outk@[t]@, o.outv@[t]@, s.nt, s.nq, t, q,
                s.st@[t][q] as int, s.st@[t][q] + s.cnt@[t][q])
}

impl WorkerTask for RunScatter {
    type Output = PairsOut;

    open spec fn pre(&self) -> bool { runs_pre(*self) }

    open spec fn post(&self, o: PairsOut) -> bool { runs_post(*self, o) }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (o: PairsOut) {
        let keys = self.keys;
        let vals = self.vals;
        let (lo, hi, nt, nq) = (self.lo, self.hi, self.nt, self.nq);
        let ghost st = self.st@;
        let ghost cnt = self.cnt@;
        let ghost lens = lens_of(self.outk@);
        let mut cursor = self.cursor;
        let mut outk = self.outk;
        let mut outv = self.outv;
        let mut run: usize = 0;
        let mut csum: i128 = 0;
        proof {
            assert forall|t: int, q: int| 0 <= t < nt && 0 <= q < nq implies #[trigger] seg_runs(keys@, vals@, lo as int, lo as int, 0, 0,
                outk@[t]@, outv@[t]@, nt, nq, t, q, st[t][q] as int, cursor@[t]@[q] as int) by {
                assert(cursor@[t]@[q] == st[t][q]);
                assert forall|v: i64| #[trigger] in_part(v, nt, nq, t, q) implies
                    ksum(outk@[t]@, widen(outv@[t]@), v, st[t][q] as int, st[t][q] as int) + open_part(keys@, lo as int, 0, 0, v)
                        == ksum(keys@, vals@, v, lo as int, lo as int)
                    && (kcount(outk@[t]@, v, st[t][q] as int, st[t][q] as int) > 0 || (0int > 0 && keys@[lo - 1] == v))
                        == (kcount(keys@, v, lo as int, lo as int) > 0) by {
                    lemma_k_empty(outk@[t]@, widen(outv@[t]@), v, st[t][q] as int);
                    lemma_k_empty(keys@, vals@, v, lo as int);
                }
            }
        }
        let mut i = lo;
        while i < hi
            invariant
                lo <= i <= hi, hi <= keys@.len(), vals@.len() == keys@.len(),
                keys@ == self.keys@, vals@ == self.vals@, lo == self.lo, hi == self.hi, nt == self.nt, nq == self.nq,
                st == self.st@, cnt == self.cnt@, lens == lens_of(self.outk@),
                vals_within(vals@, lo as int, hi as int), parts_ok(nt, nq),
                run as int == rl(keys@, lo as int, hi as int, i as int),
                run == 0 ==> csum == 0,
                -(run as int) * val_limit() <= csum <= (run as int) * val_limit(),
                table_shape(cursor@, nt, nq),
                outk@.len() == nt, outv@.len() == nt, lens_of(outk@) == lens,
                forall|t: int| 0 <= t < nt ==> (#[trigger] outk@[t])@.len() == outv@[t]@.len(),
                pairs_within(outv@),
                layout_ok(st, cnt, lens, nt, nq),
                forall|t: int, q: int| 0 <= t < nt && 0 <= q < nq ==>
                    #[trigger] cnt[t][q] as int == rcount(keys@, lo as int, hi as int, nt, nq, t, q, hi as int),
                forall|t: int, q: int| 0 <= t < nt && 0 <= q < nq ==>
                    #[trigger] cursor@[t]@[q] as int == st[t][q] + rcount(keys@, lo as int, hi as int, nt, nq, t, q, i as int),
                forall|t: int, q: int| 0 <= t < nt && 0 <= q < nq ==>
                    #[trigger] seg_runs(keys@, vals@, lo as int, i as int, run as int, csum as int, outk@[t]@, outv@[t]@, nt, nq, t, q,
                        st[t][q] as int, cursor@[t]@[q] as int),
            decreases hi - i,
        {
            let k = keys[i];
            let x = vals[i];
            proof {
                lemma_rl(keys@, lo as int, hi as int, i as int);
                assert(-val_limit() <= vals@[i as int] <= val_limit());
                assert(-(run as int + 1) * val_limit() <= csum + x <= (run as int + 1) * val_limit()) by (nonlinear_arith)
                    requires -(run as int) * val_limit() <= csum <= (run as int) * val_limit(),
                        -val_limit() <= x <= val_limit(), val_limit() == 1_000_000_000_000_000int, run < RUN_MAX;
            }
            let s = csum + x;
            let closes = i + 1 >= hi || keys[i + 1] != k || run + 1 >= RUN_MAX;
            proof { assert(closes == ends(keys@, lo as int, hi as int, i as int)); }
            if closes {
                let t = part_exec(k, nt);
                let q = sub_exec(k, nq);
                proof {
                    assert(in_part(k, nt, nq, t as int, q as int));
                    assert(cursor@[t as int]@.len() == nq);
                    lemma_rcount(keys@, lo as int, hi as int, nt, nq, t as int, q as int, i as int + 1, hi as int);
                    assert(-run_limit() <= s <= run_limit()) by (nonlinear_arith)
                        requires -(run as int + 1) * val_limit() <= s <= (run as int + 1) * val_limit(),
                            val_limit() == 1_000_000_000_000_000int, run < RUN_MAX, run_limit() == 4096 * val_limit();
                }
                let c = cursor[t][q];
                proof {
                    assert(c < st[t as int][q as int] + cnt[t as int][q as int]);
                    assert(st[t as int][q as int] + cnt[t as int][q as int] <= lens[t as int]);
                    assert(c < outk@[t as int]@.len());
                }
                let len_t = outk[t].len();
                let ghost ok0 = outk@;
                let ghost ov0 = outv@;
                let ghost cur0 = cursor@;
                outk[t][c] = k;
                outv[t][c] = s as i64;
                cursor[t][q] = c + 1;
                proof {
                    lemma_run_emit(PairGhost { lo: lo as int, hi: hi as int, nt, nq, st, cnt }, keys@, vals@, i as int, k, x,
                        run as int, csum as int, s as int, t as int, q as int, c as int, ok0, ov0, cur0, outk@, outv@, cursor@);
                }
                run = 0;
                csum = 0;
            } else {
                proof {
                    lemma_run_continue(PairGhost { lo: lo as int, hi: hi as int, nt, nq, st, cnt }, keys@, vals@, i as int, k, x,
                        run as int, csum as int, outk@, outv@, cursor@);
                }
                run = run + 1;
                csum = s;
            }
            i = i + 1;
        }
        proof {
            assert forall|t: int, q: int| 0 <= t < nt && 0 <= q < nq implies #[trigger] seg_sums(keys@, vals@, lo as int, hi as int,
                outk@[t]@, outv@[t]@, nt, nq, t, q, st[t][q] as int, st[t][q] + cnt[t][q]) by {
                assert(cursor@[t]@[q] as int == st[t][q] + cnt[t][q]);
                lemma_rl(keys@, lo as int, hi as int, hi as int);
                assert(seg_runs(keys@, vals@, lo as int, hi as int, run as int, csum as int, outk@[t]@, outv@[t]@, nt, nq, t, q,
                    st[t][q] as int, cursor@[t]@[q] as int));
                assert(run == 0) by {
                    if hi > lo { lemma_rl(keys@, lo as int, hi as int, hi as int - 1); }
                }
                assert forall|v: i64| #[trigger] in_part(v, nt, nq, t, q) implies
                    ksum(outk@[t]@, widen(outv@[t]@), v, st[t][q] as int, st[t][q] + cnt[t][q]) == ksum(keys@, vals@, v, lo as int, hi as int)
                    && (kcount(outk@[t]@, v, st[t][q] as int, st[t][q] + cnt[t][q]) > 0) == (kcount(keys@, v, lo as int, hi as int) > 0) by {
                    assert(open_part(keys@, hi as int, 0, 0, v) == 0);
                }
            }
        }
        PairsOut { outk, outv }
    }
}

/// The scatter state after rows `lo..i`, for every partition.
pub open spec fn runs_state(sc: PairGhost, keys: Seq<i64>, vals: Seq<i128>, i: int, run: int, csum: int,
    ok: Seq<Vec<i64>>, ov: Seq<Vec<i64>>, cur: Seq<Vec<usize>>) -> bool
{
    &&& table_shape(cur, sc.nt, sc.nq)
    &&& ok.len() == sc.nt && ov.len() == sc.nt
    &&& forall|u: int| 0 <= u < sc.nt ==> (#[trigger] ok[u])@.len() == ov[u]@.len()
    &&& pairs_within(ov)
    &&& forall|u: int, r: int| 0 <= u < sc.nt && 0 <= r < sc.nq ==>
            #[trigger] cur[u]@[r] as int == sc.st[u][r] + rcount(keys, sc.lo, sc.hi, sc.nt, sc.nq, u, r, i)
    &&& forall|u: int, r: int| 0 <= u < sc.nt && 0 <= r < sc.nq ==>
            #[trigger] seg_runs(keys, vals, sc.lo, i, run, csum, ok[u]@, ov[u]@, sc.nt, sc.nq, u, r, sc.st[u][r] as int, cur[u]@[r] as int)
}

/// Row `i` closes its run: the pair `(k, s)` is written at `c` of group vector `t`.
proof fn lemma_run_emit(sc: PairGhost, keys: Seq<i64>, vals: Seq<i128>, i: int, k: i64, x: i128, run: int, csum: int, s: int,
    t: int, q: int, c: int,
    ok0: Seq<Vec<i64>>, ov0: Seq<Vec<i64>>, cur0: Seq<Vec<usize>>,
    ok1: Seq<Vec<i64>>, ov1: Seq<Vec<i64>>, cur1: Seq<Vec<usize>>)
    requires
        0 <= sc.lo <= i < sc.hi, sc.hi <= keys.len(), sc.hi <= usize::MAX, vals.len() == keys.len(),
        keys[i] == k, vals[i] == x, s == csum + x, -run_limit() <= s <= run_limit(),
        run == rl(keys, sc.lo, sc.hi, i), run == 0 ==> csum == 0, ends(keys, sc.lo, sc.hi, i),
        parts_ok(sc.nt, sc.nq), 0 <= t < sc.nt, 0 <= q < sc.nq, in_part(k, sc.nt, sc.nq, t, q),
        runs_state(sc, keys, vals, i, run, csum, ok0, ov0, cur0),
        layout_ok(sc.st, sc.cnt, lens_of(ok0), sc.nt, sc.nq),
        forall|u: int, r: int| 0 <= u < sc.nt && 0 <= r < sc.nq ==>
            #[trigger] sc.cnt[u][r] as int == rcount(keys, sc.lo, sc.hi, sc.nt, sc.nq, u, r, sc.hi),
        c == cur0[t]@[q], c < ok0[t]@.len(), c + 1 <= usize::MAX,
        ok1.len() == ok0.len(), ov1.len() == ov0.len(), cur1.len() == cur0.len(),
        forall|u: int| 0 <= u < ok0.len() && u != t ==> #[trigger] ok1[u] == ok0[u],
        forall|u: int| 0 <= u < ov0.len() && u != t ==> #[trigger] ov1[u] == ov0[u],
        forall|u: int| 0 <= u < cur0.len() && u != t ==> #[trigger] cur1[u] == cur0[u],
        ok1[t]@ == ok0[t]@.update(c, k), ov1[t]@ == ov0[t]@.update(c, s as i64),
        cur1[t]@ == cur0[t]@.update(q, (c + 1) as usize),
    ensures
        runs_state(sc, keys, vals, i + 1, 0, 0, ok1, ov1, cur1), lens_of(ok1) == lens_of(ok0),
{
    let (nt, nq, lo) = (sc.nt, sc.nq, sc.lo);
    let st = sc.st;
    let cnt = sc.cnt;
    lemma_rl(keys, lo, sc.hi, i);
    assert(lens_of(ok1) =~= lens_of(ok0)) by {
        assert forall|u: int| 0 <= u < ok1.len() implies lens_of(ok1)[u] == lens_of(ok0)[u] by {
            if u == t { assert(ok1[u]@.len() == ok0[u]@.len()); }
        }
    }
    assert forall|u: int| 0 <= u < nt implies (#[trigger] cur1[u])@.len() == nq by {}
    assert forall|u: int| 0 <= u < nt implies (#[trigger] ok1[u])@.len() == ov1[u]@.len() by {}
    assert forall|u: int, e: int| 0 <= u < ov1.len() && 0 <= e < ov1[u]@.len() implies -run_limit() <= #[trigger] ov1[u]@[e] <= run_limit() by {
        if u == t && e == c {
        } else {
            assert(ov1[u]@[e] == ov0[u]@[e]);
        }
    }
    assert forall|u: int, r: int| 0 <= u < nt && 0 <= r < nq implies
        #[trigger] cur1[u]@[r] as int == st[u][r] + rcount(keys, lo, sc.hi, nt, nq, u, r, i + 1) by {
        assert(rcount(keys, lo, sc.hi, nt, nq, u, r, i + 1) == rcount(keys, lo, sc.hi, nt, nq, u, r, i)
            + if ends(keys, lo, sc.hi, i) && in_part(keys[i], nt, nq, u, r) { 1nat } else { 0nat });
        assert(cur0[u]@[r] as int == st[u][r] + rcount(keys, lo, sc.hi, nt, nq, u, r, i));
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
        #[trigger] seg_runs(keys, vals, lo, i + 1, 0, 0, ok1[u]@, ov1[u]@, nt, nq, u, r, st[u][r] as int, cur1[u]@[r] as int) by {
        let s0 = st[u][r] as int;
        let e0 = cur0[u]@[r] as int;
        assert(seg_runs(keys, vals, lo, i, run, csum, ok0[u]@, ov0[u]@, nt, nq, u, r, s0, e0));
        lemma_rcount(keys, lo, sc.hi, nt, nq, u, r, i, sc.hi);
        assert(e0 <= s0 + cnt[u][r]);
        assert forall|v: i64| #[trigger] in_part(v, nt, nq, u, r) implies
            ksum(ok1[u]@, widen(ov1[u]@), v, s0, cur1[u]@[r] as int) + open_part(keys, i + 1, 0, 0, v) == ksum(keys, vals, v, lo, i + 1)
            && (kcount(ok1[u]@, v, s0, cur1[u]@[r] as int) > 0 || (0int > 0 && keys[i] == v)) == (kcount(keys, v, lo, i + 1) > 0) by {
            lemma_k_step(keys, vals, v, lo, i);
            assert(ksum(ok0[u]@, widen(ov0[u]@), v, s0, e0) + open_part(keys, i, run, csum, v) == ksum(keys, vals, v, lo, i));
            assert((kcount(ok0[u]@, v, s0, e0) > 0 || (run > 0 && keys[i - 1] == v)) == (kcount(keys, v, lo, i) > 0));
            // an open run continues key k
            assert(run > 0 ==> keys[i - 1] == k);
            if u == t && r == q {
                lemma_widen_update(ov0[u]@, c, s as i64);
                assert forall|j: int| s0 <= j < c implies ok1[u]@[j] == ok0[u]@[j] && widen(ov1[u]@)[j] == widen(ov0[u]@)[j] by {}
                lemma_k_frame(ok1[u]@, widen(ov1[u]@), ok0[u]@, widen(ov0[u]@), v, s0, c);
                lemma_k_step(ok1[u]@, widen(ov1[u]@), v, s0, c);
                assert(widen(ov1[u]@)[c] == s);
                assert(cur1[u]@[r] as int == c + 1 && e0 == c);
            } else {
                assert(k != v);
                if u == t {
                    if r < q {
                        assert(st[u][r] + cnt[u][r] <= st[u][q]);
                    } else {
                        assert(st[u][q] + cnt[u][q] <= st[u][r]);
                        lemma_rcount(keys, lo, sc.hi, nt, nq, u, q, i + 1, sc.hi);
                        assert(rcount(keys, lo, sc.hi, nt, nq, u, q, i + 1) == rcount(keys, lo, sc.hi, nt, nq, u, q, i) + 1);
                    }
                    assert forall|j: int| s0 <= j < e0 implies ok1[u]@[j] == ok0[u]@[j] && widen(ov1[u]@)[j] == widen(ov0[u]@)[j] by {
                        assert(j != c);
                    }
                    lemma_k_frame(ok1[u]@, widen(ov1[u]@), ok0[u]@, widen(ov0[u]@), v, s0, e0);
                    assert(cur1[u]@[r] == cur0[u]@[r]);
                } else {
                    assert(ok1[u] == ok0[u] && ov1[u] == ov0[u] && cur1[u] == cur0[u]);
                }
            }
        }
    }
}

/// Row `i` continues its run: the open run gains the row, the segments are unchanged.
proof fn lemma_run_continue(sc: PairGhost, keys: Seq<i64>, vals: Seq<i128>, i: int, k: i64, x: i128, run: int, csum: int,
    ok: Seq<Vec<i64>>, ov: Seq<Vec<i64>>, cur: Seq<Vec<usize>>)
    requires
        0 <= sc.lo <= i < sc.hi, sc.hi <= keys.len(), vals.len() == keys.len(),
        keys[i] == k, vals[i] == x,
        run == rl(keys, sc.lo, sc.hi, i), run == 0 ==> csum == 0, !ends(keys, sc.lo, sc.hi, i),
        parts_ok(sc.nt, sc.nq),
        runs_state(sc, keys, vals, i, run, csum, ok, ov, cur),
    ensures runs_state(sc, keys, vals, i + 1, run + 1, csum + x, ok, ov, cur),
{
    let (nt, nq, lo) = (sc.nt, sc.nq, sc.lo);
    let st = sc.st;
    lemma_rl(keys, lo, sc.hi, i);
    assert forall|u: int, r: int| 0 <= u < nt && 0 <= r < nq implies
        #[trigger] cur[u]@[r] as int == st[u][r] + rcount(keys, lo, sc.hi, nt, nq, u, r, i + 1) by {
        assert(rcount(keys, lo, sc.hi, nt, nq, u, r, i + 1) == rcount(keys, lo, sc.hi, nt, nq, u, r, i));
    }
    assert forall|u: int, r: int| 0 <= u < nt && 0 <= r < nq implies
        #[trigger] seg_runs(keys, vals, lo, i + 1, run + 1, csum + x, ok[u]@, ov[u]@, nt, nq, u, r, st[u][r] as int, cur[u]@[r] as int) by {
        let s0 = st[u][r] as int;
        let e0 = cur[u]@[r] as int;
        assert(seg_runs(keys, vals, lo, i, run, csum, ok[u]@, ov[u]@, nt, nq, u, r, s0, e0));
        assert forall|v: i64| #[trigger] in_part(v, nt, nq, u, r) implies
            ksum(ok[u]@, widen(ov[u]@), v, s0, e0) + open_part(keys, i + 1, run + 1, csum + x, v) == ksum(keys, vals, v, lo, i + 1)
            && (kcount(ok[u]@, v, s0, e0) > 0 || (run + 1 > 0 && keys[i] == v)) == (kcount(keys, v, lo, i + 1) > 0) by {
            lemma_k_step(keys, vals, v, lo, i);
            assert(ksum(ok[u]@, widen(ov[u]@), v, s0, e0) + open_part(keys, i, run, csum, v) == ksum(keys, vals, v, lo, i));
            assert((kcount(ok[u]@, v, s0, e0) > 0 || (run > 0 && keys[i - 1] == v)) == (kcount(keys, v, lo, i) > 0));
            assert(run > 0 ==> keys[i - 1] == k);
        }
    }
}

} // verus!
