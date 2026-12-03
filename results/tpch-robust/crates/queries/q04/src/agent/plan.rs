//! The group table of all qualifying orders (`compute_groups`).
//!
//! Plan: a sample of `l_orderkey` pairs says whether `lineitem` may be in key order; a sample of `orders` estimates
//! the window rows, how often their keys descend, and (at more than one worker) splits `orders` into ranges of about
//! equal work (`balanced_cuts`); at one worker there is one range. Three paths, by estimated cost:
//!
//! Sorted path (`lineitem` looks sorted, the window keys mostly ascend): one `JTask` per range finds each window key's
//! run by a search from the previous run; each checks the `lineitem` pairs of its natural stretch (from the lower
//! bound of its first key), at most `nl / (2 * workers)` rows, and check-only tasks take the rest. When every task
//! checked out, `l_orderkey` is sorted (`lemma_pairs_join`) and the task tables are the tables of their ranges.
//!
//! Merge path (`lineitem` looks sorted, the window keys in any order): `PartTask`s split the window keys by splitters
//! taken from `lineitem` at the starts of equal row chunks (`PMap`); one `RunTask` per chunk orders its keys and walks
//! its chunk, checking its pairs (`runmark`); then the grouping of the hash path.
//!
//! Hash path (`keytab`, any row order): `PartTask`s by key hash, `BuildTask` and `MarkTask` per partition, `ScatTask`
//! per equal `lineitem` chunk; then `HTask`s over runs of adjacent `orders` ranges of about equal window rows
//! (`group_phase`). When a sorted path finds `l_orderkey` out of order, the hash path runs.
//!
//! The range tables merge in order (`merge_tables`): in parallel groups of `FAN` adjacent tables while they hold many
//! groups, then on the calling thread. A table carries its `orders` range (`BTab`).
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::{Dispatch, fork_join, MAX_WORKERS, WorkerTask};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::agent::cols::*;
use crate::agent::lists::*;
use crate::agent::table::*;
use crate::agent::task::*;
use crate::agent::jtask::*;
use crate::agent::gtab::*;
use crate::agent::keytab::*;
use crate::agent::runmark::*;
use crate::agent::pmerge::{GOut, gout_ok, pmerge};

verus! {

/// Tables merged by one `MergeTask`.
pub const FAN: usize = 8;

/// Group count of the range tables from which they merge by key-range partitions (with more than one worker: the
/// partition tags cost one more random read of each key).
pub const PM_MIN: usize = 16384;

/// Cut points of `[0, n]`: from 0 to `n`, not decreasing.
pub open spec fn cuts_ok(cs: Seq<usize>, n: int) -> bool {
    &&& cs.len() >= 2
    &&& cs[0] == 0
    &&& cs[cs.len() - 1] == n
    &&& forall|i: int| 0 <= i < cs.len() - 1 ==> cs[i] <= #[trigger] cs[i + 1]
    &&& forall|i: int| 0 <= i < cs.len() ==> #[trigger] cs[i] <= n
}

pub proof fn lemma_chunk(t: int, nt: int, n: int)
    requires 0 <= t < nt, n >= 0,
    ensures
        0 <= t * (n / nt) <= (t + 1) * (n / nt),
        t + 1 < nt ==> (t + 1) * (n / nt) <= n,
        t * (n / nt) <= n,
{
    let c = n / nt;
    assert(c * nt <= n) by (nonlinear_arith) requires c == n / nt, nt >= 1, n >= 0;
    assert(0 <= c) by (nonlinear_arith) requires c == n / nt, nt >= 1, n >= 0;
    assert(t * c <= (t + 1) * c) by (nonlinear_arith) requires c >= 0, t >= 0;
    assert((t + 1) * c <= nt * c) by (nonlinear_arith) requires c >= 0, t + 1 <= nt;
    assert(0 <= t * c) by (nonlinear_arith) requires c >= 0, t >= 0;
    assert(nt * c == c * nt) by (nonlinear_arith);
    assert(t * c <= (t + 1) * c);
    assert((t + 1) * c <= n);
}

/// Some range of the cuts holds `x`.
pub proof fn lemma_cover(cs: Seq<usize>, n: int, x: int, t: int)
    requires cuts_ok(cs, n), 0 <= t < cs.len() - 1, cs[t] <= x < n,
    ensures exists|u: int| 0 <= u < cs.len() - 1 && cs[u] <= x < #[trigger] cs[u + 1],
    decreases cs.len() - t,
{
    if x < cs[t + 1] {
        assert(cs[t] <= x < cs[t + 1]);
    } else {
        if t + 1 == cs.len() - 1 {
            assert(cs[t + 1] == n);
        } else {
            lemma_cover(cs, n, x, t + 1);
        }
    }
}

/// `k + 1` equal chunks of `[0, n]`.
fn equal_cuts(n: usize, k: usize) -> (cs: Vec<usize>)
    requires 1 <= k <= 1024,
    ensures cuts_ok(cs@, n as int), cs@.len() == k + 1,
{
    let c = n / k;
    let mut cs: Vec<usize> = Vec::new();
    cs.push(0);
    let mut t: usize = 1;
    while t < k
        invariant
            1 <= t <= k,
            k <= 1024,
            c == n / k,
            cs@.len() == t,
            cs@[0] == 0,
            cs@[t - 1] == (t - 1) * c,
            forall|i: int| 0 <= i < t - 1 ==> cs@[i] <= #[trigger] cs@[i + 1],
            forall|i: int| 0 <= i < t ==> #[trigger] cs@[i] <= n,
        decreases k - t,
    {
        proof {
            lemma_chunk(t as int, k as int, n as int);
            lemma_chunk((t - 1) as int, k as int, n as int);
        }
        cs.push(t * c);
        t = t + 1;
    }
    cs.push(n);
    proof {
        lemma_chunk((k - 1) as int, k as int, n as int);
    }
    cs
}

/// The table computed by the calling thread alone: each order in the window, `has` by a scan of `lineitem` (window
/// orders times `lineitem` rows). Called only by `hash_path`, when a window key has no slot in its partition's key
/// table (the table is full: more than 2^28 keys).
fn groups_seq(l: &LCols, o: &OCols, w: Win) -> (r: (Vec<usize>, Vec<u64>))
    requires lcols_wf(*l), ocols_wf(*o),
    ensures
        r.0@.len() == r.1@.len(),
        tbl_ok(*o, r.0@, r.1@, r.0@.len() as int, q_list(*l, *o, w, 0, o.no as int)),
{
    let mut reps: Vec<usize> = Vec::new();
    let mut counts: Vec<u64> = Vec::new();
    proof {
        lemma_tbl_empty(*o, reps@, counts@);
        assert(q_list(*l, *o, w, 0, 0) == Seq::<usize>::empty());
    }
    let no = o.no;
    let mut i: usize = 0;
    while i < no
        invariant
            lcols_wf(*l),
            ocols_wf(*o),
            no == o.no,
            i <= no,
            reps@.len() == counts@.len(),
            tbl_ok(*o, reps@, counts@, reps@.len() as int, q_list(*l, *o, w, 0, i as int)),
        decreases no - i,
    {
        let ghost p = q_list(*l, *o, w, 0, i as int);
        proof {
            lemma_q_list(*l, *o, w, 0, i as int);
        }
        let d = o.odate[i] as i64;
        if d >= w.dlo && d < w.dhi {
            if has_scan(l, o.okey[i]) {
                tbl_add_grow(o, &mut reps, &mut counts, i, Ghost(p));
            }
        }
        i = i + 1;
    }
    (reps, counts)
}


/// Whether 1024 evenly spaced adjacent pairs and the sampled keys themselves are in key order (an estimate only).
fn sample_sorted(l: &LCols) -> bool
    requires lcols_wf(*l),
{
    let nl = l.nl;
    if nl < 2 {
        return true;
    }
    let step = (nl - 1) / 1024 + 1;
    let mut prev: i64 = l.lk[0];
    let mut j: usize = 1;
    while j < nl
        invariant lcols_wf(*l), nl == l.nl, 1 <= j, step >= 1,
        decreases nl - j,
    {
        if l.lk[j - 1] > l.lk[j] || prev > l.lk[j - 1] {
            return false;
        }
        prev = l.lk[j];
        if nl - j <= step {
            break;
        }
        j = j + step;
    }
    true
}

/// A sample of 8192 evenly spaced `orders` rows (one per `step` rows): (sampled rows, sampled rows in the window,
/// descents among the keys of the sampled window rows in row order, the estimated window rows of each sample's block
/// of `step` rows, `step`, the keys of the sampled window rows).
fn sample_orders(o: &OCols, w: Win) -> (r: (u64, u64, u64, Vec<u64>, usize, Vec<i64>))
    requires ocols_wf(*o),
    ensures r.0 <= 16384, r.1 <= r.0, r.2 <= r.1, r.4 >= 1, r.5@.len() == r.1,
{
    let no = o.no;
    let step = if no > 8192 { no / 8192 } else { 1 };
    let mut est: Vec<u64> = Vec::new();
    let mut wk: Vec<i64> = Vec::new();
    let mut n: u64 = 0;
    let mut nw: u64 = 0;
    let mut nd: u64 = 0;
    let mut prev: i64 = 0;
    let mut i: usize = 0;
    while i < no
        invariant ocols_wf(*o), no == o.no, step >= 1, nd <= nw, nw <= n, n <= 16383, wk@.len() == nw,
        decreases no - i,
    {
        if n >= 16383 {
            break;
        }
        let d = o.odate[i] as i64;
        if d >= w.dlo && d < w.dhi {
            let k = o.okey[i];
            if nw > 0 && k < prev {
                nd = nd + 1;
            }
            prev = k;
            nw = nw + 1;
            est.push(step as u64);
            wk.push(k);
        } else {
            est.push(0);
        }
        n = n + 1;
        if no - i <= step {
            break;
        }
        i = i + step;
    }
    (n, nw, nd, est, step, wk)
}

/// The cut points of `orders` rows into at most `n` ranges of about equal work (`blk` rows plus 32 per window row
/// per block of `blk` rows), at block boundaries.
fn balanced_cuts(no: usize, counts: &Vec<u64>, blk: usize, n: usize) -> (cuts: Vec<usize>)
    requires 1 <= n <= 1024, blk >= 1,
    ensures cuts_ok(cuts@, no as int), cuts@.len() <= n + 1,
{
    let nb = counts.len();
    let mut total: u64 = 0;
    let mut b: usize = 0;
    while b < nb
        invariant nb == counts@.len(), total <= 0x1000_0000_0000_0000, blk >= 1,
        decreases nb - b,
    {
        if total < 0x0F00_0000_0000_0000 {
            let c = counts[b];
            let x: u64 = if c < 0x0100_0000_0000 { c } else { 0x0100_0000_0000 };
            let bk: u64 = if (blk as u64) < 0x0100_0000_0000 { blk as u64 } else { 0x0100_0000_0000 };
            total = total + bk + 32 * x;
        }
        b = b + 1;
    }
    let mut cuts: Vec<usize> = Vec::new();
    cuts.push(0);
    let mut acc: u64 = 0;
    let mut next: usize = 1;
    let mut b: usize = 0;
    while b < nb
        invariant
            nb == counts@.len(),
            blk >= 1,
            acc <= 0x1000_0000_0000_0000,
            cuts@.len() >= 1,
            cuts@.len() <= next,
            1 <= next <= n,
            n <= 1024,
            total <= 0x1000_0000_0000_0000,
            cuts@[0] == 0,
            forall|i: int| 0 <= i < cuts@.len() - 1 ==> cuts@[i] <= #[trigger] cuts@[i + 1],
            forall|i: int| 0 <= i < cuts@.len() ==> #[trigger] cuts@[i] <= no,
        decreases nb - b,
    {
        if acc < 0x0F00_0000_0000_0000 {
            let c = counts[b];
            let x: u64 = if c < 0x0100_0000_0000 { c } else { 0x0100_0000_0000 };
            let bk: u64 = if (blk as u64) < 0x0100_0000_0000 { blk as u64 } else { 0x0100_0000_0000 };
            acc = acc + bk + 32 * x;
        }
        assert((acc as u128) * (n as u128) <= 0x1000_0000_0000_0000u128 * 1024) by (nonlinear_arith)
            requires acc <= 0x1000_0000_0000_0000u64, n <= 1024;
        assert((total as u128) * (next as u128) <= 0x1000_0000_0000_0000u128 * 1024) by (nonlinear_arith)
            requires total <= 0x1000_0000_0000_0000u64, next <= 1024;
        if next < n && (acc as u128) * (n as u128) >= (total as u128) * (next as u128) {
            let r = if b < no / blk {
                assert((b + 1) * blk <= no) by (nonlinear_arith) requires b < no / blk, blk >= 1;
                (b + 1) * blk
            } else {
                no
            };
            let last = cuts[cuts.len() - 1];
            if r > last && r < no {
                cuts.push(r);
            }
            next = next + 1;
        }
        b = b + 1;
    }
    cuts.push(no);
    cuts
}

/// A group table with the `orders` range `[lo, hi)` whose qualifying rows it counts.
pub struct BTab {
    pub tab: GTab,
    pub lo: usize,
    pub hi: usize,
}

/// The tables of adjacent ranges, in order.
pub open spec fn btabs_ok(l: LCols, o: OCols, w: Win, ts: Seq<BTab>) -> bool {
    &&& forall|i: int| 0 <= i < ts.len() ==> {
        &&& (#[trigger] ts[i]).lo <= ts[i].hi <= o.no
        &&& gt_ok(o, ts[i].tab, q_list(l, o, w, ts[i].lo as int, ts[i].hi as int))
    }
    &&& forall|i: int| 0 <= i < ts.len() - 1 ==> (#[trigger] ts[i]).hi == ts[i + 1].lo
}

/// The tables of `ts` merged in order: the table of `[ts[0].lo, ts.last().hi)`.
fn merge_seq(Ghost(l): Ghost<LCols>, o: &OCols, Ghost(w): Ghost<Win>, ts: &Vec<BTab>) -> (r: BTab)
    requires
        ocols_wf(*o),
        ts@.len() >= 1,
        btabs_ok(l, *o, w, ts@),
    ensures
        r.lo == ts@[0].lo,
        r.hi == ts@[ts@.len() - 1].hi,
        r.lo <= r.hi <= o.no,
        gt_ok(*o, r.tab, q_list(l, *o, w, r.lo as int, r.hi as int)),
{
    let n = ts.len();
    let lo = ts[0].lo;
    let mut acc = gt_new(Ghost(*o));
    let mut hi = lo;
    proof {
        assert(q_list(l, *o, w, lo as int, lo as int) == Seq::<usize>::empty());
    }
    let mut i: usize = 0;
    while i < n
        invariant
            ocols_wf(*o),
            n == ts@.len(),
            btabs_ok(l, *o, w, ts@),
            i <= n,
            lo == ts@[0].lo,
            lo <= hi <= o.no,
            i > 0 ==> hi == ts@[i - 1].hi,
            i == 0 ==> hi == lo,
            gt_ok(*o, acc, q_list(l, *o, w, lo as int, hi as int)),
        decreases n - i,
    {
        let t = &ts[i];
        proof {
            if i > 0 {
                assert(ts@[i - 1].hi == ts@[i as int].lo);
            }
            assert(hi == t.lo);
            lemma_q_list(l, *o, w, lo as int, hi as int);
            lemma_q_list(l, *o, w, t.lo as int, t.hi as int);
            lemma_q_list_split(l, *o, w, lo as int, hi as int, t.hi as int);
        }
        gt_merge(o, &mut acc, &t.tab, Ghost(q_list(l, *o, w, lo as int, hi as int)), Ghost(q_list(l, *o, w, t.lo as int, t.hi as int)));
        hi = t.hi;
        i = i + 1;
    }
    BTab { tab: acc, lo, hi }
}

/// Merges `FAN` (or fewer) adjacent tables.
pub struct MergeTask {
    pub l: Ghost<LCols>,
    pub w: Ghost<Win>,
    pub o: OCols,
    pub ts: Vec<BTab>,
}

impl WorkerTask for MergeTask {
    type Output = BTab;

    open spec fn pre(&self) -> bool {
        &&& ocols_wf(self.o)
        &&& self.ts@.len() >= 1
        &&& btabs_ok(self.l@, self.o, self.w@, self.ts@)
    }

    open spec fn post(&self, out: BTab) -> bool {
        &&& out.lo == self.ts@[0].lo
        &&& out.hi == self.ts@[self.ts@.len() - 1].hi
        &&& out.lo <= out.hi <= self.o.no
        &&& gt_ok(self.o, out.tab, q_list(self.l@, self.o, self.w@, out.lo as int, out.hi as int))
    }

    fn declared_rows(&self) -> (u64, u64) {
        (0, 0)
    }

    fn run(self) -> (out: BTab) {
        merge_seq(self.l, &self.o, self.w, &self.ts)
    }
}

pub open spec fn mn(a: int, b: int) -> int {
    if a < b { a } else { b }
}

/// Merge task `j` of a round over `c0` takes the tables `[j * FAN, min(j * FAN + FAN, n))`.
pub open spec fn round_task(l: LCols, o: OCols, w: Win, c0: Seq<BTab>, j: int, tk: MergeTask) -> bool {
    &&& tk.ts@ == c0.subrange(j * 8, mn(j * 8 + 8, c0.len() as int))
    &&& tk.o == o
    &&& tk.l@ == l
    &&& tk.w@ == w
}

/// A run of adjacent tables is a chain.
proof fn lemma_btabs_sub(l: LCols, o: OCols, w: Win, ts: Seq<BTab>, a: int, b: int)
    requires btabs_ok(l, o, w, ts), 0 <= a <= b <= ts.len(),
    ensures btabs_ok(l, o, w, ts.subrange(a, b)),
{
    let s = ts.subrange(a, b);
    assert forall|i: int| 0 <= i < s.len() implies {
        &&& (#[trigger] s[i]).lo <= s[i].hi <= o.no
        &&& gt_ok(o, s[i].tab, q_list(l, o, w, s[i].lo as int, s[i].hi as int))
    } by {
        assert(s[i] == ts[a + i]);
    }
    assert forall|i: int| 0 <= i < s.len() - 1 implies (#[trigger] s[i]).hi == s[i + 1].lo by {
        assert(s[i] == ts[a + i]);
        assert(s[i + 1] == ts[a + i + 1]);
    }
}

/// The results of a merge round form a shorter chain over the same range.
proof fn lemma_round(l: LCols, o: OCols, w: Win, c0: Seq<BTab>, tv: Seq<MergeTask>, outs: Seq<BTab>)
    requires
        c0.len() >= 2,
        btabs_ok(l, o, w, c0),
        tv.len() * 8 >= c0.len(),
        (tv.len() - 1) * 8 < c0.len(),
        outs.len() == tv.len(),
        forall|j: int| 0 <= j < tv.len() ==> #[trigger] round_task(l, o, w, c0, j, tv[j]),
        forall|j: int| 0 <= j < tv.len() ==> (#[trigger] tv[j]).post(outs[j]),
    ensures
        btabs_ok(l, o, w, outs),
        1 <= outs.len() < c0.len(),
        outs[0].lo == c0[0].lo,
        outs[outs.len() - 1].hi == c0[c0.len() - 1].hi,
{
    let n = c0.len() as int;
    assert(outs.len() < n) by (nonlinear_arith) requires (outs.len() - 1) * 8 < n, n >= 2;
    assert(outs.len() >= 1) by (nonlinear_arith) requires outs.len() * 8 >= n, n >= 2;
    assert forall|j: int| 0 <= j < outs.len() implies {
        &&& (#[trigger] outs[j]).lo <= outs[j].hi <= o.no
        &&& gt_ok(o, outs[j].tab, q_list(l, o, w, outs[j].lo as int, outs[j].hi as int))
    } by {
        assert(tv[j].post(outs[j]));
        assert(round_task(l, o, w, c0, j, tv[j]));
    }
    assert forall|j: int| 0 <= j < outs.len() - 1 implies (#[trigger] outs[j]).hi == outs[j + 1].lo by {
        assert(tv[j].post(outs[j]));
        assert(tv[j + 1].post(outs[j + 1]));
        assert(round_task(l, o, w, c0, j, tv[j]));
        assert(round_task(l, o, w, c0, j + 1, tv[j + 1]));
        assert((j + 1) * 8 < n) by (nonlinear_arith) requires (j + 1) <= tv.len() - 1, (tv.len() - 1) * 8 < n;
        assert(j * 8 + 8 == (j + 1) * 8) by (nonlinear_arith);
        assert(tv[j].ts@[tv[j].ts@.len() - 1] == c0[j * 8 + 7]);
        assert(tv[j + 1].ts@[0] == c0[(j + 1) * 8]);
    }
    assert(tv[0].post(outs[0]));
    assert(round_task(l, o, w, c0, 0, tv[0]));
    assert(tv[0].ts@[0] == c0[0]);
    let k = tv.len() - 1;
    assert(tv[k].post(outs[k]));
    assert(round_task(l, o, w, c0, k, tv[k]));
    assert(k * 8 + 8 >= n) by (nonlinear_arith) requires tv.len() * 8 >= n, k == tv.len() - 1;
    assert(tv[k].ts@[tv[k].ts@.len() - 1] == c0[n - 1]);
}

/// Merges the tables of adjacent ranges `[0, no)` in order: in parallel groups of `FAN` while they hold many groups,
/// then on the calling thread.
fn merge_tables(Ghost(l): Ghost<LCols>, o: &OCols, Ghost(w): Ghost<Win>, tabs: Vec<BTab>, workers: usize,
    dispatch: &mut Dispatch) -> (r: Result<GOut, WorkerFailure>)
    requires
        ocols_wf(*o),
        tabs@.len() >= 1,
        btabs_ok(l, *o, w, tabs@),
        tabs@[0].lo == 0,
        tabs@[tabs@.len() - 1].hi == o.no,
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Ok(t) ==> gout_ok(*o, t, q_list(l, *o, w, 0, o.no as int)),
{
    // Many groups: merge by key-range partitions in parallel.
    let mut total: usize = 0;
    let mut t: usize = 0;
    while t < tabs.len()
        invariant total <= 0x1000_0000,
        decreases tabs@.len() - t,
    {
        let g = tabs[t].tab.reps.len();
        total = if g < 0x1000_0000 - total { total + g } else { 0x1000_0000 };
        t = t + 1;
    }
    if total >= PM_MIN && workers > 1 {
        return pmerge(Ghost(l), o, Ghost(w), tabs, total, workers, dispatch);
    }
    let mut cur = tabs;
    while cur.len() > 1
        invariant
            ocols_wf(*o),
            cur@.len() >= 1,
            btabs_ok(l, *o, w, cur@),
            cur@[0].lo == 0,
            cur@[cur@.len() - 1].hi == o.no,
        decreases cur@.len(),
    {
        let mut total: usize = 0;
        let mut t: usize = 0;
        while t < cur.len()
            invariant total <= 0x1000_0000,
            decreases cur@.len() - t,
        {
            let g = cur[t].tab.reps.len();
            total = if g < 0x1000_0000 - total { total + g } else { 0x1000_0000 };
            t = t + 1;
        }
        if total <= 4096 {
            break;
        }
        let ghost c0 = cur@;
        let n0 = cur.len();
        let mut tasks: Vec<MergeTask> = Vec::new();
        let mut rest = cur;
        let mut taken: usize = 0;
        while taken < n0
            invariant
                ocols_wf(*o),
                n0 == c0.len(),
                n0 >= 2,
                btabs_ok(l, *o, w, c0),
                taken <= n0,
                taken == tasks@.len() * 8 || (taken == n0 && (tasks@.len() - 1) * 8 < n0 && tasks@.len() * 8 >= n0),
                rest@ == c0.subrange(taken as int, n0 as int),
                forall|j: int| 0 <= j < tasks@.len() ==> #[trigger] round_task(l, *o, w, c0, j, tasks@[j]),
                forall|j: int| 0 <= j < tasks@.len() ==> (#[trigger] tasks@[j]).pre(),
            decreases n0 - taken,
        {
            let g = if n0 - taken < FAN { n0 - taken } else { FAN };
            let mut ts: Vec<BTab> = Vec::new();
            let mut j: usize = 0;
            while j < g
                invariant
                    j <= g,
                    taken + g <= n0,
                    n0 == c0.len(),
                    rest@ == c0.subrange((taken + j) as int, n0 as int),
                    ts@ == c0.subrange(taken as int, (taken + j) as int),
                decreases g - j,
            {
                let x = rest.remove(0);
                ts.push(x);
                proof {
                    assert(ts@ =~= c0.subrange(taken as int, (taken + j + 1) as int));
                    assert(rest@ =~= c0.subrange((taken + j + 1) as int, n0 as int));
                }
                j = j + 1;
            }
            proof {
                lemma_btabs_sub(l, *o, w, c0, taken as int, (taken + g) as int);
                assert(taken + g == mn(taken + 8, n0 as int));
            }
            let ghost k0 = tasks@;
            tasks.push(MergeTask { l: Ghost(l), w: Ghost(w), o: *o, ts });
            proof {
                assert(round_task(l, *o, w, c0, k0.len() as int, tasks@[k0.len() as int]));
                assert forall|j2: int| 0 <= j2 < tasks@.len() implies #[trigger] round_task(l, *o, w, c0, j2, tasks@[j2]) by {
                    if j2 < k0.len() {
                        assert(tasks@[j2] == k0[j2]);
                    }
                }
                assert forall|j2: int| 0 <= j2 < tasks@.len() implies (#[trigger] tasks@[j2]).pre() by {
                    if j2 < k0.len() {
                        assert(tasks@[j2] == k0[j2]);
                    }
                }
            }
            taken = taken + g;
        }
        let ghost tv = tasks@;
        let outs = match fork_join(dispatch, tasks) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        proof {
            lemma_round(l, *o, w, c0, tv, outs@);
        }
        cur = outs;
    }
    let t = if cur.len() == 1 {
        let mut cur = cur;
        let last = cur.remove(0);
        last.tab
    } else {
        merge_seq(Ghost(l), o, Ghost(w), &cur).tab
    };
    Ok(GOut { reps: t.reps, counts: t.counts, cols: None })
}

/// Cut points are monotone between any two of them.
proof fn lemma_cuts_mono(cs: Seq<usize>, n: int, i: int, j: int)
    requires cuts_ok(cs, n), 0 <= i <= j < cs.len(),
    ensures cs[i] <= cs[j],
    decreases j - i,
{
    if i < j {
        lemma_cuts_mono(cs, n, i, j - 1);
        assert(cs[j - 1] <= cs[(j - 1) + 1]);
    }
}

/// A copy of the cut points.
fn copy_cuts(c: &Vec<usize>) -> (r: Vec<usize>)
    ensures r@ == c@,
{
    let mut r: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < c.len()
        invariant i <= c@.len(), r@ == c@.subrange(0, i as int),
        decreases c@.len() - i,
    {
        r.push(c[i]);
        proof {
            assert(r@ =~= c@.subrange(0, i + 1));
        }
        i = i + 1;
    }
    proof {
        assert(r@ =~= c@);
    }
    r
}

/// The `PartTask`s of the `orders` ranges `cuts` with the map `pm`.
fn part_phase(o: &OCols, w: Win, pm: &PMap, cuts: &Vec<usize>, dispatch: &mut Dispatch)
    -> (r: Result<Vec<POut>, WorkerFailure>)
    requires
        ocols_wf(*o),
        pm_wf(*pm),
        cuts_ok(cuts@, o.no as int),
    ensures
        r matches Ok(v) ==> parts_ok(*o, w, *pm, v@, cuts@),
{
    let nc = cuts.len();
    let mut ptasks: Vec<PartTask> = Vec::new();
    let mut c: usize = 0;
    while c + 1 < nc
        invariant
            ocols_wf(*o),
            pm_wf(*pm),
            nc == cuts@.len(),
            cuts_ok(cuts@, o.no as int),
            c + 1 <= nc,
            ptasks@.len() == c,
            forall|i: int| 0 <= i < c ==> (#[trigger] ptasks@[i]).pre() && ptasks@[i].o == *o && ptasks@[i].w == w
                && ptasks@[i].olo == cuts@[i] && ptasks@[i].ohi == cuts@[i + 1] && pm_same(ptasks@[i].pm, *pm),
        decreases nc - c,
    {
        proof {
            assert(cuts@[c as int] <= cuts@[c + 1]);
        }
        let pm2 = pm_copy(pm);
        proof {
            lemma_pm_same(pm2, *pm);
        }
        ptasks.push(PartTask { o: *o, w, olo: cuts[c], ohi: cuts[c + 1], pm: pm2 });
        c = c + 1;
    }
    let ghost ptv = ptasks@;
    let parts = match fork_join(dispatch, ptasks) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    proof {
        assert forall|t: int| 0 <= t < parts@.len() implies #[trigger] cuts@[t] <= cuts@[t + 1] && cuts@[t + 1] <= o.no
            && pout_ok(*o, w, cuts@[t] as int, cuts@[t + 1] as int, *pm, parts@[t]) by {
            assert(ptv[t].post(parts@[t]));
            lemma_pm_same(ptv[t].pm, *pm);
            let pt = parts@[t];
            assert forall|p: int| 0 <= p < pcount(*pm) implies (#[trigger] pt.keys@[p])@ == psub(*o, pt.rows@, *pm, p) by {
                lemma_psub_same(*o, pt.rows@, ptv[t].pm, *pm, p);
            }
        }
    }
    Ok(parts)
}

/// Grouping over the `PartTask` results: `HTask`s over runs of adjacent results of about equal window rows (as many
/// as workers), then the merge of their tables.
fn group_phase(l: &LCols, o: &OCols, w: Win, pm: &PMap, parts: Arc<Vec<POut>>, marks: Arc<Vec<KMark>>,
    cuts: &Vec<usize>, workers: usize, dispatch: &mut Dispatch) -> (r: Result<GOut, WorkerFailure>)
    requires
        ocols_wf(*o),
        pm_wf(*pm),
        1 <= workers <= MAX_WORKERS,
        cuts_ok(cuts@, o.no as int),
        parts_ok(*o, w, *pm, (*parts)@, cuts@),
        marks_ok(*l, (*parts)@, (*marks)@, pcount(*pm)),
    ensures
        r matches Ok(t) ==> gout_ok(*o, t, q_list(*l, *o, w, 0, o.no as int)),
{
    let nt = parts.len();
    let mut tot: usize = 0;
    let mut t: usize = 0;
    while t < nt
        invariant nt == (*parts)@.len(), tot <= 0x4000_0000,
        decreases nt - t,
    {
        let m = parts[t].rows.len();
        tot = if m < 0x4000_0000 - tot { tot + m } else { 0x4000_0000 };
        t = t + 1;
    }
    let per = tot / workers + 1;
    let cv = Arc::new(copy_cuts(cuts));
    let ghost cs = cuts@;
    let mut tasks: Vec<HTask> = Vec::new();
    let mut tb: Vec<usize> = Vec::new();
    tb.push(0);
    let mut acc: usize = 0;
    let mut t: usize = 0;
    while t < nt
        invariant
            ocols_wf(*o),
            pm_wf(*pm),
            nt == (*parts)@.len(),
            (*cv)@ == cs,
            cuts@ == cs,
            cs.len() == nt + 1,
            cuts_ok(cs, o.no as int),
            parts_ok(*o, w, *pm, (*parts)@, cs),
            marks_ok(*l, (*parts)@, (*marks)@, pcount(*pm)),
            t <= nt,
            tb@.len() == tasks@.len() + 1,
            tb@[0] == 0,
            tb@[tb@.len() - 1] <= t,
            forall|x: int| 0 <= x < tb@.len() ==> #[trigger] tb@[x] <= t,
            t == nt ==> tb@[tb@.len() - 1] == nt,
            acc <= 0x4000_0000,
            forall|i: int| 0 <= i < tb@.len() - 1 ==> tb@[i] <= #[trigger] tb@[i + 1],
            forall|i: int| 0 <= i < tasks@.len() ==> (#[trigger] tasks@[i]).pre() && tasks@[i].o == *o && tasks@[i].l == *l
                && tasks@[i].w == w && tasks@[i].t0 == tb@[i] && tasks@[i].t1 == tb@[i + 1]
                && tasks@[i].olo == cs[tb@[i] as int] && tasks@[i].ohi == cs[tb@[i + 1] as int],
        decreases nt - t,
    {
        let m = parts[t].rows.len();
        acc = if m < 0x4000_0000 - acc { acc + m } else { 0x4000_0000 };
        t = t + 1;
        if acc >= per || t == nt {
            let t0 = tb[tb.len() - 1];
            let pm2 = pm_copy(pm);
            proof {
                lemma_cuts_mono(cs, o.no as int, t0 as int, t as int);
                lemma_cuts_mono(cs, o.no as int, t as int, nt as int);
                lemma_pm_same(pm2, *pm);
                assert forall|x: int| 0 <= x < (*parts)@.len() implies #[trigger] cs[x] <= cs[x + 1] && cs[x + 1] <= o.no
                    && pout_ok(*o, w, cs[x] as int, cs[x + 1] as int, pm2, (*parts)@[x]) by {
                    let pt = (*parts)@[x];
                    assert(pout_ok(*o, w, cs[x] as int, cs[x + 1] as int, *pm, pt));
                    assert forall|p: int| 0 <= p < pcount(pm2) implies (#[trigger] pt.keys@[p])@ == psub(*o, pt.rows@, pm2, p) by {
                        lemma_psub_same(*o, pt.rows@, *pm, pm2, p);
                    }
                }
            }
            let ht = HTask { l: *l, o: *o, w, pm: pm2, parts: parts.clone(), marks: marks.clone(), cuts: cv.clone(),
                t0, t1: t, olo: cuts[t0], ohi: cuts[t] };
            let ghost (k0, b0) = (tasks@, tb@);
            tasks.push(ht);
            tb.push(t);
            proof {
                assert forall|i: int| 0 <= i < tasks@.len() implies (#[trigger] tasks@[i]).pre() && tasks@[i].o == *o
                    && tasks@[i].l == *l && tasks@[i].w == w && tasks@[i].t0 == tb@[i] && tasks@[i].t1 == tb@[i + 1]
                    && tasks@[i].olo == cs[tb@[i] as int] && tasks@[i].ohi == cs[tb@[i + 1] as int] by {
                    if i < k0.len() {
                        assert(tasks@[i] == k0[i]);
                        assert(tb@[i] == b0[i] && tb@[i + 1] == b0[i + 1]);
                    }
                }
                assert forall|i: int| 0 <= i < tb@.len() - 1 implies tb@[i] <= #[trigger] tb@[i + 1] by {
                    if i + 1 < b0.len() {
                        assert(tb@[i] == b0[i] && tb@[i + 1] == b0[i + 1]);
                    }
                }
                assert forall|x: int| 0 <= x < tb@.len() implies #[trigger] tb@[x] <= t by {
                    if x < b0.len() {
                        assert(tb@[x] == b0[x]);
                    }
                }
            }
            acc = 0;
        }
    }
    let ghost tv = tasks@;
    let ghost bv = tb@;
    let nh = tasks.len();
    let outs = match fork_join(dispatch, tasks) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let ghost hv = outs@;
    let mut outs = outs;
    let mut tabs: Vec<BTab> = Vec::new();
    proof {
        assert(outs@ =~= hv.subrange(0, hv.len() as int));
    }
    let mut i: usize = 0;
    while i < nh
        invariant
            nh == tv.len(),
            hv.len() == nh,
            bv.len() == nh + 1,
            bv == tb@,
            cuts@ == cs,
            cs.len() == nt + 1,
            forall|x: int| 0 <= x < bv.len() ==> #[trigger] bv[x] <= nt,
            outs@ == hv.subrange(i as int, hv.len() as int),
            forall|x: int| 0 <= x < nh ==> (#[trigger] tv[x]).post(hv[x]) && tv[x].o == *o && tv[x].l == *l && tv[x].w == w
                && tv[x].olo == cs[bv[x] as int] && tv[x].ohi == cs[bv[x + 1] as int]
                && tv[x].olo <= tv[x].ohi && tv[x].ohi <= o.no,
            i <= nh,
            tabs@.len() == i,
            forall|x: int| 0 <= x < i ==> (#[trigger] tabs@[x]).lo == cs[bv[x] as int] && tabs@[x].hi == cs[bv[x + 1] as int]
                && tabs@[x].tab == hv[x],
        decreases nh - i,
    {
        let tb_i = outs.remove(0);
        proof {
            assert(tb_i == hv[i as int]);
            assert(outs@ =~= hv.subrange(i + 1, hv.len() as int));
        }
        tabs.push(BTab { tab: tb_i, lo: cuts[tb[i]], hi: cuts[tb[i + 1]] });
        i = i + 1;
    }
    proof {
        assert(nh >= 1) by {
            assert(bv[bv.len() - 1] == nt);
            assert(cs.len() >= 2);
        }
        assert forall|x: int| 0 <= x < tabs@.len() implies {
            &&& (#[trigger] tabs@[x]).lo <= tabs@[x].hi <= o.no
            &&& gt_ok(*o, tabs@[x].tab, q_list(*l, *o, w, tabs@[x].lo as int, tabs@[x].hi as int))
        } by {
            assert(tv[x].post(hv[x]));
        }
        assert forall|x: int| 0 <= x < tabs@.len() - 1 implies (#[trigger] tabs@[x]).hi == tabs@[x + 1].lo by {}
        assert(tabs@[0].lo == 0);
        assert(tabs@[tabs@.len() - 1].hi == o.no);
    }
    let all = match merge_tables(Ghost(*l), o, Ghost(w), tabs, workers, dispatch) {
        Ok(t) => t,
        Err(e) => return Err(e),
    };
    Ok(all)
}

/// On the hash map, the keys of partition `p` of every `PartTask` have hash partition `p`.
proof fn lemma_parts_hash(o: OCols, w: Win, pm: PMap, pv: Seq<POut>, cuts: Seq<usize>, p: int)
    requires parts_ok(o, w, pm, pv, cuts), pm.hash, 0 <= p < pcount(pm),
    ensures
        forall|t2: int, j: int| 0 <= t2 < pv.len() && 0 <= j < pv[t2].keys@[p]@.len()
            ==> kpart(khash(#[trigger] pv[t2].keys@[p]@[j]), pm.pbits) == p,
{
    assert forall|t2: int, j: int| 0 <= t2 < pv.len() && 0 <= j < pv[t2].keys@[p]@.len()
        implies kpart(khash(#[trigger] pv[t2].keys@[p]@[j]), pm.pbits) == p by {
        assert(cuts[t2] <= cuts[t2 + 1]);
        assert(pout_ok(o, w, cuts[t2] as int, cuts[t2 + 1] as int, pm, pv[t2]));
        lemma_psub_part(o, pv[t2].rows@, pm, p);
        assert(pv[t2].keys@[p]@ == psub(o, pv[t2].rows@, pm, p));
        assert(kp(pm, pv[t2].keys@[p]@[j]) == p);
    }
}

/// Every `PartTask` has a key list for each partition.
proof fn lemma_parts_keys_len(o: OCols, w: Win, pm: PMap, pv: Seq<POut>, cuts: Seq<usize>, p: int)
    requires parts_ok(o, w, pm, pv, cuts), 0 <= p < pcount(pm),
    ensures forall|t: int| 0 <= t < pv.len() ==> p < (#[trigger] pv[t]).keys@.len(),
{
    assert forall|t: int| 0 <= t < pv.len() implies p < (#[trigger] pv[t]).keys@.len() by {
        assert(cuts[t] <= cuts[t + 1]);
        assert(pout_ok(o, w, cuts[t] as int, cuts[t + 1] as int, pm, pv[t]));
    }
}

/// The hash path over the `orders` ranges `cuts`.
fn hash_path(l: &LCols, o: &OCols, w: Win, workers: usize, nwin: u64, cuts: &Vec<usize>, dispatch: &mut Dispatch)
    -> (r: Result<GOut, WorkerFailure>)
    requires
        lcols_wf(*l),
        ocols_wf(*o),
        1 <= workers <= MAX_WORKERS,
        cuts_ok(cuts@, o.no as int),
        cuts@.len() <= 1025,
    ensures
        r matches Ok(t) ==> gout_ok(*o, t, q_list(*l, *o, w, 0, o.no as int)),
{
    let nl = l.nl;
    let nc = cuts.len();
    // Partitions: about 16384 window keys each (tables of 256 KB), at least 2 per worker.
    let mut pbits: u64 = 0;
    while pbits < 10 && (((nwin >> 14u64) >> pbits) > 0 || (workers > 1 && (1u64 << pbits) < 2 * workers as u64))
        invariant pbits <= 10, 1 <= workers <= MAX_WORKERS,
        decreases 10 - pbits,
    {
        pbits = pbits + 1;
    }
    let np = part_count(pbits);
    let pm = PMap { hash: true, pbits, spl: Arc::new(Vec::new()) };
    assert(pm_wf(pm));
    let parts = match part_phase(o, w, &pm, cuts, dispatch) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let ghost pv = parts@;
    let parts = Arc::new(parts);
    let mut btasks: Vec<BuildTask> = Vec::new();
    let mut p: usize = 0;
    while p < np
        invariant btasks@.len() == p, p <= np,
        decreases np - p,
    {
        btasks.push(BuildTask { parts: parts.clone(), p });
        p = p + 1;
    }
    let ghost btv = btasks@;
    let tabs = match fork_join(dispatch, btasks) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let ghost tv = tabs@;
    proof {
        assert forall|p2: int| 0 <= p2 < tv.len() implies #[trigger] kt_wf(tv[p2]) by {
            assert(btv[p2].post(tv[p2]));
        }
    }
    let tabs = Arc::new(tabs);
    let ns = if workers == 1 { 1 } else { 2 * workers };
    let sb = equal_cuts(nl, ns);
    let mut stasks: Vec<ScatTask> = Vec::new();
    let mut t: usize = 0;
    while t < ns
        invariant
            lcols_wf(*l),
            nl == l.nl,
            sb@.len() == ns + 1,
            cuts_ok(sb@, nl as int),
            pbits <= 16,
            (*tabs)@ == tv,
            tv.len() == pn(pbits),
            stasks@.len() == t,
            t <= ns,
            forall|i: int| 0 <= i < t ==> (#[trigger] stasks@[i]).pre() && stasks@[i].l == *l && (*stasks@[i].tabs)@ == tv
                && stasks@[i].pbits == pbits && stasks@[i].lo == sb@[i] && stasks@[i].hi == sb@[i + 1],
        decreases ns - t,
    {
        stasks.push(ScatTask { l: *l, tabs: tabs.clone(), pbits, lo: sb[t], hi: sb[t + 1] });
        t = t + 1;
    }
    let ghost stv = stasks@;
    let scat = match fork_join(dispatch, stasks) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let ghost sv = scat@;
    proof {
        assert forall|t2: int| 0 <= t2 < sv.len() implies #[trigger] scat_ok(*l, tv, pbits, sb@[t2] as int, sb@[t2 + 1] as int, sv[t2]@) by {
            assert(stv[t2].post(sv[t2]));
        }
        assert forall|t2: int| 0 <= t2 < sv.len() implies (#[trigger] sv[t2])@.len() == tv.len() by {
            assert(scat_ok(*l, tv, pbits, sb@[t2] as int, sb@[t2 + 1] as int, sv[t2]@));
        }
        assert forall|t2: int, p2: int, j: int| 0 <= t2 < sv.len() && 0 <= p2 < tv.len() && 0 <= j < sv[t2]@[p2]@.len()
            implies has(*l, (#[trigger] sv[t2]@[p2]@[j]) as int) by {
            assert(scat_ok(*l, tv, pbits, sb@[t2] as int, sb@[t2 + 1] as int, sv[t2]@));
        }
        assert forall|x: int| 0 <= x < l.nl && #[trigger] late(*l, x)
            && fbit(tv[kpart(khash(l.lk@[x]), pbits)].filt@, tv[kpart(khash(l.lk@[x]), pbits)].fmask, khash(l.lk@[x]))
            implies exists|t2: int| 0 <= t2 < sv.len() && (#[trigger] sv[t2]@[kpart(khash(l.lk@[x]), pbits)]@).contains(l.lk@[x]) by {
            lemma_cover(sb@, nl as int, x, 0);
            let u = choose|u: int| 0 <= u < sb@.len() - 1 && sb@[u] <= x < #[trigger] sb@[u + 1];
            assert(scat_ok(*l, tv, pbits, sb@[u] as int, sb@[u + 1] as int, sv[u]@));
            assert(sv[u]@[kpart(khash(l.lk@[x]), pbits)]@.contains(l.lk@[x]));
        }
        assert(scat_all(*l, tv, pbits, sv));
        assert forall|t2: int| 0 <= t2 < pv.len() implies (#[trigger] pv[t2]).keys@.len() == pn(pbits) by {
            assert(cuts@[t2] <= cuts@[t2 + 1] && cuts@[t2 + 1] <= o.no
                && pout_ok(*o, w, cuts@[t2] as int, cuts@[t2 + 1] as int, pm, pv[t2]));
        }
    }
    let scat = Arc::new(scat);
    let mut mtasks: Vec<MarkTask> = Vec::new();
    let mut p: usize = 0;
    while p < np
        invariant
            lcols_wf(*l),
            ocols_wf(*o),
            pbits <= 16,
            pm.hash,
            pm.pbits == pbits,
            pm_wf(pm),
            np as int == pn(pbits),
            (*tabs)@ == tv,
            (*scat)@ == sv,
            (*parts)@ == pv,
            tv.len() == pn(pbits),
            forall|p2: int| 0 <= p2 < tv.len() ==> #[trigger] kt_wf(tv[p2]),
            scat_all(*l, tv, pbits, sv),
            forall|t2: int| 0 <= t2 < pv.len() ==> (#[trigger] pv[t2]).keys@.len() == pn(pbits),
            parts_ok(*o, w, pm, pv, cuts@),
            mtasks@.len() == p,
            p <= np,
            forall|i: int| 0 <= i < p ==> (#[trigger] mtasks@[i]).pre() && mtasks@[i].p == i && mtasks@[i].l == *l
                && (*mtasks@[i].parts)@ == pv,
        decreases np - p,
    {
        proof {
            lemma_parts_hash(*o, w, pm, pv, cuts@, p as int);
        }
        mtasks.push(MarkTask { l: *l, parts: parts.clone(), scat: scat.clone(), tabs: tabs.clone(), pbits, p });
        p = p + 1;
    }
    let ghost mtv = mtasks@;
    let marks = match fork_join(dispatch, mtasks) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let mut all_ok = true;
    let mut p: usize = 0;
    while p < marks.len()
        invariant all_ok ==> forall|p2: int| 0 <= p2 < p ==> (#[trigger] marks@[p2]).ok,
        decreases marks@.len() - p,
    {
        if !marks[p].ok {
            all_ok = false;
        }
        p = p + 1;
    }
    if !all_ok {
        let (reps, counts) = groups_seq(l, o, w);
        return Ok(GOut { reps, counts, cols: None });
    }
    let ghost mv = marks@;
    proof {
        assert forall|p2: int| 0 <= p2 < mv.len() implies (#[trigger] mv[p2]).ok && mark_ok(*l, pv, p2, mv[p2]) by {
            assert(mtv[p2].post(mv[p2]));
        }
        assert(marks_ok(*l, pv, mv, pcount(pm)));
    }
    let marks = Arc::new(marks);
    group_phase(l, o, w, &pm, parts, marks, cuts, workers, dispatch)
}

/// Every `k`-th cut point of `cuts` (with the first and the last): ranges of about `k` ranges each.
fn coarse_cuts(cuts: &Vec<usize>, k: usize, n: usize) -> (r: Vec<usize>)
    requires cuts_ok(cuts@, n as int), k >= 1,
    ensures cuts_ok(r@, n as int), r@.len() <= cuts@.len(),
{
    let nc = cuts.len();
    let mut r: Vec<usize> = Vec::new();
    r.push(0);
    let mut i: usize = 1;
    while i + 1 < nc
        invariant
            cuts_ok(cuts@, n as int),
            nc == cuts@.len(),
            k >= 1,
            1 <= i < nc,
            1 <= r@.len() <= i,
            r@[0] == 0,
            r@[r@.len() - 1] <= cuts@[i - 1],
            forall|x: int| 0 <= x < r@.len() - 1 ==> r@[x] <= #[trigger] r@[x + 1],
            forall|x: int| 0 <= x < r@.len() ==> #[trigger] r@[x] <= n,
        decreases nc - i,
    {
        proof {
            assert(cuts@[i - 1] <= cuts@[(i - 1) + 1]);
        }
        if i % k == 0 {
            let ghost r0 = r@;
            r.push(cuts[i]);
            proof {
                assert forall|x: int| 0 <= x < r@.len() - 1 implies r@[x] <= #[trigger] r@[x + 1] by {
                    if x + 1 < r0.len() {
                        assert(r@[x] == r0[x] && r@[x + 1] == r0[x + 1]);
                    }
                }
                assert forall|x: int| 0 <= x < r@.len() implies #[trigger] r@[x] <= n by {
                    if x < r0.len() {
                        assert(r@[x] == r0[x]);
                    }
                }
            }
        }
        i = i + 1;
    }
    let ghost r0 = r@;
    r.push(n);
    proof {
        assert(cuts@[i - 1] <= n);
        assert forall|x: int| 0 <= x < r@.len() - 1 implies r@[x] <= #[trigger] r@[x + 1] by {
            if x + 1 < r0.len() {
                assert(r@[x] == r0[x] && r@[x + 1] == r0[x + 1]);
            }
        }
        assert forall|x: int| 0 <= x < r@.len() implies #[trigger] r@[x] <= n by {
            if x < r0.len() {
                assert(r@[x] == r0[x]);
            }
        }
    }
    r
}

/// The merge path over the `orders` ranges `cuts`, for `lineitem` believed in key order: the window keys split by
/// splitters taken from `lineitem` at the starts of equal row chunks and from the quantiles of the sampled window keys
/// `wk`, one `RunTask` per partition; `None` when a stretch is out of key order, the stretches do not chain, or an
/// entry was not marked.
fn run_path(l: &LCols, o: &OCols, w: Win, workers: usize, nwin: u64, cuts: &Vec<usize>, wk: &Vec<i64>,
    dispatch: &mut Dispatch)
    -> (r: Result<Option<GOut>, WorkerFailure>)
    requires
        lcols_wf(*l),
        ocols_wf(*o),
        1 <= workers <= MAX_WORKERS,
        cuts_ok(cuts@, o.no as int),
        wk@.len() <= 16384,
        nwin <= 0x1000_0000_0000_0000,
    ensures
        r matches Ok(Some(t)) ==> gout_ok(*o, t, q_list(*l, *o, w, 0, o.no as int)),
{
    let nl = l.nl;
    if nl == 0 {
        return Ok(None);
    }
    // Chunks of about 128K rows (1 MB of keys), at least one per worker, at most 1024; and up to 2 quantiles of the
    // window keys per worker.
    let c0 = nl / 131072 + 1;
    let c1 = if c0 > workers { c0 } else { workers };
    let nc = if c1 > 1024 { 1024 } else { c1 };
    let lc = equal_cuts(nl, nc);
    let mut cand: Vec<i64> = Vec::new();
    let mut i: usize = 1;
    while i < nc
        invariant
            lcols_wf(*l),
            nl == l.nl,
            nl > 0,
            1 <= i <= nc,
            nc <= 1024,
            lc@.len() == nc + 1,
            cuts_ok(lc@, nl as int),
            cand@.len() == i - 1,
        decreases nc - i,
    {
        let x = lc[i];
        cand.push(if x < nl { l.lk[x] } else { l.lk[nl - 1] });
        i = i + 1;
    }
    let nw = wk.len();
    let q0 = nw / 16;
    let nq = if q0 < 2 * workers { q0 } else { 2 * workers };
    let wo = key_order(wk);
    if nq > 1 {
        let mut i: usize = 1;
        while i < nq
            invariant
                nw == wk@.len(),
                wo@.len() == nw,
                forall|x: int| 0 <= x < nw ==> #[trigger] wo@[x] < nw,
                1 <= i <= nq,
                nq <= nw,
                nw <= 16384,
                nq <= 128,
                cand@.len() == nc - 1 + (i - 1),
                nc <= 1024,
            decreases nq - i,
        {
            assert((i as int) * (nw as int) / (nq as int) < nw as int) by (nonlinear_arith) requires i < nq, nq >= 1, nw >= nq;
            assert((i as int) * (nw as int) <= 128 * 16384) by (nonlinear_arith) requires i < nq, nq <= 128, nw <= 16384;
            let x = wo[i * nw / nq];
            cand.push(wk[x]);
            i = i + 1;
        }
    }
    // The candidates in key order; a splitter where the work since the last one reaches 1 / (2 * workers) of the
    // total, or 2^20 units (about 8K window keys: a partition's keys stay small enough to sort and walk in cache).
    // The work below a candidate: the lineitem rows of the chunks below it, and 120 row units per window key, the
    // window keys below it estimated from the sampled window keys (walked in key order alongside).
    let co = key_order(&cand);
    let chunk_w: u128 = (nl / nc) as u128;
    let key_total: u128 = (nwin as u128) * 120;
    assert(chunk_w * (nc as u128) <= 0xFFFF_FFFF_FFFF_FFFFu128 * 1024) by (nonlinear_arith)
        requires chunk_w <= 0xFFFF_FFFF_FFFF_FFFFu128, nc <= 1024;
    let total: u128 = chunk_w * (nc as u128) + key_total;
    let t0: u128 = total / (2 * workers as u128);
    let t1: u128 = if t0 < 0x10_0000 { t0 } else { 0x10_0000 };
    let target: u128 = if t1 > 0 { t1 } else { 1 };
    let mut nch: u128 = 0;
    let mut r: usize = 0;
    let mut last: u128 = 0;
    let mut spl: Vec<i64> = Vec::new();
    let mut i: usize = 0;
    while i < co.len()
        invariant
            co@.len() == cand@.len(),
            forall|x: int| 0 <= x < co@.len() ==> #[trigger] co@[x] < cand@.len(),
            nw == wk@.len(),
            nw <= 16384,
            wo@.len() == nw,
            forall|x: int| 0 <= x < nw ==> #[trigger] wo@[x] < nw,
            i <= co@.len(),
            spl@.len() <= i,
            co@.len() <= 1024 + 128,
            nch <= i,
            r <= nw,
            chunk_w <= 0xFFFF_FFFF_FFFF_FFFF,
            key_total <= 0x1000_0000_0000_0000u128 * 120,
            last <= 0xFFFF_FFFF_FFFF_FFFFu128 * 2048 + 0x1000_0000_0000_0000u128 * 120,
            target <= 0x10_0000,
        decreases co@.len() - i,
    {
        let c = co[i];
        let x = cand[c];
        if c + 1 < nc {
            nch = nch + 1;
        }
        while r < nw && wk[wo[r]] <= x
            invariant
                nw == wk@.len(),
                wo@.len() == nw,
                forall|x: int| 0 <= x < nw ==> #[trigger] wo@[x] < nw,
                r <= nw,
            decreases nw - r,
        {
            r = r + 1;
        }
        assert(nch * chunk_w <= 2048 * 0xFFFF_FFFF_FFFF_FFFFu128) by (nonlinear_arith)
            requires nch <= 2048, chunk_w <= 0xFFFF_FFFF_FFFF_FFFFu128;
        assert(key_total * (r as u128) <= 0x1000_0000_0000_0000u128 * 120 * 16384) by (nonlinear_arith)
            requires key_total <= 0x1000_0000_0000_0000u128 * 120, r <= 16384;
        let mut kw: u128 = 0;
        if nw > 0 {
            let km: u128 = key_total * (r as u128);
            kw = km / (nw as u128);
            assert(kw <= key_total) by (nonlinear_arith)
                requires km as int == (key_total as int) * (r as int), kw as int == (km as int) / (nw as int), r <= nw, nw > 0;
        }
        let cum: u128 = nch * chunk_w + kw;
        if cum >= last + target {
            spl.push(x);
            last = cum;
        }
        i = i + 1;
    }
    let np = spl.len() + 1;
    let spl = Arc::new(spl);
    let pm = PMap { hash: false, pbits: 0, spl: spl.clone() };
    assert(pm_wf(pm));
    assert(pcount(pm) == np);
    let parts = match part_phase(o, w, &pm, cuts, dispatch) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let ghost pv = parts@;
    let parts = Arc::new(parts);
    let mut rtasks: Vec<RunTask> = Vec::new();
    let mut p: usize = 0;
    while p < np
        invariant
            lcols_wf(*l),
            ocols_wf(*o),
            pm_wf(pm),
            np as int == pcount(pm),
            (*spl)@ == (*pm.spl)@,
            np == (*spl)@.len() + 1,
            (*parts)@ == pv,
            parts_ok(*o, w, pm, pv, cuts@),
            rtasks@.len() == p,
            p <= np,
            forall|i: int| 0 <= i < p ==> (#[trigger] rtasks@[i]).pre() && rtasks@[i].p == i && rtasks@[i].l == *l
                && (*rtasks@[i].parts)@ == pv,
        decreases np - p,
    {
        proof {
            lemma_parts_keys_len(*o, w, pm, pv, cuts@, p as int);
        }
        rtasks.push(RunTask { l: *l, parts: parts.clone(), spl: spl.clone(), p });
        p = p + 1;
    }
    let ghost rtv = rtasks@;
    let routs = match fork_join(dispatch, rtasks) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let ghost rv = routs@;
    // Every stretch checked out and they chain from row 0 to the end: then `l_orderkey` is sorted.
    let mut all_ok = true;
    let mut pos: usize = 0;
    let mut t: usize = 0;
    proof {
        assert forall|j: int| 0 < j < chunk_end(*l, 0) implies #[trigger] pair_ok(*l, j) by {}
    }
    while t < np
        invariant
            lcols_wf(*l),
            rv == routs@,
            rv.len() == np,
            rtv.len() == np,
            forall|i: int| 0 <= i < rtv.len() ==> (#[trigger] rtv[i]).post(rv[i]) && rtv[i].l == *l,
            t <= np,
            pos <= l.nl,
            all_ok ==> pairs_ok(*l, 0, chunk_end(*l, pos as int)),
            all_ok ==> forall|i: int| 0 <= i < t ==> (#[trigger] rv[i]).ok,
        decreases np - t,
    {
        let x = &routs[t];
        let good = x.chk && x.ok && x.clo == pos;
        proof {
            assert(rtv[t as int].post(rv[t as int]));
            if all_ok && good {
                let (a, b) = (x.clo as int, x.chi as int);
                if a < l.nl {
                    lemma_pairs_join(*l, 0, a, chunk_end(*l, b));
                } else {
                    assert(b == l.nl);
                }
            }
        }
        if good {
            pos = x.chi;
        } else {
            all_ok = false;
        }
        t = t + 1;
    }
    if !all_ok || pos != l.nl {
        return Ok(None);
    }
    proof {
        assert(sorted(*l));
    }
    let mut marks: Vec<KMark> = Vec::new();
    let mut routs = routs;
    proof {
        assert(routs@ =~= rv.subrange(0, rv.len() as int));
    }
    let mut p: usize = 0;
    while p < np
        invariant
            sorted(*l),
            rv.len() == np,
            routs@ == rv.subrange(p as int, rv.len() as int),
            forall|i: int| 0 <= i < np ==> (#[trigger] rtv[i]).post(rv[i]) && (*rtv[i].parts)@ == pv && rtv[i].l == *l
                && rtv[i].p == i,
            forall|i: int| 0 <= i < np ==> (#[trigger] rv[i]).ok,
            p <= np,
            marks@.len() == p,
            forall|i: int| 0 <= i < p ==> (#[trigger] marks@[i]).ok && mark_ok(*l, pv, i, marks@[i]),
        decreases np - p,
    {
        let x = routs.remove(0);
        proof {
            assert(x == rv[p as int]);
            assert(routs@ =~= rv.subrange(p + 1, rv.len() as int));
            assert(rtv[p as int].post(rv[p as int]));
        }
        let km = KMark { found: x.found, ok: x.ok };
        proof {
            assert(rmark_ok(*l, pv, p as int, km.found@, km.ok));
            assert(mark_ok(*l, pv, p as int, km));
        }
        let ghost m0 = marks@;
        marks.push(km);
        proof {
            assert forall|i: int| 0 <= i < p + 1 implies (#[trigger] marks@[i]).ok && mark_ok(*l, pv, i, marks@[i]) by {
                if i < p {
                    assert(marks@[i] == m0[i]);
                }
            }
        }
        p = p + 1;
    }
    let marks = Arc::new(marks);
    match group_phase(l, o, w, &pm, parts, marks, cuts, workers, dispatch) {
        Ok(t) => Ok(Some(t)),
        Err(e) => Err(e),
    }
}

/// Tables over consecutive cut ranges form a chain over `[0, n)`.
proof fn lemma_btabs_cuts(l: LCols, o: OCols, w: Win, ts: Seq<BTab>, cs: Seq<usize>)
    requires
        cuts_ok(cs, o.no as int),
        ts.len() == cs.len() - 1,
        forall|i: int| 0 <= i < ts.len() ==> (#[trigger] ts[i]).lo == cs[i] && ts[i].hi == cs[i + 1]
            && gt_ok(o, ts[i].tab, q_list(l, o, w, cs[i] as int, cs[i + 1] as int)),
    ensures
        btabs_ok(l, o, w, ts),
        ts.len() >= 1,
        ts[0].lo == 0,
        ts[ts.len() - 1].hi == o.no,
{
    assert forall|i: int| 0 <= i < ts.len() implies {
        &&& (#[trigger] ts[i]).lo <= ts[i].hi <= o.no
        &&& gt_ok(o, ts[i].tab, q_list(l, o, w, ts[i].lo as int, ts[i].hi as int))
    } by {
        assert(cs[i] <= cs[i + 1]);
        assert(cs[i + 1] <= o.no);
    }
    assert forall|i: int| 0 <= i < ts.len() - 1 implies (#[trigger] ts[i]).hi == ts[i + 1].lo by {
        assert(ts[i + 1].lo == cs[i + 1]);
    }
}

/// The group table of all qualifying orders.
pub fn compute_groups(l: &LCols, o: &OCols, w: Win, workers: usize, dispatch: &mut Dispatch)
    -> (r: Result<GOut, WorkerFailure>)
    requires lcols_wf(*l), ocols_wf(*o), 1 <= workers <= MAX_WORKERS,
    ensures
        r matches Ok(t) ==> gout_ok(*o, t, q_list(*l, *o, w, 0, o.no as int)),
{
    let nl = l.nl;
    let no = o.no;
    let maybe_sorted = sample_sorted(l);
    let (ns, nsw, nsd, sest, step, wk) = sample_orders(o, w);
    assert((no as u128) * (nsw as u128) <= 0xFFFF_FFFF_FFFF_FFFFu128 * 16384) by (nonlinear_arith)
        requires no <= 0xFFFF_FFFF_FFFF_FFFFu128, nsw <= 16384;
    let est: u128 = if ns > 0 { (no as u128) * (nsw as u128) / (ns as u128) } else { 0 };
    let nwin: u64 = if est < 0x1000_0000_0000_0000 { est as u64 } else { 0x1000_0000_0000_0000 };
    // Ranges of `orders` rows of about equal work by the sample (one range at one worker): about one per 2^20 rows
    // of both tables, from two to four per worker (more ranges balance long phases; each task costs the calling
    // thread about 8 us to dispatch). Each sampled row stands for its block of `step` rows, so a range misjudges at
    // most one block of window rows.
    let mut cuts: Vec<usize> = Vec::new();
    cuts.push(0);
    cuts.push(no);
    let mut nr: usize = 1;
    if workers > 1 {
        let by_size = nl / 1048576 + no / 1048576;
        nr = if by_size < 2 * workers { 2 * workers } else if by_size > 4 * workers { 4 * workers } else { by_size };
        cuts = balanced_cuts(no, &sest, step, nr);
    }
    proof {
        assert(cuts_ok(cuts@, no as int));
        assert(cuts@.len() <= 1025);
    }
    // Cost estimates (ns units): the sorted path checks every pair and searches each window key near its hint, or by a
    // binary search when the window keys descend; the hash path scans `lineitem` and probes per run of keys.
    let mut lg: u64 = 1;
    while lg < 64 && (1u64 << lg) < nl as u64
        invariant lg <= 64, nwin <= 0x1000_0000_0000_0000, nsd <= nsw, nsw <= 16384,
        decreases 64 - lg,
    {
        lg = lg + 1;
    }
    assert(nwin <= 0x1000_0000_0000_0000);
    assert((nwin as u128) * (nsd as u128) <= 0x1000_0000_0000_0000u128 * 16384) by (nonlinear_arith)
        requires nwin <= 0x1000_0000_0000_0000u64, nsd <= 16384;
    let d0: u128 = if nsw > 1 { (nwin as u128) * (nsd as u128) / (nsw as u128 - 1) } else { 0 };
    let desc_w: u128 = if d0 < nwin as u128 { d0 } else { nwin as u128 };
    assert(desc_w * (lg as u128) * 60 <= 0x1000_0000_0000_0000u128 * 64 * 60) by (nonlinear_arith)
        requires desc_w <= 0x1000_0000_0000_0000u128, lg <= 64;
    // A run search away from the previous run costs about `lg` cache misses; the merge path pays per window key for
    // its partitioning, ordering and grouping instead.
    let cost_sorted = (nl as u128) / 2 + (nwin as u128) * 20 + desc_w * (lg as u128) * 60;
    let cost_run = (nl as u128) / 2 + (nwin as u128) * 60;
    let cost_hash = (nl as u128) * 2 + (nwin as u128) * 40;
    // The partitioned paths take about two `orders` ranges per worker (each task has one list per partition).
    let kc = if nr >= 4 * workers { 2 } else { 1 };
    let pcuts = coarse_cuts(&cuts, kc, no);
    if maybe_sorted && cost_run < cost_sorted {
        match run_path(l, o, w, workers, nwin, &pcuts, &wk, dispatch) {
            Ok(Some(t)) => return Ok(t),
            Ok(None) => {},
            Err(e) => return Err(e),
        }
    } else if maybe_sorted && cost_sorted <= cost_hash {
        match sorted_path(l, o, w, &cuts, workers, dispatch) {
            Ok(Some(t)) => return Ok(t),
            Ok(None) => {},
            Err(e) => return Err(e),
        }
    }
    hash_path(l, o, w, workers, nwin, &pcuts, dispatch)
}

/// Tasks of the sorted path: task `i` walks `orders` rows `[ob[i], ob[i + 1])` and checks the `lineitem` pairs of
/// `[lb[i], lb[i + 1])`; both are chains from 0.
pub open spec fn stasks_ok(l: LCols, o: OCols, w: Win, ts: Seq<JTask>, ob: Seq<usize>, lb: Seq<usize>) -> bool {
    &&& ob.len() == ts.len() + 1
    &&& lb.len() == ts.len() + 1
    &&& ob[0] == 0
    &&& lb[0] == 0
    &&& forall|i: int| 0 <= i < ts.len() ==> (#[trigger] ts[i]).pre() && ts[i].l == l && ts[i].o == o && ts[i].w == w
            && ts[i].olo == ob[i] && ts[i].ohi == ob[i + 1] && ts[i].clo == lb[i] && ts[i].chi == lb[i + 1]
}

/// One more task after the chains `ob`, `lb`.
proof fn lemma_stasks_push(l: LCols, o: OCols, w: Win, ts: Seq<JTask>, ob: Seq<usize>, lb: Seq<usize>, t: JTask)
    requires
        stasks_ok(l, o, w, ts, ob, lb),
        t.pre(), t.l == l, t.o == o, t.w == w,
        t.olo == ob[ob.len() - 1],
        t.clo == lb[lb.len() - 1],
    ensures
        stasks_ok(l, o, w, ts.push(t), ob.push(t.ohi), lb.push(t.chi)),
{
    let ts2 = ts.push(t);
    let ob2 = ob.push(t.ohi);
    let lb2 = lb.push(t.chi);
    assert forall|i: int| 0 <= i < ts2.len() implies (#[trigger] ts2[i]).pre() && ts2[i].l == l && ts2[i].o == o && ts2[i].w == w
        && ts2[i].olo == ob2[i] && ts2[i].ohi == ob2[i + 1] && ts2[i].clo == lb2[i] && ts2[i].chi == lb2[i + 1] by {
        if i < ts.len() {
            assert(ts2[i] == ts[i]);
        }
    }
}

/// The sorted path over the `orders` ranges `cuts`; `None` when `l_orderkey` is not sorted. The `orders` range `c`
/// checks the `lineitem` rows from the lower bound of its first key to that of the next range (made monotone), at
/// most `cap` of them; the rest of such a stretch goes to check-only tasks (empty `orders` ranges) of at most `cap`
/// rows, so no task checks much more than its share whatever the order of the `orders` keys.
fn sorted_path(l: &LCols, o: &OCols, w: Win, cuts: &Vec<usize>, workers: usize, dispatch: &mut Dispatch)
    -> (r: Result<Option<GOut>, WorkerFailure>)
    requires lcols_wf(*l), ocols_wf(*o), cuts_ok(cuts@, o.no as int), 1 <= workers <= MAX_WORKERS,
    ensures
        r matches Ok(Some(t)) ==> gout_ok(*o, t, q_list(*l, *o, w, 0, o.no as int)),
{
    let nl = l.nl;
    let no = o.no;
    let nc = cuts.len();
    let c0 = if workers == 1 { nl } else { nl / (2 * workers) };
    let cap = if c0 == 0 { 1 } else { c0 };
    let mut tasks: Vec<JTask> = Vec::new();
    let mut ob: Vec<usize> = Vec::new();
    let mut lb: Vec<usize> = Vec::new();
    ob.push(0);
    lb.push(0);
    let mut cur: usize = 0;
    let mut c: usize = 0;
    while c + 1 < nc
        invariant
            lcols_wf(*l),
            ocols_wf(*o),
            nl == l.nl,
            no == o.no,
            nc == cuts@.len(),
            cuts_ok(cuts@, no as int),
            cap >= 1,
            c + 1 <= nc,
            cur <= nl,
            c + 1 == nc ==> cur == nl,
            tasks@.len() >= c,
            ob@.len() >= 1,
            ob@[ob@.len() - 1] == cuts@[c as int],
            lb@[lb@.len() - 1] == cur,
            cuts_ok(ob@.push(no), no as int),
            cuts_ok(lb@.push(nl), nl as int),
            stasks_ok(*l, *o, w, tasks@, ob@, lb@),
        decreases nc - c,
    {
        let r = cuts[c + 1];
        let nxt = if c + 2 == nc {
            nl
        } else if r < no {
            let x = lower_bound(l, o.okey[r], 0);
            if x > cur { x } else { cur }
        } else {
            cur
        };
        let m = if nxt - cur > cap { cur + cap } else { nxt };
        let t = JTask { l: *l, o: *o, w, olo: cuts[c], ohi: r, clo: cur, chi: m };
        proof {
            assert(cuts@[c as int] <= cuts@[c + 1]);
            lemma_stasks_push(*l, *o, w, tasks@, ob@, lb@, t);
        }
        let ghost (ob0, lb0) = (ob@, lb@);
        tasks.push(t);
        ob.push(r);
        lb.push(m);
        proof {
            assert forall|i: int| 0 <= i < ob@.push(no).len() - 1 implies ob@.push(no)[i] <= #[trigger] ob@.push(no)[i + 1] by {
                if i + 1 < ob0.len() {
                    assert(ob0.push(no)[i] <= ob0.push(no)[i + 1]);
                } else if i + 1 == ob0.len() {
                    assert(ob@.push(no)[i] == cuts@[c as int]);
                }
            }
            assert forall|i: int| 0 <= i < ob@.push(no).len() implies #[trigger] ob@.push(no)[i] <= no by {
                if i < ob0.len() {
                    assert(ob0.push(no)[i] <= no);
                }
            }
            assert forall|i: int| 0 <= i < lb@.push(nl).len() - 1 implies lb@.push(nl)[i] <= #[trigger] lb@.push(nl)[i + 1] by {
                if i + 1 < lb0.len() {
                    assert(lb0.push(nl)[i] <= lb0.push(nl)[i + 1]);
                }
            }
            assert forall|i: int| 0 <= i < lb@.push(nl).len() implies #[trigger] lb@.push(nl)[i] <= nl by {
                if i < lb0.len() {
                    assert(lb0.push(nl)[i] <= nl);
                }
            }
        }
        cur = m;
        while cur < nxt
            invariant
                lcols_wf(*l),
                ocols_wf(*o),
                nl == l.nl,
                no == o.no,
                cap >= 1,
                cur <= nxt <= nl,
                c + 2 == nc ==> nxt == nl,
                tasks@.len() >= c + 1,
                r <= no,
                ob@.len() >= 1,
                ob@[ob@.len() - 1] == r,
                lb@[lb@.len() - 1] == cur,
                cuts_ok(ob@.push(no), no as int),
                cuts_ok(lb@.push(nl), nl as int),
                stasks_ok(*l, *o, w, tasks@, ob@, lb@),
            decreases nxt - cur,
        {
            let e = if nxt - cur > cap { cur + cap } else { nxt };
            let t2 = JTask { l: *l, o: *o, w, olo: r, ohi: r, clo: cur, chi: e };
            proof {
                lemma_stasks_push(*l, *o, w, tasks@, ob@, lb@, t2);
            }
            let ghost (ob0, lb0) = (ob@, lb@);
            tasks.push(t2);
            ob.push(r);
            lb.push(e);
            proof {
                assert forall|i: int| 0 <= i < ob@.push(no).len() - 1 implies ob@.push(no)[i] <= #[trigger] ob@.push(no)[i + 1] by {
                    if i + 1 < ob0.len() {
                        assert(ob0.push(no)[i] <= ob0.push(no)[i + 1]);
                    }
                }
                assert forall|i: int| 0 <= i < ob@.push(no).len() implies #[trigger] ob@.push(no)[i] <= no by {
                    if i < ob0.len() {
                        assert(ob0.push(no)[i] <= no);
                    }
                }
                assert forall|i: int| 0 <= i < lb@.push(nl).len() - 1 implies lb@.push(nl)[i] <= #[trigger] lb@.push(nl)[i + 1] by {
                    if i + 1 < lb0.len() {
                        assert(lb0.push(nl)[i] <= lb0.push(nl)[i + 1]);
                    }
                }
                assert forall|i: int| 0 <= i < lb@.push(nl).len() implies #[trigger] lb@.push(nl)[i] <= nl by {
                    if i < lb0.len() {
                        assert(lb0.push(nl)[i] <= nl);
                    }
                }
            }
            cur = e;
        }
        c = c + 1;
    }
    // The last range ends at `no` and its stretch at `nl`.
    proof {
        assert(cuts@[nc - 1] == no);
        assert(ob@[ob@.len() - 1] == no);
    }
    let nt = tasks.len();
    let ghost tv = tasks@;
    let jouts = match fork_join(dispatch, tasks) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let ghost jv = jouts@;
    // Every range checked out: then `l_orderkey` is sorted.
    let mut all_ok = true;
    let mut t: usize = 0;
    proof {
        assert forall|j: int| 0 < j < chunk_end(*l, 0) implies #[trigger] pair_ok(*l, j) by {}
    }
    while t < nt
        invariant
            lcols_wf(*l),
            nt == tv.len(),
            lb@.len() == nt + 1,
            lb@[nt as int] == nl,
            nl == l.nl,
            cuts_ok(lb@.push(nl), nl as int),
            jv == jouts@,
            jv.len() == nt,
            stasks_ok(*l, *o, w, tv, ob@, lb@),
            cuts_ok(ob@.push(no), no as int),
            ob@[nt as int] == no,
            nt >= 1,
            forall|i: int| 0 <= i < tv.len() ==> (#[trigger] tv[i]).post(jv[i]),
            t <= nt,
            all_ok ==> pairs_ok(*l, 0, chunk_end(*l, lb@[t as int] as int)),
        decreases nt - t,
    {
        let good = jouts[t].ok;
        proof {
            assert(tv[t as int].post(jv[t as int]));
            if all_ok && good {
                let (a, b) = (lb@[t as int] as int, lb@[t + 1] as int);
                assert(lb@.push(nl)[t as int] <= lb@.push(nl)[t + 1]);
                if a < l.nl {
                    lemma_pairs_join(*l, 0, a, chunk_end(*l, b));
                } else {
                    assert(b == l.nl);
                }
            }
        }
        if !good {
            all_ok = false;
        }
        t = t + 1;
    }
    if !all_ok {
        return Ok(None);
    }
    proof {
        assert(sorted(*l));
    }
    let mut tabs: Vec<BTab> = Vec::new();
    let mut jouts = jouts;
    proof {
        assert forall|i: int| 0 <= i < jv.len() implies #[trigger] gt_ok(*o, jv[i].tab, q_list(*l, *o, w, ob@[i] as int, ob@[i + 1] as int)) by {
            assert(tv[i].post(jv[i]));
        }
        assert(jouts@ =~= jv.subrange(0, jv.len() as int));
    }
    let mut c: usize = 0;
    while c < nt
        invariant
            ocols_wf(*o),
            nt == jv.len(),
            ob@.len() == nt + 1,
            cuts_ok(ob@.push(no), no as int),
            ob@[nt as int] == no,
            nt >= 1,
            jouts@ == jv.subrange(c as int, jv.len() as int),
            forall|i: int| 0 <= i < jv.len() ==> #[trigger] gt_ok(*o, jv[i].tab, q_list(*l, *o, w, ob@[i] as int, ob@[i + 1] as int)),
            c <= nt,
            tabs@.len() == c,
            forall|i: int| 0 <= i < c ==> (#[trigger] tabs@[i]).lo == ob@[i] && tabs@[i].hi == ob@[i + 1] && tabs@[i].tab == jv[i].tab,
        decreases nt - c,
    {
        let j = jouts.remove(0);
        proof {
            assert(j == jv[c as int]);
            assert(jouts@ =~= jv.subrange(c + 1, jv.len() as int));
        }
        tabs.push(BTab { tab: j.tab, lo: ob[c], hi: ob[c + 1] });
        c = c + 1;
    }
    proof {
        assert(ob@.push(no)[nt as int] == ob@[nt as int]);
        assert(ob@[nt as int] == no);
        assert forall|i: int| 0 <= i < ob@.len() - 1 implies ob@[i] <= #[trigger] ob@[i + 1] by {
            assert(ob@.push(no)[i] <= ob@.push(no)[i + 1]);
        }
        assert forall|i: int| 0 <= i < ob@.len() implies #[trigger] ob@[i] <= no by {
            assert(ob@.push(no)[i] <= no);
        }
        assert(cuts_ok(ob@, no as int));
        lemma_btabs_cuts(*l, *o, w, tabs@, ob@);
    }
    let all = match merge_tables(Ghost(*l), o, Ghost(w), tabs, workers, dispatch) {
        Ok(t) => t,
        Err(e) => return Err(e),
    };
    Ok(Some(all))
}

} // verus!
