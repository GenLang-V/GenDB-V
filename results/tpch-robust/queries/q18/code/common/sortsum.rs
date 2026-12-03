//! Per-key sums over a key column in non-decreasing order: a parallel check of the order (`check_sorted`) and the
//! sums of a strictly ascending list of keys (`key_sums`), each found by a galloping search that starts where the
//! previous key's rows end (probes at distance 1, 2, 4, .. and then halving), so a task's work grows with the log
//! of the gaps between its keys, not with the rows. Tasks share the stored columns (`&'static` slices); each owns a
//! chunk of the keys and its output slots. General: no query, table or column is named.
use vstd::prelude::*;
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS, WorkerTask};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::gendb_entry::work::put;
use crate::agent::common::keysum::*;
use crate::agent::common::runscan::{Hit, hits_ascending, vals_bounded, val_bound};
use crate::agent::aggjoin::ranges_cover;
use crate::agent::split::*;

verus! {

/// Rows `0..n` of `keys` are in non-decreasing order.
pub open spec fn sorted_upto(keys: Seq<i64>, n: int) -> bool {
    forall|a: int, b: int| 0 <= a <= b < n ==> #[trigger] keys[a] <= #[trigger] keys[b]
}

/// Each row `j` of `lo..hi` is at most the next row.
pub open spec fn steps_up(keys: Seq<i64>, lo: int, hi: int) -> bool {
    forall|j: int| lo <= j < hi ==> #[trigger] keys[j] <= keys[j + 1]
}

/// Non-decreasing steps chain: `keys[a] <= keys[b]`.
proof fn lemma_chain(keys: Seq<i64>, a: int, b: int)
    requires a <= b, steps_up(keys, a, b),
    ensures keys[a] <= keys[b],
    decreases b - a,
{
    if a < b {
        assert(keys[a] <= keys[a + 1]);
        lemma_chain(keys, a + 1, b);
    }
}

/// Check the steps of the pairs `(j, j + 1)` for `j` in `lo..hi`.
pub struct StepTask {
    pub keys: &'static [i64],
    pub n: usize,
    pub lo: usize,
    pub hi: usize,
}

impl WorkerTask for StepTask {
    type Output = bool;

    open spec fn pre(&self) -> bool { self.lo <= self.hi && self.hi + 1 <= self.n && self.n == self.keys@.len() }

    open spec fn post(&self, ok: bool) -> bool { ok ==> steps_up(self.keys@, self.lo as int, self.hi as int) }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (ok: bool) {
        let keys = self.keys;
        let mut j = self.lo;
        while j < self.hi
            invariant self.lo <= j <= self.hi, self.hi + 1 <= self.n, self.n == keys@.len(), keys@ == self.keys@,
                steps_up(keys@, self.lo as int, j as int),
            decreases self.hi - j,
        {
            if keys[j] > keys[j + 1] {
                return false;
            }
            j = j + 1;
        }
        true
    }
}

/// Whether `keys` (of `n` rows) is in non-decreasing order, checked by up to `workers` tasks.
pub fn check_sorted(keys: &'static [i64], n: usize, workers: usize, dispatch: &mut Dispatch) -> (r: Result<bool, WorkerFailure>)
    requires keys@.len() == n, 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(true) ==> sorted_upto(keys@, n as int),
{
    if n <= 1 {
        return Ok(true);
    }
    let m = n - 1;
    let nt = task_count(m, workers, MIN_SCAN_ROWS);
    let ranges = split_ranges(m, nt);
    let ghost rs = ranges_view(ranges@);
    let mut tasks: Vec<StepTask> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            t <= nt, nt == ranges@.len(), nt <= MAX_WORKERS, rs == ranges_view(ranges@), ranges_cover(rs, m as int),
            m + 1 == n, n == keys@.len(), tasks@.len() == t,
            forall|u: int| 0 <= u < t ==> (#[trigger] tasks@[u]).pre() && tasks@[u].lo as int == rs[u].0
                && tasks@[u].hi as int == rs[u].1 && tasks@[u].keys == keys,
        decreases nt - t,
    {
        let (lo, hi) = ranges[t];
        proof { lemma_range_bounds(rs, m as int, t as int); }
        tasks.push(StepTask { keys, n, lo, hi });
        t = t + 1;
    }
    let ghost specs = tasks@;
    let outs = run_tasks(tasks, dispatch)?;
    let mut w: usize = 0;
    while w < nt
        invariant w <= nt, outs@.len() == nt, specs.len() == nt,
            forall|u: int| 0 <= u < nt ==> #[trigger] specs[u].post(outs@[u]),
            forall|u: int| 0 <= u < w ==> #[trigger] outs@[u],
        decreases nt - w,
    {
        if !outs[w] {
            return Ok(false);
        }
        w = w + 1;
    }
    proof {
        assert(steps_up(keys@, 0, m as int)) by {
            assert forall|j: int| 0 <= j < m implies #[trigger] keys@[j] <= keys@[j + 1] by {
                lemma_range_owner(rs, m as int, j);
                let u = range_owner(rs, j);
                assert(rs[u].0 <= j < rs[u].1);
                assert(specs[u].post(outs@[u]));
            }
        }
        assert forall|a: int, b: int| 0 <= a <= b < n implies #[trigger] keys@[a] <= #[trigger] keys@[b] by {
            lemma_chain(keys@, a, b);
        }
    }
    Ok(true)
}

/// The sums `out[e] = ksum(keys, vals, tk[e], 0, n)` of a chunk of strictly ascending keys over a sorted column.
pub struct SumTask {
    pub keys: &'static [i64],
    pub vals: &'static [i128],
    pub n: usize,
    pub tk: Vec<i64>,
    pub out: Vec<i128>,
    pub lo: usize,
    pub hi: usize,
}

pub open spec fn sum_pre(s: SumTask) -> bool {
    &&& s.keys@.len() == s.n && s.vals@.len() == s.n
    &&& sorted_upto(s.keys@, s.n as int)
    &&& vals_bounded(s.vals@)
    &&& s.out@.len() == s.tk@.len()
    &&& forall|a: int, b: int| 0 <= a < b < s.tk@.len() ==> #[trigger] s.tk@[a] < #[trigger] s.tk@[b]
}

pub open spec fn sums_ok(keys: Seq<i64>, vals: Seq<i128>, n: int, tk: Seq<i64>, out: Seq<i128>, upto: int) -> bool {
    &&& out.len() == tk.len()
    &&& forall|e: int| 0 <= e < upto ==> #[trigger] out[e] as int == ksum(keys, vals, tk[e], 0, n)
}

/// The rows `lo..` of key `k` (rows before `lo` and the rows `lo..a` below `k`, rows `a..j` equal to it, the rest
/// above it) hold all of `k`'s sum.
proof fn lemma_run_sum(keys: Seq<i64>, vals: Seq<i128>, n: int, k: i64, a: int, j: int)
    requires
        0 <= a <= j <= n, n <= keys.len(), sorted_upto(keys, n),
        forall|x: int| 0 <= x < a ==> #[trigger] keys[x] < k,
        forall|x: int| a <= x < j ==> #[trigger] keys[x] == k,
        j < n ==> keys[j] != k,
        forall|x: int| a <= x < n ==> #[trigger] keys[x] >= k,
    ensures ksum(keys, vals, k, 0, n) == ksum(keys, vals, k, a, j),
{
    lemma_k_split(keys, vals, k, 0, a, n);
    lemma_k_split(keys, vals, k, a, j, n);
    lemma_k_absent(keys, vals, k, 0, a);
    assert forall|x: int| j <= x < n implies keys[x] != k by {
        assert(keys[j] <= keys[x]);
        assert(keys[j] >= k);
    }
    lemma_k_absent(keys, vals, k, j, n);
}

impl WorkerTask for SumTask {
    type Output = Vec<i128>;

    open spec fn pre(&self) -> bool { sum_pre(*self) }

    open spec fn post(&self, out: Vec<i128>) -> bool {
        sums_ok(self.keys@, self.vals@, self.n as int, self.tk@, out@, self.tk@.len() as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    #[verifier::loop_isolation(false)]
    fn run(self) -> (r: Vec<i128>) {
        let keys = self.keys;
        let vals = self.vals;
        let n = self.n;
        let tk = self.tk;
        let mut out = self.out;
        let m = tk.len();
        // every row before `pos` is at most the previous key (none before the first)
        let mut pos: usize = 0;
        let mut e: usize = 0;
        while e < m
            invariant
                e <= m, m == tk@.len(), pos <= n, sum_pre(self), keys@ == self.keys@, vals@ == self.vals@, n == self.n,
                tk@ == self.tk@, out@.len() == m,
                sums_ok(keys@, vals@, n as int, tk@, out@, e as int),
                e == 0 ==> pos == 0,
                e > 0 ==> forall|x: int| 0 <= x < pos ==> #[trigger] keys@[x] <= tk@[e - 1],
            decreases m - e,
        {
            let k = tk[e];
            proof {
                if e > 0 { assert(tk@[e - 1] < tk@[e as int]); }
            }
            // the first row at or above k, searched from pos: galloping (steps 1, 2, 4, ..) until a row at or above
            // k is met, then halving
            let mut lo = pos;
            let mut hi = n;
            let mut step: usize = 1;
            let mut gallop = true;
            while lo < hi
                invariant
                    pos <= lo <= hi <= n, n == keys@.len(), sorted_upto(keys@, n as int), 1 <= step,
                    forall|x: int| 0 <= x < lo ==> #[trigger] keys@[x] < k,
                    forall|x: int| hi <= x < n ==> #[trigger] keys@[x] >= k,
                decreases hi - lo,
            {
                let half = (hi - lo) / 2;
                let d = if gallop && step <= half { step - 1 } else { half };
                let mid = lo + d;
                if keys[mid] < k {
                    proof {
                        assert forall|x: int| 0 <= x < mid + 1 implies #[trigger] keys@[x] < k by {
                            if x >= lo { assert(keys@[x] <= keys@[mid as int]); }
                        }
                    }
                    lo = mid + 1;
                    if gallop && step <= half {
                        step = step * 2;
                    }
                } else {
                    proof {
                        assert forall|x: int| mid <= x < n implies #[trigger] keys@[x] >= k by {
                            assert(keys@[mid as int] <= keys@[x]);
                        }
                    }
                    hi = mid;
                    gallop = false;
                }
            }
            let a = lo;
            // the rows of k
            let mut s: i128 = 0;
            let mut j = a;
            while j < n && keys[j] == k
                invariant
                    a <= j <= n, n == keys@.len(), vals@.len() == n, vals_bounded(vals@),
                    forall|x: int| a <= x < j ==> #[trigger] keys@[x] == k,
                    s as int == ksum(keys@, vals@, k, a as int, j as int),
                    -((j - a) as int) * val_bound() <= s <= ((j - a) as int) * val_bound(),
                decreases n - j,
            {
                proof {
                    lemma_k_step(keys@, vals@, k, a as int, j as int);
                    assert(-val_bound() <= vals@[j as int] <= val_bound());
                    assert(((j + 1 - a) as int) * val_bound() == ((j - a) as int) * val_bound() + val_bound()) by (nonlinear_arith);
                    assert(((j - a) as int) * val_bound() <= 0x1_0000_0000_0000_0000 * val_bound()) by (nonlinear_arith)
                        requires j - a <= 0x1_0000_0000_0000_0000;
                }
                s = s + vals[j];
                j = j + 1;
            }
            proof {
                lemma_run_sum(keys@, vals@, n as int, k, a as int, j as int);
            }
            let ghost o0 = out@;
            put(&mut out, e, s);
            proof {
                assert forall|e2: int| 0 <= e2 < e + 1 implies #[trigger] out@[e2] as int == ksum(keys@, vals@, tk@[e2], 0, n as int) by {
                    if e2 < e { assert(out@[e2] == o0[e2]); }
                }
                assert forall|x: int| 0 <= x < j implies #[trigger] keys@[x] <= tk@[e as int] by {
                    if x >= a { assert(keys@[x] == k); }
                }
            }
            pos = j;
            e = e + 1;
        }
        out
    }
}

/// The sums `ksum(keys, vals, hs[e].key, 0, n)` of the keys of the strictly ascending `hs` over the sorted column
/// `keys` (of `n` rows), computed by up to `workers` tasks over chunks of the keys.
pub fn key_sums(keys: &'static [i64], vals: &'static [i128], n: usize, hs: &Vec<Hit>, workers: usize, dispatch: &mut Dispatch)
    -> (r: Result<Vec<i128>, WorkerFailure>)
    requires
        keys@.len() == n, vals@.len() == n, sorted_upto(keys@, n as int), vals_bounded(vals@), hits_ascending(hs@),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Ok(sums) ==> sums@.len() == hs@.len()
            && forall|e: int| 0 <= e < hs@.len() ==> #[trigger] sums@[e] as int == ksum(keys@, vals@, hs@[e].key, 0, n as int),
{
    let nh = hs.len();
    let nt = task_count(nh, workers, SUM_TASK_KEYS);
    let ranges = split_ranges(nh, nt);
    let ghost rs = ranges_view(ranges@);
    let mut tasks: Vec<SumTask> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            t <= nt, nt == ranges@.len(), nt <= MAX_WORKERS, rs == ranges_view(ranges@), ranges_cover(rs, nh as int),
            nh == hs@.len(), keys@.len() == n, vals@.len() == n, sorted_upto(keys@, n as int), vals_bounded(vals@),
            hits_ascending(hs@), tasks@.len() == t,
            forall|u: int| 0 <= u < t ==> sum_pre(#[trigger] tasks@[u]) && tasks@[u].keys == keys && tasks@[u].vals == vals
                && tasks@[u].n == n && tasks@[u].tk@.len() == rs[u].1 - rs[u].0
                && forall|i: int| 0 <= i < tasks@[u].tk@.len() ==> #[trigger] tasks@[u].tk@[i] == hs@[rs[u].0 + i].key,
        decreases nt - t,
    {
        let (lo, hi) = ranges[t];
        proof { lemma_range_bounds(rs, nh as int, t as int); }
        let mut tk: Vec<i64> = Vec::with_capacity(hi - lo);
        let mut i = lo;
        while i < hi
            invariant lo <= i <= hi, hi <= nh, nh == hs@.len(), tk@.len() == i - lo,
                forall|x: int| 0 <= x < tk@.len() ==> #[trigger] tk@[x] == hs@[lo + x].key,
            decreases hi - i,
        {
            tk.push(hs[i].key);
            i = i + 1;
        }
        let out: Vec<i128> = vec![0i128; hi - lo];
        let task = SumTask { keys, vals, n, tk, out, lo, hi };
        proof {
            assert forall|a: int, b: int| 0 <= a < b < task.tk@.len() implies #[trigger] task.tk@[a] < #[trigger] task.tk@[b] by {
                assert(hs@[lo + a].key < hs@[lo + b].key);
            }
        }
        let ghost before = tasks@;
        tasks.push(task);
        proof {
            assert forall|u: int| 0 <= u < t + 1 implies sum_pre(#[trigger] tasks@[u]) && tasks@[u].keys == keys && tasks@[u].vals == vals
                && tasks@[u].n == n && tasks@[u].tk@.len() == rs[u].1 - rs[u].0
                && forall|i: int| 0 <= i < tasks@[u].tk@.len() ==> #[trigger] tasks@[u].tk@[i] == hs@[rs[u].0 + i].key by {
                if u < t { assert(tasks@[u] == before[u]); }
            }
        }
        t = t + 1;
    }
    let ghost specs = tasks@;
    let outs = run_tasks(tasks, dispatch)?;
    // the chunks' sums in key order
    let mut sums: Vec<i128> = Vec::with_capacity(nh);
    let mut w: usize = 0;
    while w < nt
        invariant
            w <= nt, nt == ranges@.len(), outs@.len() == nt, specs.len() == nt, rs == ranges_view(ranges@),
            ranges_cover(rs, nh as int), nh == hs@.len(),
            forall|u: int| 0 <= u < nt ==> #[trigger] specs[u].post(outs@[u]),
            forall|u: int| 0 <= u < nt ==> (#[trigger] specs[u]).keys == keys && specs[u].vals == vals && specs[u].n == n
                && specs[u].tk@.len() == rs[u].1 - rs[u].0
                && forall|i: int| 0 <= i < specs[u].tk@.len() ==> #[trigger] specs[u].tk@[i] == hs@[rs[u].0 + i].key,
            sums@.len() == (if w == 0 { 0 } else { rs[w - 1].1 }),
            forall|e: int| 0 <= e < sums@.len() ==> #[trigger] sums@[e] as int == ksum(keys@, vals@, hs@[e].key, 0, n as int),
        decreases nt - w,
    {
        let o = &outs[w];
        proof {
            lemma_range_bounds(rs, nh as int, w as int);
            if w > 0 { assert(rs[w - 1].1 == rs[w as int].0); }
            assert(specs[w as int].post(outs@[w as int]));
        }
        let len = o.len();
        let mut i: usize = 0;
        let ghost s0 = sums@;
        while i < len
            invariant
                i <= len, len == o@.len(), sums@.len() == s0.len() + i, s0.len() == rs[w as int].0,
                o@.len() == rs[w as int].1 - rs[w as int].0, rs[w as int].1 <= nh, nh == hs@.len(),
                sums_ok(keys@, vals@, n as int, specs[w as int].tk@, o@, o@.len() as int),
                forall|x: int| 0 <= x < specs[w as int].tk@.len() ==> #[trigger] specs[w as int].tk@[x] == hs@[rs[w as int].0 + x].key,
                forall|e: int| 0 <= e < sums@.len() ==> #[trigger] sums@[e] as int == ksum(keys@, vals@, hs@[e].key, 0, n as int),
            decreases len - i,
        {
            proof { assert(o@[i as int] as int == ksum(keys@, vals@, specs[w as int].tk@[i as int], 0, n as int)); }
            sums.push(o[i]);
            i = i + 1;
        }
        w = w + 1;
    }
    proof {
        assert(sums@.len() == nh);
    }
    Ok(sums)
}

/// Fewest keys per sum task worth a thread.
pub const SUM_TASK_KEYS: usize = 4096;

} // verus!
