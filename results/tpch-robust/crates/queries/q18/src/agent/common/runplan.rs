//! The parallel driver of `common::runscan`: split the rows into ranges whose first key differs from the key
//! before them, scan them in parallel (`RunTask`), and join the states in range order (`lemma_join`). The result
//! is the exact list of keys whose value sum exceeds the threshold (`hits_all`), or `None` when the keys are not
//! in ascending runs (a task reports `Unsorted`, or a range does not start above its predecessor's last key) or
//! when some task found more such keys than its buffer holds (`Full`): the caller then takes an order-independent
//! path. A task's buffer holds `BUF_MIN + rows / BUF_RATIO` keys, so a scan that ends with `None` for this reason
//! has found more than `rows / BUF_RATIO` keys in one range. General: no query, table or column is named.
use vstd::prelude::*;
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS, WorkerTask, fork_join};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::agent::common::keysum::*;
use crate::agent::common::runscan::*;

verus! {

/// Fewest slots of one task's output buffer.
pub const BUF_MIN: usize = 1024;

/// One more buffer slot per `BUF_RATIO` rows of the task's range.
pub const BUF_RATIO: usize = 8192;

/// Fewest rows per task worth a thread.
pub const MIN_TASK_ROWS: usize = 262144;

/// Buffer slots of a task over `len` rows: `BUF_MIN + len / BUF_RATIO + extra` (saturating).
fn task_cap(len: usize, extra: usize) -> (cap: usize)
    requires extra <= 0x1000_0000,
    ensures cap >= BUF_MIN,
{
    let base = len / BUF_RATIO;
    if base <= usize::MAX - BUF_MIN - extra { BUF_MIN + extra + base } else { BUF_MIN + extra }
}

/// The outcome of a run scan: the exact answer; the exact answer over the rows `0..p` before the first row below
/// its predecessor (`Prefix`); keys not in ascending runs; or a task's buffer full (with the keys found and the rows
/// scanned until then, for sizing a second scan).
pub enum RunsResult {
    Hits(Vec<Hit>),
    Prefix(Vec<Hit>, usize),
    Unsorted,
    Full(usize, usize),
}

/// The global state of the rows `0..pos` (the join of the ranges scanned so far).
pub open spec fn global_ok(keys: Seq<i64>, vals: Seq<i128>, thr: int, pos: int, cur: i64, csum: int, res: Seq<Hit>) -> bool {
    scan_inv(keys, vals, thr, 0, pos, cur, csum, res)
}

/// Start of task `t` of `nt` over `n` rows: `t * n / nt` (at least `prev`), moved forward past the rows whose key
/// equals their predecessor's, so that a run of equal keys is not split (a split is detected by the join anyway).
fn task_start(keys: &'static [i64], n: usize, t: usize, nt: usize, prev: usize) -> (s: usize)
    requires keys@.len() == n, 1 <= t < nt <= MAX_WORKERS, prev <= n,
    ensures prev <= s <= n,
{
    let q = n / nt;
    proof {
        assert(q * t <= q * nt) by (nonlinear_arith) requires t < nt, q >= 0;
        assert(q * nt <= n) by (nonlinear_arith) requires q == n / nt, nt > 0, n >= 0;
    }
    let base = q * t;
    let mut s = if base < prev { prev } else { base };
    if s > n {
        s = n;
    }
    while s < n && s > 0 && keys[s] == keys[s - 1]
        invariant prev <= s <= n, keys@.len() == n,
        decreases n - s,
    {
        s = s + 1;
    }
    s
}

/// The ranges of the tasks: non-empty, contiguous, covering `0..end`.
pub open spec fn ranges_ok(ranges: Seq<(usize, usize)>, end: int) -> bool {
    &&& (ranges.len() == 0 ==> end == 0)
    &&& (ranges.len() > 0 ==> ranges[0].0 == 0 && ranges.last().1 == end)
    &&& forall|a: int| 0 <= a < ranges.len() ==> (#[trigger] ranges[a]).0 < ranges[a].1
    &&& forall|a: int| 0 < a < ranges.len() ==> #[trigger] ranges[a].0 == ranges[a - 1].1
}

/// `ranges_ok` at one index. `scan_runs` hides `ranges_ok` and calls this lemma at the ranges it uses: unfolded in
/// `scan_runs`, the link quantifier (triggered by `ranges[a].0`, naming `ranges[a - 1]`) instantiates along the whole
/// sequence in each of its loop proofs, and the join loop's proof could exhaust its resource limit.
proof fn lemma_range_at(ranges: Seq<(usize, usize)>, end: int, a: int)
    requires ranges_ok(ranges, end), 0 <= a < ranges.len(),
    ensures
        ranges[a].0 < ranges[a].1,
        a == 0 ==> ranges[a].0 == 0,
        0 < a ==> ranges[a].0 == ranges[a - 1].1 && 0 < ranges[a].0,
        a == ranges.len() - 1 ==> ranges[a].1 == end,
{
    if 0 < a {
        assert(ranges[a - 1].0 < ranges[a - 1].1);
    }
}

/// `ranges_ok` over a non-empty row range has a range.
proof fn lemma_ranges_nonempty(ranges: Seq<(usize, usize)>, end: int)
    requires ranges_ok(ranges, end), end > 0,
    ensures ranges.len() > 0,
{
}

/// Task `a` scans its range from a fresh state.
pub open spec fn task_ok(t: RunTask, r: (usize, usize), keys: Seq<i64>, vals: Seq<i128>, thr: i128) -> bool {
    &&& t.pre()
    &&& t.start == r.0 && t.hi == r.1
    &&& t.lo@ == r.0 as int && t.hs0@ == Seq::<Hit>::empty()
    &&& t.keys@ == keys && t.vals@ == vals && t.thr == thr
}

/// Split `0..n` into at most `nt` non-empty ranges, each starting where its key differs from the previous row's.
fn make_ranges(keys: &'static [i64], n: usize, nt: usize) -> (ranges: Vec<(usize, usize)>)
    requires keys@.len() == n, 1 <= nt <= MAX_WORKERS,
    ensures ranges_ok(ranges@, n as int), ranges@.len() <= nt,
        forall|a: int| 0 <= a < ranges@.len() ==> (#[trigger] ranges@[a]).1 <= n,
{
    let mut ranges: Vec<(usize, usize)> = Vec::new();
    let mut prev: usize = 0;
    let mut t: usize = 1;
    while t <= nt
        invariant
            keys@.len() == n, 1 <= nt <= MAX_WORKERS, 1 <= t <= nt + 1, prev <= n,
            ranges_ok(ranges@, prev as int), ranges@.len() < t,
            t == nt + 1 ==> prev == n,
            forall|a: int| 0 <= a < ranges@.len() ==> (#[trigger] ranges@[a]).1 <= n,
        decreases nt + 1 - t,
    {
        let e = if t == nt { n } else { task_start(keys, n, t, nt, prev) };
        if prev < e {
            let ghost before = ranges@;
            ranges.push((prev, e));
            proof {
                assert(ranges@ == before.push((prev, e)));
                assert forall|a: int| 0 < a < ranges@.len() implies #[trigger] ranges@[a].0 == ranges@[a - 1].1 by {
                    if a < before.len() {
                        assert(ranges@[a] == before[a] && ranges@[a - 1] == before[a - 1]);
                    } else {
                        assert(ranges@[a - 1] == before.last());
                    }
                }
                assert forall|a: int| 0 <= a < ranges@.len() implies (#[trigger] ranges@[a]).0 < ranges@[a].1 by {
                    if a < before.len() { assert(ranges@[a] == before[a]); }
                }
                assert forall|a: int| 0 <= a < ranges@.len() implies (#[trigger] ranges@[a]).1 <= n by {
                    if a < before.len() { assert(ranges@[a] == before[a]); }
                }
            }
            prev = e;
        }
        t = t + 1;
    }
    ranges
}

/// Join the output `o` of the task over `s..e` into the global state of `0..s` (`first`: the task at row 0, whose
/// state is the global state); `None` when the keys are not in ascending runs or the task's buffer filled up.
fn absorb(keys: &'static [i64], vals: &'static [i128], thr: i128, s: usize, e: usize, first: bool, o: RunOut,
    res: &mut Vec<Hit>, cur: i64, csum: i128, Ghost(t): Ghost<RunTask>) -> (r: Option<(i64, i128)>)
    requires
        vals@.len() == keys@.len(), vals_bounded(vals@), s < e <= keys@.len(),
        t.post(o), task_ok(t, (s, e), keys@, vals@, thr),
        first ==> s == 0 && old(res)@.len() == 0,
        !first ==> 0 < s && global_ok(keys@, vals@, thr as int, s as int, cur, csum as int, old(res)@),
    ensures
        r matches Some(st) ==> global_ok(keys@, vals@, thr as int, o.pos as int, st.0, st.1 as int, final(res)@) && st.0 == o.cur,
{
    proof {
        assert(scan_inv(keys@, vals@, thr as int, s as int, o.pos as int, o.cur, o.csum as int, Seq::<Hit>::empty() + o.buf.view()));
        assert(Seq::<Hit>::empty() + o.buf.view() =~= o.buf.view());
        assert(o.pos > s);
    }
    if !first {
        // the previous range's last run is complete when this range starts with a larger key
        if keys[s] <= cur {
            return None;
        }
        let ghost res1 = res@;
        if csum > thr {
            res.push(Hit { key: cur, sum: csum });
        }
        let ghost mid = res@;
        let ghost bv = o.buf.view();
        o.buf.append_to(res);
        proof {
            assert(mid == if csum > thr { res1.push(Hit { key: cur, sum: csum }) } else { res1 });
            lemma_join(keys@, vals@, thr as int, s as int, o.pos as int, cur, csum as int, res1, o.cur, o.csum as int, bv);
            assert(res@ == mid + bv);
        }
    } else {
        let ghost bv = o.buf.view();
        o.buf.append_to(res);
        proof {
            assert(res@ =~= bv);
        }
    }
    match o.end {
        ScanEnd::Full => None,
        _ => Some((o.cur, o.csum)),
    }
}

/// The ascending-runs path: `Some` exact answer, or `None` when the keys are not in ascending runs or a task's
/// buffer filled up.
///
/// `whole`: every task's buffer holds as many keys as its range has rows (the scan never ends `Full`); else
/// `task_cap(rows, extra)`.
pub fn scan_runs(keys: &'static [i64], vals: &'static [i128], n: usize, thr: i128, workers: usize, extra: usize,
    whole: bool, dispatch: &mut Dispatch) -> (r: Result<RunsResult, WorkerFailure>)
    requires keys@.len() == n, vals@.len() == n, vals_bounded(vals@), 1 <= workers <= MAX_WORKERS, extra <= 0x1000_0000,
    ensures
        r matches Ok(RunsResult::Hits(hs)) ==> hits_all(keys@, vals@, thr as int, 0, n as int, hs@)
            && hits_exact(keys@, vals@, thr as int, 0, n as int, hs@),
        r matches Ok(RunsResult::Prefix(hs, p)) ==> 0 < p < n && hits_exact(keys@, vals@, thr as int, 0, p as int, hs@),
{
    hide(ranges_ok);
    if n == 0 {
        let e: Vec<Hit> = Vec::new();
        proof {
            assert forall|v: i64| kcount(keys@, v, 0, 0) > 0 && ksum(keys@, vals@, v, 0, 0) > thr implies #[trigger] has_hit(e@, v) by {
                lemma_k_empty(keys@, vals@, v, 0);
            }
        }
        return Ok(RunsResult::Hits(e));
    }
    // task count: one per worker, at least MIN_TASK_ROWS rows each
    let by_rows = n / MIN_TASK_ROWS;
    let mut nt = if by_rows < workers { by_rows } else { workers };
    if nt == 0 {
        nt = 1;
    }
    let ranges = make_ranges(keys, n, nt);
    let ntasks = ranges.len();
    // one task per range
    let mut tasks: Vec<RunTask> = Vec::new();
    let mut a: usize = 0;
    while a < ntasks
        invariant
            ntasks == ranges@.len(), a <= ntasks, tasks@.len() == a, extra <= 0x1000_0000,
            keys@.len() == n, vals@.len() == n, vals_bounded(vals@),
            ranges_ok(ranges@, n as int),
            forall|b: int| 0 <= b < ranges@.len() ==> (#[trigger] ranges@[b]).1 <= n,
            forall|b: int| 0 <= b < a ==> task_ok(#[trigger] tasks@[b], ranges@[b], keys@, vals@, thr),
        decreases ntasks - a,
    {
        let (s, e) = ranges[a];
        proof {
            lemma_range_at(ranges@, n as int, a as int);
            assert(ranges@[a as int].0 < ranges@[a as int].1);
            lemma_start(keys@, vals@, thr as int, s as int);
        }
        let cap = if whole && e - s <= usize::MAX - BUF_MIN { e - s + BUF_MIN } else { task_cap(e - s, extra) };
        tasks.push(RunTask {
            keys, vals, start: s, hi: e, cur: keys[s], csum: 0, thr,
            buf: HitBuf::new(cap),
            lo: Ghost(s as int), hs0: Ghost(Seq::empty()),
        });
        a = a + 1;
    }
    let ghost specs = tasks@;
    proof { lemma_ranges_nonempty(ranges@, n as int); }
    assert(ntasks > 0);
    let outs: Vec<RunOut> = if ntasks == 1 {
        let mut tasks = tasks;
        let task = tasks.pop().unwrap();
        assert(task == specs[0]);
        let out = task.run();
        let mut v: Vec<RunOut> = Vec::new();
        v.push(out);
        v
    } else {
        assert forall|b: int| 0 <= b < tasks@.len() implies #[trigger] tasks@[b].pre() by {
            assert(task_ok(tasks@[b], ranges@[b], keys@, vals@, thr));
        }
        match fork_join(dispatch, tasks) {
            Ok(v) => v,
            Err(e) => { return Err(e); },
        }
    };
    assert(outs@.len() == ntasks);
    assert(forall|b: int| 0 <= b < ntasks ==> #[trigger] specs[b].post(outs@[b]));
    // a task found the keys out of order, or its buffer full: report it (with the keys found and rows scanned)
    let mut found: usize = 0;
    let mut scanned: usize = 0;
    let mut full = false;
    let mut unsorted = false;
    // the first task that did not reach its range's end, and whether it stopped at a descent
    let mut first_bad: usize = ntasks;
    let mut at_descent = false;
    let mut b: usize = 0;
    while b < ntasks
        invariant
            b <= ntasks, outs@.len() == ntasks, specs.len() == ntasks, ntasks == ranges@.len(),
            first_bad == ntasks || first_bad < b,
            first_bad == ntasks ==> !at_descent,
            forall|c: int| 0 <= c < b && c < first_bad ==> (#[trigger] outs@[c]).end is Done,
            first_bad < ntasks ==> (at_descent == (outs@[first_bad as int].end is Unsorted)),
            first_bad < ntasks ==> !(outs@[first_bad as int].end is Done),
            forall|c: int| 0 <= c < ntasks ==> #[trigger] specs[c].post(outs@[c]),
            forall|c: int| 0 <= c < ntasks ==> task_ok(#[trigger] specs[c], ranges@[c], keys@, vals@, thr),
            found <= 0x8000_0000, scanned <= n, keys@.len() == n,
            ranges_ok(ranges@, n as int),
        decreases ntasks - b,
    {
        let o = &outs[b];
        proof {
            assert(specs[b as int].post(outs@[b as int]));
            assert(task_ok(specs[b as int], ranges@[b as int], keys@, vals@, thr));
        }
        match o.end {
            ScanEnd::Unsorted => {
                unsorted = true;
                if first_bad == ntasks {
                    first_bad = b;
                    at_descent = true;
                }
            },
            ScanEnd::Full => {
                full = true;
                if first_bad == ntasks {
                    first_bad = b;
                }
            },
            ScanEnd::Done => {},
        }
        let used = o.buf.len();
        let (s, _e) = ranges[b];
        let rows = o.pos - s;
        if found < 0x4000_0000 && used < 0x4000_0000 {
            found = found + used;
        }
        if rows <= n - scanned {
            scanned = scanned + rows;
        }
        b = b + 1;
    }
    if first_bad < ntasks && !at_descent {
        return Ok(if unsorted { RunsResult::Unsorted } else { RunsResult::Full(found, scanned) });
    }
    // the tasks that reached their range's end, joined in range order (then the one that stopped at a descent)
    let ndone = if first_bad < ntasks { first_bad } else { ntasks };
    proof {
        assert forall|c: int| 0 <= c < ndone implies #[trigger] outs@[c].pos == ranges@[c].1 by {
            assert(outs@[c].end is Done);
            assert(specs[c].post(outs@[c]));
            assert(task_ok(specs[c], ranges@[c], keys@, vals@, thr));
        }
        if first_bad < ntasks {
            assert(outs@[first_bad as int].end is Unsorted);
        }
    }
    // reverse the outputs, so that popping takes them in range order
    let ghost outs0 = outs@;
    let mut outs = outs;
    let mut rev: Vec<RunOut> = Vec::new();
    while outs.len() > 0
        invariant
            outs@.len() + rev@.len() == ntasks, outs0.len() == ntasks,
            outs@ == outs0.subrange(0, outs@.len() as int),
            forall|j: int| 0 <= j < rev@.len() ==> #[trigger] rev@[j] == outs0[ntasks - 1 - j],
        decreases outs.len(),
    {
        let ghost before = rev@;
        let o = outs.pop().unwrap();
        rev.push(o);
        proof {
            assert forall|j: int| 0 <= j < rev@.len() implies #[trigger] rev@[j] == outs0[ntasks - 1 - j] by {
                if j < before.len() { assert(rev@[j] == before[j]); }
            }
        }
    }
    // join in range order
    let mut res: Vec<Hit> = Vec::with_capacity(found + 1);
    let mut cur: i64 = 0;
    let mut csum: i128 = 0;
    let mut k: usize = 0;
    while k < ndone
        invariant
            k <= ndone, ndone <= ntasks, ntasks == ranges@.len(), rev@.len() == ntasks - k, outs0.len() == ntasks, specs.len() == ntasks,
            forall|j: int| 0 <= j < rev@.len() ==> #[trigger] rev@[j] == outs0[ntasks - 1 - j],
            forall|b: int| 0 <= b < ntasks ==> #[trigger] specs[b].post(outs0[b]),
            forall|b: int| 0 <= b < ntasks ==> task_ok(#[trigger] specs[b], ranges@[b], keys@, vals@, thr),
            forall|c: int| 0 <= c < ndone ==> #[trigger] outs0[c].pos == ranges@[c].1,
            keys@.len() == n, vals@.len() == n, vals_bounded(vals@),
            ranges_ok(ranges@, n as int),
            forall|b: int| 0 <= b < ranges@.len() ==> (#[trigger] ranges@[b]).1 <= n,
            k > 0 ==> global_ok(keys@, vals@, thr as int, ranges@[k - 1].1 as int, cur, csum as int, res@),
            k == 0 ==> res@.len() == 0,
        decreases ndone - k,
    {
        let o = rev.pop().unwrap();
        let (s, e) = ranges[k];
        proof {
            lemma_range_at(ranges@, n as int, k as int);
            assert(o == outs0[k as int]);
            assert(specs[k as int].post(o));
            assert(task_ok(specs[k as int], ranges@[k as int], keys@, vals@, thr));
            assert(o.pos == ranges@[k as int].1);
            if k > 0 {
                assert(ranges@[k as int].0 == ranges@[k as int - 1].1);
            }
        }
        match absorb(keys, vals, thr, s, e, k == 0, o, &mut res, cur, csum, Ghost(specs[k as int])) {
            Some(st) => {
                cur = st.0;
                csum = st.1;
            },
            None => { return Ok(RunsResult::Unsorted); },
        }
        k = k + 1;
    }
    if first_bad < ntasks {
        // the task that stopped at a descent: the rows 0..pos, ended by the descent at pos
        let o = rev.pop().unwrap();
        let (s, e) = ranges[k];
        let pos = o.pos;
        let ghost t = specs[k as int];
        proof {
            assert(k == first_bad);
            lemma_range_at(ranges@, n as int, k as int);
            assert(o == outs0[k as int]);
            assert(o.end is Unsorted);
            assert(t.post(o));
            assert(task_ok(t, ranges@[k as int], keys@, vals@, thr));
            if k > 0 {
                assert(ranges@[k as int].0 == ranges@[k as int - 1].1);
            }
        }
        match absorb(keys, vals, thr, s, e, k == 0, o, &mut res, cur, csum, Ghost(t)) {
            Some(st) => {
                cur = st.0;
                csum = st.1;
            },
            None => { return Ok(RunsResult::Unsorted); },
        }
        let last = Hit { key: cur, sum: csum };
        proof {
            assert(keys@[pos as int] < cur);
            assert(pos < n);
            if pos == 0 {
                assert(cur == keys@[0]);
            }
            lemma_finish(keys@, vals@, thr as int, 0, pos as int, cur, csum as int, res@, last);
        }
        if csum > thr {
            res.push(last);
        }
        return Ok(RunsResult::Prefix(res, pos));
    }
    let last = Hit { key: cur, sum: csum };
    proof {
        lemma_range_at(ranges@, n as int, ntasks - 1);
        assert(ranges@[ntasks - 1].1 == n);
        lemma_finish(keys@, vals@, thr as int, 0, n as int, cur, csum as int, res@, last);
    }
    let ghost res0 = res@;
    if csum > thr {
        res.push(last);
    }
    proof {
        lemma_exact_all(keys@, vals@, thr as int, 0, n as int, res@);
    }
    Ok(RunsResult::Hits(res))
}

/// `found * n / scanned + found / 8 + 1` keys (saturating): the keys of `n` rows estimated from `found` keys among
/// the `scanned` first rows of the tasks' ranges, with a margin of one eighth.
fn estimate_keys(found: usize, scanned: usize, n: usize) -> (e: usize)
    requires scanned > 0,
{
    let f = found as u128;
    assert(f * (n as u128) <= 0xFFFF_FFFF_FFFF_FFFF * 0xFFFF_FFFF_FFFF_FFFFu128) by (nonlinear_arith)
        requires f <= 0xFFFF_FFFF_FFFF_FFFF, n <= 0xFFFF_FFFF_FFFF_FFFF;
    let p = f * (n as u128);
    let e = p / (scanned as u128) + f / 8 + 1;
    if e < 0xFFFF_FFFF_FFFF_FFFF { e as usize } else { usize::MAX }
}

/// The run scan with buffers sized from a first scan: when a task's buffer fills, the keys of the whole column are
/// estimated from the rows scanned and, when at most `max_keys`, the column is scanned again with room for them
/// (`Full` otherwise).
pub fn scan_runs_sized(keys: &'static [i64], vals: &'static [i128], n: usize, thr: i128, workers: usize, max_keys: usize,
    dispatch: &mut Dispatch) -> (r: Result<RunsResult, WorkerFailure>)
    requires keys@.len() == n, vals@.len() == n, vals_bounded(vals@), 1 <= workers <= MAX_WORKERS,
    ensures
        r matches Ok(RunsResult::Hits(hs)) ==> hits_all(keys@, vals@, thr as int, 0, n as int, hs@)
            && hits_exact(keys@, vals@, thr as int, 0, n as int, hs@),
        r matches Ok(RunsResult::Prefix(hs, p)) ==> 0 < p < n && hits_exact(keys@, vals@, thr as int, 0, p as int, hs@),
{
    let first = scan_runs(keys, vals, n, thr, workers, 0, false, dispatch);
    match first {
        Ok(RunsResult::Full(found, scanned)) => {
            let est = if scanned == 0 { usize::MAX } else { estimate_keys(found, scanned, n) };
            if est <= max_keys && est <= 0x0400_0000 {
                let by_rows = n / MIN_TASK_ROWS;
                let nt = if by_rows < 1 { 1 } else if by_rows < workers { by_rows } else { workers };
                scan_runs(keys, vals, n, thr, workers, 2 * est / nt + 1024, false, dispatch)
            } else {
                Ok(RunsResult::Full(found, scanned))
            }
        },
        other => other,
    }
}

} // verus!
