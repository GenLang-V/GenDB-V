//! The lineitem scan of a call (`count_all`):
//! 1. how orders rows are found: the model of `o_orderkey` (`model`, `scan::Look`), when few rows are estimated to
//!    qualify (`estimate_quals`, `LOOKUP_COST_ROWS`) and a test on evenly spaced orders rows finds their keys (at
//!    most 1 in 64 missed); otherwise, or when the scan with the model meets a key the model does not find (that
//!    scan is discarded), the join path (`qual::count_join`), which builds its tables in the call (`fidx`);
//! 2. the scan (`scan_all`): one task per worker (at most `MAX_TASKS`); the rows are cut into chunks of about
//!    `CHUNK_ROWS` rows and task `t` scans chunks `t, t + nt, t + 2 nt, ..` (`chunk_of`), so that rows whose work
//!    is dense in one stretch of the table (for example a table stored in date order) spread over all tasks; each
//!    task allocates its scratch buffers and its output itself, on the pool thread that runs it; one worker scans the
//!    whole range on the calling thread;
//! 3. the merge of the per-chunk counts in chunk order (`merge`).
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::agent::common::selection::*;
use crate::agent::scan::*;
use crate::agent::tables::*;
use crate::agent::model::{build_model, model_test};
use crate::agent::qual::count_join;

verus! {

/// Start of part `k` when `n` items are split into `w` parts: `k * (n / w) + min(k, n % w)`.
pub open spec fn split_at(n: int, w: int, k: int) -> int {
    k * (n / w) + if k < n % w { k } else { n % w }
}

/// The part boundaries are non-decreasing and end at `n`.
pub proof fn lemma_split(n: int, w: int, k: int)
    requires 0 <= n, 1 <= w, 0 <= k < w,
    ensures
        split_at(n, w, k + 1) == split_at(n, w, k) + n / w + if k < n % w { 1int } else { 0int },
        0 <= split_at(n, w, k) <= split_at(n, w, k + 1) <= n,
        split_at(n, w, 0) == 0,
        split_at(n, w, w) == n,
{
    let (q, r) = (n / w, n % w);
    assert(n == w * q + r && 0 <= r < w && 0 <= q) by (nonlinear_arith) requires q == n / w, r == n % w, 0 <= n, 1 <= w;
    assert((k + 1) * q == k * q + q) by (nonlinear_arith);
    assert(w * q == q * w) by (nonlinear_arith);
    assert(0 <= k * q) by (nonlinear_arith) requires 0 <= k, 0 <= q;
    assert((k + 1) * q <= w * q) by (nonlinear_arith) requires k + 1 <= w, 0 <= q;
    assert(0 * q == 0);
}

/// The counts of `[0, 0)` are empty.
pub proof fn lemma_acc_empty(sv: StoresView, q: Probe)
    ensures acc_ok2(Counts { n0: 0, h0: 0, n1: 0, h1: 0, miss: 0 }, sv, q, 0, 0),
{
}

/// Adds the counts `b` of `[mid, hi)` to the counts `a` of `[0, mid)`: the counts of `[0, hi)`.
pub fn merge(a: &mut Counts, b: &Counts, Ghost(sv): Ghost<StoresView>, Ghost(q): Ghost<Probe>, Ghost(mid): Ghost<int>, Ghost(hi): Ghost<int>)
    requires
        0 <= mid <= hi <= usize::MAX,
        acc_ok2(*old(a), sv, q, 0, mid),
        acc_ok2(*b, sv, q, mid, hi),
    ensures
        acc_ok2(*final(a), sv, q, 0, hi),
        final(a).miss == 0 <==> (old(a).miss == 0 && b.miss == 0),
{
    proof {
        if a.miss == 0 && b.miss == 0 {
            assert forall|i: int| 0 <= #[trigger] t_n(sv, q, 0)(i) <= 1 by {}
            assert forall|i: int| 0 <= #[trigger] t_h(sv, q, 0)(i) <= 1 by {}
            assert forall|i: int| 0 <= #[trigger] t_n(sv, q, 1)(i) <= 1 by {}
            assert forall|i: int| 0 <= #[trigger] t_h(sv, q, 1)(i) <= 1 by {}
            lemma_range_sum_split(guard(p_qual(sv, q), t_n(sv, q, 0)), 0, mid, hi);
            lemma_range_sum_split(guard(p_qual(sv, q), t_h(sv, q, 0)), 0, mid, hi);
            lemma_range_sum_split(guard(p_qual(sv, q), t_n(sv, q, 1)), 0, mid, hi);
            lemma_range_sum_split(guard(p_qual(sv, q), t_h(sv, q, 1)), 0, mid, hi);
        }
    }
    a.n0 = a.n0 + b.n0;
    a.h0 = a.h0 + b.h0;
    a.n1 = a.n1 + b.n1;
    a.h1 = a.h1 + b.h1;
    a.miss = a.miss + b.miss;
}

/// Most tasks of one scan. The scan is memory-bound: more threads only compete for bandwidth (measured on the
/// TPC-H SF100 data: 32 tasks ~130 ms at 64 workers, 48 tasks ~160 ms, 64 tasks ~150 ms).
pub const MAX_TASKS: usize = 32;

/// Rows per chunk of a parallel scan, about: `nl / CHUNK_ROWS + 1` chunks of equal sizes.
pub const CHUNK_ROWS: usize = 65536;

/// The `j`-th chunk of task `t` of `nt`.
pub open spec fn chunk_of(t: int, j: int, nt: int) -> int {
    t + j * nt
}

/// Task `t` has the chunks `chunk_of(t, j, nt)` for `j < cnt`: exactly those below `nch`.
pub open spec fn chunks_ok(t: int, nt: int, nch: int, cnt: int) -> bool {
    forall|j: int| 0 <= j ==> (j < cnt <==> #[trigger] chunk_of(t, j, nt) < nch)
}

/// The scan of the chunks of task `t` as a `fork_join` task: their counts, in chunk order. The task allocates its
/// scratch buffers and its output in `run`.
pub struct ScanTask {
    pub c: Cols,
    pub q: Probe,
    pub look: Look,
    pub t: usize,
    pub nt: usize,
    pub nch: usize,
    pub cnt: usize,
    pub sv: Ghost<StoresView>,
}

/// The counts of chunk `ch` of `nch`.
pub open spec fn chunk_counts(acc: Counts, sv: StoresView, q: Probe, look_hash: bool, nch: int, ch: int) -> bool {
    &&& acc_ok2(acc, sv, q, split_at(n_l(sv), nch, ch), split_at(n_l(sv), nch, ch + 1))
    &&& look_hash ==> acc.miss == 0
}

/// The output `o` of task `u`: the counts of its `cnt` chunks.
pub open spec fn task_out(o: Seq<Counts>, cnt: int, u: int, nt: int, nch: int, sv: StoresView, q: Probe, hash: bool) -> bool {
    &&& o.len() == cnt
    &&& chunks_ok(u, nt, nch, cnt)
    &&& forall|j: int| 0 <= j < cnt ==> #[trigger] chunk_counts(o[j], sv, q, hash, nch, chunk_of(u, j, nt))
}

impl WorkerTask for ScanTask {
    type Output = Vec<Counts>;

    open spec fn pre(&self) -> bool {
        &&& cols_ok(self.c, self.sv@)
        &&& probe_ok(self.q)
        &&& look_ok(&self.look, self.sv@)
        &&& 1 <= self.nt && self.t < self.nt && 1 <= self.nch
        &&& chunks_ok(self.t as int, self.nt as int, self.nch as int, self.cnt as int)
    }

    open spec fn post(&self, out: Vec<Counts>) -> bool {
        &&& out@.len() == self.cnt
        &&& forall|j: int| 0 <= j < self.cnt ==> #[trigger] chunk_counts(out@[j], self.sv@, self.q, look_exact(&self.look),
                self.nch as int, chunk_of(self.t as int, j, self.nt as int))
    }

    fn declared_rows(&self) -> (u64, u64) {
        (0, self.c.nl as u64)
    }

    fn run(self) -> (r: Vec<Counts>) {
        let ScanTask { c, q, look, t, nt, nch, cnt, sv } = self;
        let mut out: Vec<Counts> = Vec::with_capacity(cnt);
        let mut bf = new_bufs();
        let n = c.nl;
        let mut j: usize = 0;
        let mut ch: usize = t;
        proof {
            assert(chunk_of(t as int, 0, nt as int) == t);
        }
        while j < cnt
            invariant
                cols_ok(c, sv@), probe_ok(q), look_ok(&look, sv@), bufs_ok(bf), n == c.nl,
                1 <= nt, t < nt, 1 <= nch, chunks_ok(t as int, nt as int, nch as int, cnt as int),
                out@.len() == j, j <= cnt, j < cnt ==> ch == chunk_of(t as int, j as int, nt as int),
                forall|u: int| 0 <= u < j ==> #[trigger] chunk_counts(out@[u], sv@, q, look_exact(&look), nch as int,
                    chunk_of(t as int, u, nt as int)),
            decreases cnt - j,
        {
            proof {
                assert(chunk_of(t as int, j as int, nt as int) < nch);
                lemma_split(n as int, nch as int, ch as int);
            }
            let lo = ch * (n / nch) + if ch < n % nch { ch } else { n % nch };
            let hi = lo + n / nch + if ch < n % nch { 1usize } else { 0usize };
            let acc = scan_range(&c, &q, &look, lo, hi, &mut bf, sv);
            let ghost out0 = out@;
            out.push(acc);
            proof {
                assert forall|u: int| 0 <= u < j + 1 implies #[trigger] chunk_counts(out@[u], sv@, q, look_exact(&look), nch as int,
                    chunk_of(t as int, u, nt as int)) by {
                    if u < j { assert(out@[u] == out0[u]); }
                }
                if j + 1 < cnt {
                    assert(chunk_of(t as int, j + 1, nt as int) == ch + nt) by (nonlinear_arith)
                        requires ch == chunk_of(t as int, j as int, nt as int);
                }
            }
            j = j + 1;
            if j < cnt {
                ch = ch + nt;
            }
        }
        out
    }
}

/// The number of chunks of task `t`: those `chunk_of(t, j, nt)` below `nch`.
pub fn chunk_count(t: usize, nt: usize, nch: usize) -> (cnt: usize)
    requires 1 <= nt <= MAX_WORKERS, t < nt,
    ensures chunks_ok(t as int, nt as int, nch as int, cnt as int),
{
    let mut cnt: usize = 0;
    let mut ch: usize = t;
    while ch < nch
        invariant
            1 <= nt <= MAX_WORKERS, ch == chunk_of(t as int, cnt as int, nt as int), cnt <= ch,
            forall|j: int| 0 <= j < cnt ==> #[trigger] chunk_of(t as int, j, nt as int) < nch,
        decreases nch + nt - ch,
    {
        proof {
            assert(chunk_of(t as int, cnt + 1, nt as int) == ch + nt) by (nonlinear_arith)
                requires ch == chunk_of(t as int, cnt as int, nt as int);
        }
        if ch > usize::MAX - nt {
            // unreachable for nch <= usize::MAX - 64; keeps the count exact otherwise
            proof {
                assert forall|j: int| cnt + 1 <= j implies #[trigger] chunk_of(t as int, j, nt as int) >= nch by {
                    assert(chunk_of(t as int, j, nt as int) >= chunk_of(t as int, cnt + 1, nt as int)) by (nonlinear_arith)
                        requires cnt + 1 <= j, 1 <= nt;
                }
            }
            cnt = cnt + 1;
            proof {
                assert forall|j: int| 0 <= j implies (j < cnt <==> #[trigger] chunk_of(t as int, j, nt as int) < nch) by {
                    if j < cnt - 1 { assert(chunk_of(t as int, j, nt as int) < nch); }
                }
            }
            return cnt;
        }
        cnt = cnt + 1;
        ch = ch + nt;
    }
    proof {
        assert forall|j: int| 0 <= j implies (j < cnt <==> #[trigger] chunk_of(t as int, j, nt as int) < nch) by {
            if j >= cnt {
                assert(chunk_of(t as int, j, nt as int) >= chunk_of(t as int, cnt as int, nt as int)) by (nonlinear_arith)
                    requires cnt <= j, 1 <= nt;
            }
        }
    }
    cnt
}

/// The counts of the chunks of `nt` tasks (task `u` has `cnts[u]` chunks), merged in chunk order: chunk
/// `j * nt + u` is the `j`-th chunk of task `u`.
pub fn merge_chunks(outs: &Vec<Vec<Counts>>, nt: usize, nch: usize, n: usize, Ghost(cnts): Ghost<Seq<int>>,
    Ghost(sv): Ghost<StoresView>, Ghost(q): Ghost<Probe>, Ghost(exact): Ghost<bool>) -> (total: Counts)
    requires
        1 <= nt <= MAX_TASKS, 1 <= nch, n as int == n_l(sv), outs@.len() == nt, cnts.len() == nt,
        forall|u: int| 0 <= u < nt ==> #[trigger] task_out(outs@[u]@, cnts[u], u, nt as int, nch as int, sv, q, exact),
    ensures
        acc_ok2(total, sv, q, 0, n as int),
        exact ==> total.miss == 0,
{
    let ghost outs0 = outs@;
    let mut total = Counts { n0: 0, h0: 0, n1: 0, h1: 0, miss: 0 };
    proof {
        lemma_acc_empty(sv, q);
        lemma_split(n as int, nch as int, 0);
    }
    let mut ch: usize = 0;
    let mut j: usize = 0;
    while ch < nch
        invariant
            n as int == n_l(sv), 1 <= nt <= MAX_TASKS, 1 <= nch, outs@ == outs0, outs0.len() == nt, cnts.len() == nt,
            forall|u: int| 0 <= u < nt ==> #[trigger] task_out(outs0[u]@, cnts[u], u, nt as int, nch as int, sv, q, exact),
            ch <= nch, ch < nch ==> ch == j * nt, j <= ch,
            acc_ok2(total, sv, q, 0, split_at(n as int, nch as int, ch as int)),
            exact ==> total.miss == 0,
        decreases nch - ch,
    {
        let ghost ch0 = ch;
        let mut t: usize = 0;
        while t < nt && ch < nch
            invariant
                n as int == n_l(sv), 1 <= nt <= MAX_TASKS, 1 <= nch, outs@ == outs0, outs0.len() == nt, cnts.len() == nt,
                forall|u: int| 0 <= u < nt ==> #[trigger] task_out(outs0[u]@, cnts[u], u, nt as int, nch as int, sv, q, exact),
                t <= nt, ch <= nch, ch == j * nt + t, ch == ch0 + t, ch0 < nch, ch0 == j * nt,
                acc_ok2(total, sv, q, 0, split_at(n as int, nch as int, ch as int)),
                exact ==> total.miss == 0,
            decreases nt - t,
        {
            proof {
                lemma_split(n as int, nch as int, ch as int);
                assert(chunk_of(t as int, j as int, nt as int) == ch) by (nonlinear_arith)
                    requires ch == j * nt + t;
                assert(task_out(outs0[t as int]@, cnts[t as int], t as int, nt as int, nch as int, sv, q, exact));
                assert(chunks_ok(t as int, nt as int, nch as int, cnts[t as int]));
                assert(j < cnts[t as int]);
                assert(chunk_counts(outs0[t as int]@[j as int], sv, q, exact, nch as int, chunk_of(t as int, j as int, nt as int)));
            }
            let o = outs[t][j];
            merge(&mut total, &o, Ghost(sv), Ghost(q), Ghost(split_at(n as int, nch as int, ch as int)),
                Ghost(split_at(n as int, nch as int, ch + 1)));
            ch = ch + 1;
            t = t + 1;
        }
        proof {
            if ch < nch {
                assert(t == nt);
                assert(ch == (j + 1) * nt) by (nonlinear_arith) requires ch == j * nt + nt;
                assert(j + 1 <= ch) by (nonlinear_arith) requires ch == (j + 1) * nt, nt >= 1, j >= 0;
            }
        }
        if ch < nch {
            j = j + 1;
        }
    }
    proof {
        lemma_split(n as int, nch as int, (nch - 1) as int);
    }
    total
}

/// The counts of all lineitem rows with the lookup `look`, with at most `workers` threads.
fn scan_all(c: &Cols, q: &Probe, look: &Look, workers: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>)
    -> (r: Result<Counts, WorkerFailure>)
    requires cols_ok(*c, sv), probe_ok(*q), look_ok(look, sv), 1 <= workers <= MAX_WORKERS,
    ensures
        r matches Ok(acc) ==> acc_ok2(acc, sv, *q, 0, c.nl as int) && (look_exact(look) ==> acc.miss == 0),
{
    let n = c.nl;
    if workers == 1 {
        let mut bf = new_bufs();
        return Ok(scan_range(c, q, look, 0, n, &mut bf, Ghost(sv)));
    }
    let nt = if workers > MAX_TASKS { MAX_TASKS } else { workers };
    let nch = n / CHUNK_ROWS + 1;
    let ghost hash = look_exact(look);
    let mut tasks: Vec<ScanTask> = Vec::new();
    let mut k: usize = 0;
    while k < nt
        invariant
            cols_ok(*c, sv), probe_ok(*q), look_ok(look, sv), n == c.nl, hash == look_exact(look),
            1 <= nt <= MAX_TASKS, k <= nt, tasks@.len() == k, 1 <= nch,
            forall|u: int| 0 <= u < k ==> (#[trigger] tasks@[u]).pre() && tasks@[u].sv@ == sv && tasks@[u].q == *q
                && tasks@[u].t == u && tasks@[u].nt == nt && tasks@[u].nch == nch && look_exact(&tasks@[u].look) == hash,
        decreases nt - k,
    {
        let cnt = chunk_count(k, nt, nch);
        let lk = look_clone(look);
        tasks.push(ScanTask { c: *c, q: *q, look: lk, t: k, nt, nch, cnt, sv: Ghost(sv) });
        k = k + 1;
    }
    let ghost tasks0 = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    let ghost outs0 = outs@;
    proof {
        assert forall|u: int| 0 <= u < nt implies #[trigger] task_out(outs0[u]@, tasks0[u].cnt as int, u, nt as int,
            nch as int, sv, *q, hash) by {
            assert(tasks0[u].post(outs0[u]));
        }
    }
    let ghost cnts = Seq::new(nt as nat, |u: int| tasks0[u].cnt as int);
    Ok(merge_chunks(&outs, nt, nch, n, Ghost(cnts), Ghost(sv), Ghost(*q), Ghost(hash)))
}

/// Lineitem rows sampled to estimate the qualifying rows.
pub const SAMPLE_ROWS: usize = 4096;

/// An estimate of the qualifying lineitem rows: the qualifying share of `SAMPLE_ROWS` evenly spaced rows.
fn estimate_quals(c: &Cols, q: &Probe, Ghost(sv): Ghost<StoresView>) -> (m: usize)
    requires cols_ok(*c, sv), probe_ok(*q),
{
    let n = c.nl;
    if n == 0 {
        return 0;
    }
    let ns = if n < SAMPLE_ROWS { n } else { SAMPLE_ROWS };
    let mut hits: usize = 0;
    let mut j: usize = 0;
    while j < ns
        invariant cols_ok(*c, sv), probe_ok(*q), n == c.nl, 1 <= ns <= n, j <= ns, hits <= j,
        decreases ns - j,
    {
        proof { lemma_split(n as int, ns as int, j as int); }
        let i = j * (n / ns) + if j < n % ns { j } else { n % ns };
        let r = c.rcpt[i];
        let cm = c.cmt[i];
        let sh = c.ship[i];
        if r >= q.dlo && r < q.dhi && cm < r && sh < cm {
            proof {
                assert(0 <= lmode(sv).offsets[i as int] <= lmode(sv).offsets[i + 1] <= lmode(sv).bytes.len());
            }
            let a = c.moff[i];
            let b = c.moff[i + 1];
            let au = a as usize;
            let l = (b - a) as usize;
            if mode_is(c, au, l, q.p1, q.p1len, Ghost(i as int), Ghost(sv))
                || (q.two && mode_is(c, au, l, q.p2, q.p2len, Ghost(i as int), Ghost(sv))) {
                hits = hits + 1;
            }
        }
        j = j + 1;
    }
    // hits / ns of the n rows (n / ns >= 1 rows per sample)
    let per = n / ns;
    if hits == 0 {
        0
    } else if per > usize::MAX / (hits + 1) {
        usize::MAX
    } else {
        proof {
            assert((hits + 1) * per <= usize::MAX) by (nonlinear_arith) requires per <= usize::MAX as int / (hits + 1), hits + 1 >= 1;
        }
        (hits + 1) * per
    }
}

/// Orders rows on which the model is tested.
pub const MODEL_TESTS: usize = 1024;

/// Rows of the join path (a second lineitem pass, an orders pass, an index build) that cost about as much as one
/// lookup of the model path (the orders key, offset and priority of a key: about three cache misses); the model
/// path builds no structure beyond each task's scratch buffers, so it also keeps its speed with many threads.
pub const LOOKUP_COST_ROWS: usize = 16;

/// The counts of all lineitem rows, with at most `workers` threads.
pub fn count_all(c: Cols, q: Probe, workers: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>)
    -> (r: Result<Counts, WorkerFailure>)
    requires cols_ok(c, sv), probe_ok(q), 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(acc) ==> acc_ok(acc, sv, q, 0, c.nl as int),
{
    let m_est = estimate_quals(&c, &q, Ghost(sv));
    // 1. the model path: the model finds the tested keys, and the lookups of the qualifying rows cost less than the
    //    join path's extra reads of both tables
    let rows = c.nl / 2 + c.no / 2;
    if m_est <= rows / LOOKUP_COST_ROWS * 2 && c.no > 0 {
        let mut model = build_model(c.okey, c.no);
        let tests = if c.no < MODEL_TESTS { c.no } else { MODEL_TESTS };
        let (misses, err) = model_test(&model, c.okey, c.no, tests);
        // the first search window: twice the largest tested error, a power of two minus one, at least 7
        let mut win: usize = 7;
        let mut k: usize = 0;
        while k < 30 && win < err
            invariant 7 <= win <= 0x2000_0000,
            decreases 30 - k,
        {
            if win < 0x1000_0000 {
                win = win * 2 + 1;
            }
            k = k + 1;
        }
        model.win = win * 2 + 1;
        if misses * 64 <= tests {
            let look = Look::Model(Arc::new(model));
            let acc = match scan_all(&c, &q, &look, workers, dispatch, Ghost(sv)) {
                Ok(a) => a,
                Err(e) => { return Err(e); },
            };
            if acc.miss == 0 {
                return Ok(acc);
            }
        }
    }
    // 2. the join path
    count_join(c, q, workers, m_est, dispatch, Ghost(sv))
}

} // verus!
