//! Residual subquery conjuncts of a join step checked in batch. When a step of a FROM block (`from_block::index_step`)
//! joins the last input, every pair it finds is a full tuple, and the residual conjuncts planned as lazy EXISTS /
//! NOT EXISTS scans with a typed form (`subquery_conjunct_plans::SubEntry::IxSemi`, `batched_subquery_conjuncts::typed_job`) can be answered for all pairs
//! at once on worker tasks instead of tuple by tuple on the calling thread. `par_finish_rows` lists the pairs as a
//! tuple list (`pair_rowset`), answers every such residual in one pass over the pairs (`MultiTask`: per pair, each
//! job walks the pair's key bucket of the inner key index while it is in cache; `batch_mask`), then checks the
//! other residuals tuple by tuple on the pairs that passed (`finish_masked`, the outcome of `from_block::finish_rows`).
//! Otherwise it is `from_block::finish_rows`.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::exec::ast::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::joins::from_block::{
    ext, JKey, step_ok, rpairs_exact, list_exact, ltup, good, lemma_good_shaped, cand_ok, lemma_cand_lt, resid_ok,
    in_prefix, pairs_exact, scratch_ok, keys_true, shaped, lemma_shaped_ok, fill_scratch, all_true_at,
    lemma_extend_good, pairs_sound, listed, lemma_restrict_good, lemma_good_keys, lemma_good_conj, finish_rows
};
use crate::agent::joins::from_block::resid_true;
use crate::agent::subqueries::batched::batched_subquery_conjuncts::{all_full, SemiJob, job_wf, job_has, semi_has_at, typed_job, job_answers, touch_outer, touch_bucket};
use crate::gendb_entry::parallel::{fork_join, WorkerTask};
use crate::gendb_entry::work::put;
use std::sync::Arc;
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS};
use crate::agent::filters::scan_kernels::null_ids;
use crate::agent::subqueries::batched::batched_scalar_comparisons::marked_true;
use crate::agent::relations::tuple_lists::single_tuple;
use crate::agent::planning::subquery_conjunct_plans::{SubEntry, Subs, in_set_ok, key_val, sub_entry_ok, subs_ok};

verus! {

/// Pairs below this count are checked tuple by tuple.
pub const BATCH_MIN: usize = 4096;

/// Tuples whose memory loads a semi-join task issues together (`MultiTask`).
pub const TOUCH_GROUP: usize = 16;

/// An arbitrary value of the summed loads of a group (see `MultiTask::run`).
pub const TOUCH_MAGIC: u64 = 0x9e37_79b9_7f4a_7c15;

pub open spec fn all_joined(jset: Seq<bool>, y: int) -> bool {
    forall|k: int| 0 <= k < jset.len() ==> #[trigger] jset[k] || k == y
}

fn all_joined_exec(jset: &Vec<bool>, y: usize) -> (r: bool)
    ensures r == all_joined(jset@, y as int),
{
    let n = jset.len();
    let mut k: usize = 0;
    while k < n
        invariant
            n == jset@.len(),
            k <= n,
            forall|k2: int| 0 <= k2 < k ==> #[trigger] jset@[k2] || k2 == y,
        decreases n - k,
    {
        if !jset[k] && k != y {
            return false;
        }
        k = k + 1;
    }
    true
}

pub open spec fn pcol(ids: Seq<Vec<u32>>, jset: Seq<bool>, y: int, s: Seq<usize>, w: Seq<u32>, k: int) -> Seq<u32> {
    Seq::new(s.len(), |q: int| ext(ids, jset, y, s, w, q)[k])
}

fn pair_rowset(jset: &Vec<bool>, ids: &Vec<Vec<u32>>, cnt: usize, y: usize, s: &Vec<usize>, w: &Vec<u32>) -> (rs: RowSet)
    requires
        ids@.len() == jset@.len(),
        y < jset@.len(),
        all_joined(jset@, y as int),
        forall|k: int| 0 <= k < ids@.len() && jset@[k] ==> (#[trigger] ids@[k])@.len() == cnt,
        s@.len() == w@.len(),
        forall|q: int| 0 <= q < s@.len() ==> (#[trigger] s@[q]) < cnt,
    ensures
        rs.n == s@.len(),
        rs.ids@.len() == jset@.len(),
        forall|k: int| 0 <= k < jset@.len() ==> (#[trigger] rs.ids@[k])@.len() == rs.n,
        forall|q: int| 0 <= q < rs.n ==> #[trigger] src_tuple(&rs, q) == ext(ids@, jset@, y as int, s@, w@, q),
{
    let n = jset.len();
    let len = s.len();
    let mut out: Vec<Vec<u32>> = Vec::with_capacity(n);
    let mut k: usize = 0;
    while k < n
        invariant
            n == jset@.len(),
            len == s@.len(),
            ids@.len() == n,
            y < n,
            all_joined(jset@, y as int),
            forall|k: int| 0 <= k < ids@.len() && jset@[k] ==> (#[trigger] ids@[k])@.len() == cnt,
            s@.len() == w@.len(),
            forall|q: int| 0 <= q < s@.len() ==> (#[trigger] s@[q]) < cnt,
            k <= n,
            out@.len() == k,
            forall|k2: int| 0 <= k2 < k ==> (#[trigger] out@[k2])@ == pcol(ids@, jset@, y as int, s@, w@, k2),
        decreases n - k,
    {
        let mut v: Vec<u32> = Vec::with_capacity(len);
        let ghost pc = pcol(ids@, jset@, y as int, s@, w@, k as int);
        if k == y {
            let mut q: usize = 0;
            while q < len
                invariant
                    len == s@.len(),
                    s@.len() == w@.len(),
                    k == y,
                    y < n,
                    n == jset@.len(),
                    pc == pcol(ids@, jset@, y as int, s@, w@, k as int),
                    q <= len,
                    v@ == pc.subrange(0, q as int),
                decreases len - q,
            {
                proof {
                    assert(ext(ids@, jset@, y as int, s@, w@, q as int)[k as int] == w@[q as int]);
                }
                v.push(w[q]);
                proof { assert(v@ =~= pc.subrange(0, q as int + 1)); }
                q = q + 1;
            }
        } else {
            proof { assert(jset@[k as int]); }
            let col = &ids[k];
            let mut q: usize = 0;
            while q < len
                invariant
                    len == s@.len(),
                    s@.len() == w@.len(),
                    k != y,
                    k < n,
                    n == jset@.len(),
                    ids@.len() == n,
                    jset@[k as int],
                    col@ == ids@[k as int]@,
                    col@.len() == cnt,
                    forall|q: int| 0 <= q < s@.len() ==> (#[trigger] s@[q]) < cnt,
                    pc == pcol(ids@, jset@, y as int, s@, w@, k as int),
                    q <= len,
                    v@ == pc.subrange(0, q as int),
                decreases len - q,
            {
                let r = s[q];
                proof {
                    assert(r < cnt);
                    assert(ext(ids@, jset@, y as int, s@, w@, q as int)[k as int] == ids@[k as int]@[r as int]);
                }
                v.push(col[r]);
                proof { assert(v@ =~= pc.subrange(0, q as int + 1)); }
                q = q + 1;
            }
        }
        proof { assert(v@ =~= pc); }
        out.push(v);
        k = k + 1;
    }
    let rs = RowSet { n: len, ids: out };
    proof {
        assert forall|q: int| 0 <= q < rs.n implies #[trigger] src_tuple(&rs, q) == ext(ids@, jset@, y as int, s@, w@, q) by {
            let t = ext(ids@, jset@, y as int, s@, w@, q);
            assert forall|k2: int| 0 <= k2 < n implies #[trigger] src_tuple(&rs, q)[k2] == t[k2] by {
                assert(out@[k2]@ == pcol(ids@, jset@, y as int, s@, w@, k2));
            }
            assert(src_tuple(&rs, q) =~= t);
        }
    }
    rs
}

/// Some residual has a typed lazy EXISTS plan.
pub fn has_typed_semi<'a>(subs: &Subs<'a>, resid: &Vec<usize>) -> (r: bool)
{
    let nr = resid.len();
    let mut x: usize = 0;
    while x < nr
        invariant nr == resid@.len(), x <= nr,
        decreases nr - x,
    {
        let j = resid[x];
        if j < subs.entries.len() {
            match &subs.entries[j] {
                SubEntry::IxSemi { sc, .. } => {
                    if sc.ty.is_some() {
                        return true;
                    }
                },
                _ => {},
            }
        }
        x = x + 1;
    }
    false
}

// ------------------------------------------------------------------------------------------- several jobs per pass

pub open spec fn job_ok(job: SemiJob, cols: Seq<Vec<u32>>, i: int) -> bool {
    job_has(job, cols, i) != job.neg
}

pub open spec fn jobs_ok(jobs: Seq<SemiJob>, cols: Seq<Vec<Vec<u32>>>, i: int) -> bool {
    forall|q: int| 0 <= q < jobs.len() ==> #[trigger] job_ok(jobs[q], cols[q]@, i)
}

/// Every job is well formed over its columns (`cols[q]`, inner table `ts[q]`, key column `kcs[q]`) and `n` tuples.
pub open spec fn jobs_wf(db: Database, jobs: Seq<SemiJob>, cols: Seq<Vec<Vec<u32>>>, ts: Seq<int>, kcs: Seq<int>, n: nat) -> bool {
    &&& cols.len() == jobs.len()
    &&& ts.len() == jobs.len()
    &&& kcs.len() == jobs.len()
    &&& forall|q: int| 0 <= q < jobs.len() ==> job_wf(db, #[trigger] jobs[q], ts[q], kcs[q], cols[q]@, n)
}

/// Loads of the tuples `i .. lim` for every job: their outer values first, then the first row of their buckets
/// (`touch_outer`, `touch_bucket`), summed (no meaning): the loads of the group overlap.
pub fn touch_group(jr: &Vec<SemiJob>, cr: &Vec<Vec<Vec<u32>>>, i: usize, lim: usize, db: Ghost<Database>,
    ts: Ghost<Seq<int>>, kcs: Ghost<Seq<int>>, Ghost(n): Ghost<nat>) -> (r: u64)
    requires
        jobs_wf(db@, jr@, cr@, ts@, kcs@, n),
        i <= lim <= n,
    no_unwind
{
    let nj = jr.len();
    let mut tch: u64 = 0;
    let mut q: usize = 0;
    while q < nj
        invariant
            jobs_wf(db@, jr@, cr@, ts@, kcs@, n),
            nj == jr@.len(),
            i <= lim <= n,
            q <= nj,
        decreases nj - q,
    {
        proof {
            assert(job_wf(db@, jr@[q as int], ts@[q as int], kcs@[q as int], cr@[q as int]@, n));
        }
        let mut g = i;
        while g < lim
            invariant
                jobs_wf(db@, jr@, cr@, ts@, kcs@, n),
                job_wf(db@, jr@[q as int], ts@[q as int], kcs@[q as int], cr@[q as int]@, n),
                nj == jr@.len(),
                q < nj,
                i <= g <= lim,
                lim <= n,
            decreases lim - g,
        {
            tch = tch.wrapping_add(touch_outer(&jr[q], &cr[q], g, db, Ghost(ts@[q as int]), Ghost(kcs@[q as int]), Ghost(n)));
            g = g + 1;
        }
        let mut g = i;
        while g < lim
            invariant
                jobs_wf(db@, jr@, cr@, ts@, kcs@, n),
                job_wf(db@, jr@[q as int], ts@[q as int], kcs@[q as int], cr@[q as int]@, n),
                nj == jr@.len(),
                q < nj,
                i <= g <= lim,
                lim <= n,
            decreases lim - g,
        {
            tch = tch.wrapping_add(touch_bucket(&jr[q], &cr[q], g, db, Ghost(ts@[q as int]), Ghost(kcs@[q as int]), Ghost(n)));
            g = g + 1;
        }
        q = q + 1;
    }
    tch
}

/// Whether every job says its conjunct is `True` on tuple `i` (the jobs in order, stopping at the first `False`).
pub fn jobs_at(jr: &Vec<SemiJob>, cr: &Vec<Vec<Vec<u32>>>, i: usize, db: Ghost<Database>, ts: Ghost<Seq<int>>,
    kcs: Ghost<Seq<int>>, Ghost(n): Ghost<nat>) -> (b: bool)
    requires
        jobs_wf(db@, jr@, cr@, ts@, kcs@, n),
        i < n,
    ensures
        b == jobs_ok(jr@, cr@, i as int),
    no_unwind
{
    let nj = jr.len();
    let mut b = true;
    let mut q: usize = 0;
    while q < nj && b
        invariant
            jobs_wf(db@, jr@, cr@, ts@, kcs@, n),
            nj == jr@.len(),
            i < n,
            q <= nj,
            b ==> forall|q2: int| 0 <= q2 < q ==> #[trigger] job_ok(jr@[q2], cr@[q2]@, i as int),
            !b ==> !jobs_ok(jr@, cr@, i as int),
        decreases nj - q + (if b { 1int } else { 0int }),
    {
        proof {
            assert(job_wf(db@, jr@[q as int], ts@[q as int], kcs@[q as int], cr@[q as int]@, n));
        }
        let h = semi_has_at(&jr[q], &cr[q], i, db, Ghost(ts@[q as int]), Ghost(kcs@[q as int]), Ghost(n));
        if h == jr[q].neg {
            proof {
                assert(!job_ok(jr@[q as int], cr@[q as int]@, i as int));
            }
            b = false;
        } else {
            q = q + 1;
        }
    }
    b
}

/// The tuples `lo .. hi` of several semi-join jobs, every job checked on a tuple before the next tuple (one pass:
/// a tuple's inner bucket is read once from memory for all jobs).
pub struct MultiTask {
    pub jobs: Arc<Vec<SemiJob>>,
    pub cols: Arc<Vec<Vec<Vec<u32>>>>,
    pub lo: usize,
    pub hi: usize,
    pub n: usize,
    pub out: Vec<bool>,
    pub db: Ghost<Database>,
    pub ts: Ghost<Seq<int>>,
    pub kcs: Ghost<Seq<int>>,
}

impl WorkerTask for MultiTask {
    type Output = Vec<bool>;

    open spec fn pre(&self) -> bool {
        &&& jobs_wf(self.db@, (*self.jobs)@, (*self.cols)@, self.ts@, self.kcs@, self.n as nat)
        &&& self.lo <= self.hi <= self.n
        &&& self.out@.len() == self.hi - self.lo
    }

    open spec fn post(&self, o: Vec<bool>) -> bool {
        &&& o@.len() == self.hi - self.lo
        &&& forall|i: int| self.lo <= i < self.hi ==> #[trigger] o@[i - self.lo] == jobs_ok((*self.jobs)@, (*self.cols)@, i)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (o: Vec<bool>) {
        let MultiTask { jobs, cols, lo, hi, n, out, db, ts, kcs } = self;
        let mut out = out;
        let jr: &Vec<SemiJob> = &*jobs;
        let cr: &Vec<Vec<Vec<u32>>> = &*cols;
        let nj = jr.len();
        let mut i = lo;
        // Tuples are taken in groups of `gs`: the outer values of the whole group are loaded first, then the first
        // bucket row of every tuple of the group, so their memory loads overlap (`touch_outer`, `touch_bucket`).
        let mut gend = lo;
        let mut gs: usize = TOUCH_GROUP;
        while i < hi
            invariant
                jobs_wf(db@, jr@, cr@, ts@, kcs@, n as nat),
                nj == jr@.len(),
                lo <= i <= hi <= n,
                out@.len() == hi - lo,
                forall|y: int| lo <= y < i ==> #[trigger] out@[y - lo] == jobs_ok(jr@, cr@, y),
                1 <= gs,
            decreases hi - i,
        {
            if i >= gend {
                let lim = if hi - i > gs { i + gs } else { hi };
                let tch = touch_group(jr, cr, i, lim, db, ts, kcs, Ghost(n as nat));
                // The group size does not change any answer; it depends on the loaded values so that the loads stay.
                gs = if tch == TOUCH_MAGIC { TOUCH_GROUP - 1 } else { TOUCH_GROUP };
                gend = lim;
            }
            let b = jobs_at(jr, cr, i, db, ts, kcs, Ghost(n as nat));
            let ghost before = out@;
            put(&mut out, i - lo, b);
            proof {
                assert forall|y: int| lo <= y < i + 1 implies #[trigger] out@[y - lo] == jobs_ok(jr@, cr@, y) by {
                    if y < i {
                        assert(out@[y - lo] == before[y - lo]);
                    }
                }
            }
            i = i + 1;
        }
        out
    }
}

/// The answers of several semi-join jobs (all jobs `True`) for every tuple, on up to `workers` tasks.
pub fn run_multi(jobs: Vec<SemiJob>, cols: Vec<Vec<Vec<u32>>>, n: usize, workers: usize, dispatch: &mut Dispatch,
    Ghost(db): Ghost<Database>, Ghost(ts): Ghost<Seq<int>>, Ghost(kcs): Ghost<Seq<int>>) -> (r: Option<Vec<bool>>)
    requires
        jobs_wf(db, jobs@, cols@, ts, kcs, n as nat),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(keep) ==> keep@.len() == n && forall|i: int| 0 <= i < n ==>
            #[trigger] keep@[i] == jobs_ok(jobs@, cols@, i),
{
    let ghost jg = jobs@;
    let ghost cg = cols@;
    let chunk: usize = 16384;
    let mut nt: usize = n / chunk;
    if nt > workers {
        nt = workers;
    }
    if nt < 1 {
        nt = 1;
    }
    let size = n / nt;
    proof {
        assert(size * nt <= n) by (nonlinear_arith) requires size == n / nt, nt >= 1, n >= 0;
    }
    let ja = Arc::new(jobs);
    let ca = Arc::new(cols);
    let mut tasks: Vec<MultiTask> = Vec::with_capacity(nt);
    let mut i: usize = 0;
    while i < nt
        invariant
            i <= nt,
            1 <= nt <= MAX_WORKERS,
            size * nt <= n,
            (*ja)@ == jg,
            (*ca)@ == cg,
            jobs_wf(db, jg, cg, ts, kcs, n as nat),
            tasks@.len() == i,
            forall|y: int| 0 <= y < i ==> {
                &&& (#[trigger] tasks@[y]).pre()
                &&& (*tasks@[y].jobs)@ == jg
                &&& (*tasks@[y].cols)@ == cg
                &&& tasks@[y].lo == y * size
                &&& tasks@[y].hi == if y + 1 == nt { n as int } else { (y + 1) * size }
            },
        decreases nt - i,
    {
        proof {
            assert(i * size <= n) by (nonlinear_arith) requires i < nt, size * nt <= n, size >= 0;
            assert((i + 1) * size == i * size + size) by (nonlinear_arith);
            if i + 1 < nt {
                assert((i + 1) * size <= n) by (nonlinear_arith) requires i + 1 < nt, size * nt <= n, size >= 0;
            }
        }
        let lo = i * size;
        let hi = if i + 1 == nt { n } else { lo + size };
        let out: Vec<bool> = vec![false; hi - lo];
        let task = MultiTask { jobs: ja.clone(), cols: ca.clone(), lo, hi, n, out, db: Ghost(db), ts: Ghost(ts), kcs: Ghost(kcs) };
        proof {
            assert(task.pre());
        }
        tasks.push(task);
        i = i + 1;
    }
    let ghost tg = tasks@;
    let outs: Vec<Vec<bool>> = if nt == 1 {
        let mut tasks = tasks;
        let task = tasks.pop().unwrap();
        proof { assert(task == tg[0]); }
        let o = task.run();
        let mut v: Vec<Vec<bool>> = Vec::with_capacity(1);
        v.push(o);
        v
    } else {
        match fork_join(dispatch, tasks) {
            Ok(v) => v,
            Err(_) => { return None; },
        }
    };
    proof {
        assert(outs@.len() == nt);
        assert forall|y: int| 0 <= y < nt implies #[trigger] tg[y].post(outs@[y]) by {}
    }
    let mut keep: Vec<bool> = Vec::with_capacity(n);
    let mut y: usize = 0;
    while y < nt
        invariant
            1 <= nt <= MAX_WORKERS,
            size * nt <= n,
            outs@.len() == nt,
            tg.len() == nt,
            y <= nt,
            y < nt ==> keep@.len() == y * size,
            y == nt ==> keep@.len() == n,
            forall|z: int| 0 <= z < nt ==> {
                &&& #[trigger] tg[z].post(outs@[z])
                &&& (*tg[z].jobs)@ == jg
                &&& (*tg[z].cols)@ == cg
                &&& tg[z].lo == z * size
                &&& tg[z].hi == if z + 1 == nt { n as int } else { (z + 1) * size }
            },
            forall|i2: int| 0 <= i2 < keep@.len() ==> #[trigger] keep@[i2] == jobs_ok(jg, cg, i2),
        decreases nt - y,
    {
        let o = &outs[y];
        proof {
            assert(tg[y as int].post(outs@[y as int]));
            assert((y + 1) * size == y * size + size) by (nonlinear_arith);
            if y + 1 < nt {
                assert((y + 1) * size <= n) by (nonlinear_arith) requires y + 1 < nt, size * nt <= n, size >= 0;
            }
        }
        let m = o.len();
        let ghost k0 = keep@.len();
        let mut z: usize = 0;
        while z < m
            invariant
                m == o@.len(),
                z <= m,
                keep@.len() == k0 + z,
                k0 == y * size,
                tg[y as int].post(*o),
                tg[y as int].lo == k0,
                (*tg[y as int].jobs)@ == jg,
                (*tg[y as int].cols)@ == cg,
                forall|i2: int| 0 <= i2 < keep@.len() ==> #[trigger] keep@[i2] == jobs_ok(jg, cg, i2),
            decreases m - z,
        {
            let b = o[z];
            proof {
                let lo = tg[y as int].lo as int;
                assert(o@[(k0 + z) - lo] == jobs_ok(jg, cg, k0 + z));
            }
            keep.push(b);
            z = z + 1;
        }
        proof {
            if y + 1 < nt {
                assert(keep@.len() == (y + 1) * size);
            } else {
                assert(keep@.len() == n);
            }
        }
        y = y + 1;
    }
    proof {
        assert(keep@.len() == n);
    }
    Some(keep)
}

// ------------------------------------------------------------------------------------------- the batch answers

/// The batch answers of the typed lazy EXISTS residuals on the pairs (`pl[x]`: residual `x` answered in batch;
/// `pm[q]`: every answered residual is `True` on pair `q`), all of them in one pass over the pairs. `None`: no
/// residual answered (or a failed worker task).
fn batch_mask<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, Ghost(db): Ghost<Database>, Ghost(ms): Ghost<Seq<Seq<bool>>>,
    jset: &Vec<bool>, ids: &Vec<Vec<u32>>, cnt: usize, y: usize, Ghost(cy): Ghost<Seq<u32>>, resid: &Vec<usize>, Ghost(ks): Ghost<Seq<JKey>>,
    s: &Vec<usize>, w: &Vec<u32>, workers: usize, dispatch: &mut Dispatch) -> (r: Option<(Vec<bool>, Vec<bool>)>)
    requires
        1 <= workers <= MAX_WORKERS,
        subs_ok(db, env, conjs@, subs),
        step_ok(db, env, conj_views(conjs@), ms, jset@, ids@, cnt as nat, y as int, cy, ks, resid@),
        rpairs_exact(db, env, conj_views(conjs@), ms, jset@, ids@, cnt as nat, y as int, ks, s@, w@),
        all_joined(jset@, y as int),
    ensures
        r matches Some((pm, pl)) ==> {
            &&& pm@.len() == s@.len()
            &&& pl@.len() == resid@.len()
            &&& forall|q: int| 0 <= q < s@.len() ==> #[trigger] pm@[q]
                    == marked_true(db, env, conj_views(conjs@), resid@, pl@, ext(ids@, jset@, y as int, s@, w@, q))
        },
{
    let ghost pv = conj_views(conjs@);
    let len = s.len();
    let nr = resid.len();
    proof {
        assert(list_exact(db, env, pv, ms, jset@, ids@, cnt as nat));
    }
    let rs = pair_rowset(jset, ids, cnt, y, s, w);
    proof {
        // Every pair is a full tuple.
        assert forall|q: int| 0 <= q < rs.n implies #[trigger] full_tuple(db, env.inputs@, src_tuple(&rs, q)) by {
            let t = ltup(ids@, jset@, s@[q] as int);
            let t2 = ext(ids@, jset@, y as int, s@, w@, q);
            assert(s@[q] < cnt);
            assert(good(db, env, pv, ms, jset@, t));
            lemma_good_shaped(db, env, pv, ms, jset@, t);
            assert(cand_ok(db, env, pv, ms, y as int, w@[q]));
            lemma_cand_lt(db, env, pv, ms, y as int, w@[q]);
            assert forall|k: int| 0 <= k < env.inputs@.len() implies #[trigger] t2[k] < input_len(db, &env.inputs@[k]) by {
                if k == y as int {
                    assert(t2[k] == w@[q]);
                } else {
                    assert(jset@[k]);
                    assert(t2[k] == t[k]);
                }
            }
        }
        assert forall|q: int| 0 <= q < rs.n implies tuple_ok(db, env.inputs@, #[trigger] src_tuple(&rs, q)) by {
            assert(full_tuple(db, env.inputs@, src_tuple(&rs, q)));
        }
        assert(rowset_wf(db, env.inputs@, &rs));
        assert(all_full(db, env.inputs@, &rs));
    }
    // The typed jobs of the residuals (`xs[q]`: the residual of job `q`).
    let mut jobs: Vec<SemiJob> = Vec::new();
    let mut colss: Vec<Vec<Vec<u32>>> = Vec::new();
    let ghost mut ts: Seq<int> = Seq::empty();
    let ghost mut kcs: Seq<int> = Seq::empty();
    let mut xs: Vec<usize> = Vec::new();
    let mut pl: Vec<bool> = Vec::with_capacity(nr);
    let mut x: usize = 0;
    while x < nr
        invariant
            env_ok(env, db),
            subs_ok(db, env, conjs@, subs),
            pv == conj_views(conjs@),
            resid_ok(ms, env.inputs@.len() as nat, jset@, y as int, ks, resid@),
            ms.len() == pv.len(),
            pv.len() == conjs@.len(),
            rowset_wf(db, env.inputs@, &rs),
            all_full(db, env.inputs@, &rs),
            nr == resid@.len(),
            x <= nr,
            pl@.len() == x,
            jobs_wf(db, jobs@, colss@, ts, kcs, rs.n as nat),
            xs@.len() == jobs@.len(),
            forall|q: int| 0 <= q < jobs@.len() ==> (#[trigger] xs@[q]) < x && pl@[xs@[q] as int]
                && job_answers(db, env, &rs, jobs@[q], colss@[q]@, pv[resid@[xs@[q] as int] as int]),
            forall|x2: int| 0 <= x2 < x && #[trigger] pl@[x2] ==> exists|q: int| 0 <= q < xs@.len() && #[trigger] xs@[q] == x2,
        decreases nr - x,
    {
        let j = resid[x];
        proof {
            assert(j < ms.len());
        }
        let typed = workers > 1 && match &subs.entries[j] {
            SubEntry::IxSemi { sc, .. } => sc.ty.is_some(),
            _ => false,
        };
        let tj = if typed { typed_job(env, conjs, subs, j, &rs, Ghost(db)) } else { None };
        let ghost pl0 = pl@;
        let ghost xs0 = xs@;
        let ghost j0 = jobs@;
        let ghost c0 = colss@;
        let ghost ts0 = ts;
        let ghost kcs0 = kcs;
        match tj {
            Some((job, cols, tg, kg)) => {
                proof {
                    assert(pv[j as int] == view_pred(*conjs@[j as int]));
                }
                jobs.push(job);
                colss.push(cols);
                xs.push(x);
                pl.push(true);
                proof {
                    ts = ts.push(tg@);
                    kcs = kcs.push(kg@);
                    assert forall|q: int| 0 <= q < jobs@.len() implies job_wf(db, #[trigger] jobs@[q], ts[q], kcs[q], colss@[q]@, rs.n as nat) by {
                        if q < j0.len() {
                            assert(jobs@[q] == j0[q] && ts[q] == ts0[q] && kcs[q] == kcs0[q] && colss@[q] == c0[q]);
                        }
                    }
                    assert forall|q: int| 0 <= q < jobs@.len() implies (#[trigger] xs@[q]) < x + 1 && pl@[xs@[q] as int]
                        && job_answers(db, env, &rs, jobs@[q], colss@[q]@, pv[resid@[xs@[q] as int] as int]) by {
                        if q < j0.len() {
                            assert(xs@[q] == xs0[q] && jobs@[q] == j0[q] && colss@[q] == c0[q]);
                            assert(pl@[xs0[q] as int] == pl0[xs0[q] as int]);
                        }
                    }
                    assert forall|x2: int| 0 <= x2 < x + 1 && #[trigger] pl@[x2] implies exists|q: int| 0 <= q < xs@.len() && #[trigger] xs@[q] == x2 by {
                        if x2 < x {
                            assert(pl0[x2]);
                            let q = choose|q: int| 0 <= q < xs0.len() && #[trigger] xs0[q] == x2;
                            assert(xs@[q] == x2);
                        } else {
                            assert(xs@[xs0.len() as int] == x2);
                        }
                    }
                }
            },
            None => {
                pl.push(false);
                proof {
                    assert forall|q: int| 0 <= q < jobs@.len() implies (#[trigger] xs@[q]) < x + 1 && pl@[xs@[q] as int]
                        && job_answers(db, env, &rs, jobs@[q], colss@[q]@, pv[resid@[xs@[q] as int] as int]) by {
                        assert(pl@[xs@[q] as int] == pl0[xs@[q] as int]);
                    }
                    assert forall|x2: int| 0 <= x2 < x + 1 && #[trigger] pl@[x2] implies exists|q: int| 0 <= q < xs@.len() && #[trigger] xs@[q] == x2 by {
                        assert(x2 < x);
                        assert(pl0[x2]);
                    }
                }
            },
        }
        x = x + 1;
    }
    let ghost jg = jobs@;
    let ghost cg = colss@;
    let nsemi = jobs.len();
    let pm: Vec<bool> = if nsemi == 0 {
        vec![true; rs.n]
    } else {
        run_multi(jobs, colss, rs.n, workers, dispatch, Ghost(db), Ghost(ts), Ghost(kcs))?
    };
    proof {
        assert forall|q: int| 0 <= q < len implies #[trigger] pm@[q]
            == marked_true(db, env, pv, resid@, pl@, ext(ids@, jset@, y as int, s@, w@, q)) by {
            let t2 = ext(ids@, jset@, y as int, s@, w@, q);
            assert(src_tuple(&rs, q) == t2);
            if nsemi == 0 {
                assert(pm@[q]);
                assert forall|x2: int| 0 <= x2 < pl@.len() && #[trigger] pl@[x2] implies conj_true(db, env, t2, pv[resid@[x2] as int]) by {
                    let q2 = choose|q2: int| 0 <= q2 < xs@.len() && #[trigger] xs@[q2] == x2;
                }
            } else if jobs_ok(jg, cg, q) {
                assert forall|x2: int| 0 <= x2 < pl@.len() && #[trigger] pl@[x2] implies conj_true(db, env, t2, pv[resid@[x2] as int]) by {
                    let q2 = choose|q2: int| 0 <= q2 < xs@.len() && #[trigger] xs@[q2] == x2;
                    assert(job_ok(jg[q2], cg[q2]@, q));
                    assert(job_answers(db, env, &rs, jg[q2], cg[q2]@, pv[resid@[xs@[q2] as int] as int]));
                    assert(job_has(jg[q2], cg[q2]@, q) != jg[q2].neg);
                }
            }
            if marked_true(db, env, pv, resid@, pl@, t2) {
                assert forall|q2: int| 0 <= q2 < jg.len() implies #[trigger] job_ok(jg[q2], cg[q2]@, q) by {
                    assert(pl@[xs@[q2] as int]);
                    assert(conj_true(db, env, t2, pv[resid@[xs@[q2] as int] as int]));
                    assert(job_answers(db, env, &rs, jg[q2], cg[q2]@, pv[resid@[xs@[q2] as int] as int]));
                    assert(job_has(jg[q2], cg[q2]@, q) != jg[q2].neg);
                }
            }
        }
    }
    // The comparisons with precomputed scalars, answered in batch too.
    proof {
        assert forall|q: int| 0 <= q < rs.n implies #[trigger] pm@[q]
            == crate::agent::subqueries::batched::batched_scalar_comparisons::marked_true(db, env, pv, resid@, pl@, src_tuple(&rs, q)) by {
            assert(src_tuple(&rs, q) == ext(ids@, jset@, y as int, s@, w@, q));
        }
        assert forall|x2: int| 0 <= x2 < resid@.len() implies (#[trigger] resid@[x2]) < conjs@.len() by {
            assert(resid@[x2] < ms.len());
        }
    }
    let (pm1, pl1) = if workers > 1 {
        crate::agent::subqueries::batched::batched_scalar_comparisons::agg_phase(env, conjs, subs, &rs, resid, pm, pl, workers, dispatch, Ghost(db))
    } else {
        (pm, pl)
    };
    // The IN conjuncts planned as integer sets, answered by membership kernels.
    let (pm2, pl2) = inset_phase(env, conjs, subs, &rs, resid, pm1, pl1, Ghost(db));
    if !crate::agent::subqueries::batched::batched_scalar_comparisons::any_true(&pl2) {
        return None;
    }
    proof {
        assert forall|q: int| 0 <= q < len implies #[trigger] pm2@[q]
            == marked_true(db, env, pv, resid@, pl2@, ext(ids@, jset@, y as int, s@, w@, q)) by {
            assert(src_tuple(&rs, q) == ext(ids@, jset@, y as int, s@, w@, q));
            assert(pm2@[q] == crate::agent::subqueries::batched::batched_scalar_comparisons::marked_true(db, env, pv, resid@, pl2@, src_tuple(&rs, q)));
        }
    }
    Some((pm2, pl2))
}


fn has_inset<'a>(subs: &Subs<'a>, l: &Vec<usize>) -> (r: bool)
{
    let n = l.len();
    let mut x: usize = 0;
    while x < n
        invariant n == l@.len(), x <= n,
        decreases n - x,
    {
        let j = l[x];
        if j < subs.entries.len() {
            match &subs.entries[j] {
                SubEntry::InSet { .. } => { return true; },
                _ => {},
            }
        }
        x = x + 1;
    }
    false
}

/// The membership kernel of an IN conjunct planned as an integer set whose key is a column of a base input, with that
/// input (`None` for another conjunct).
fn inset_kern<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, j: usize, Ghost(db): Ghost<Database>)
    -> (r: Option<(crate::agent::filters::scan_kernels::Kern, usize)>)
    requires
        env_ok(env, db),
        subs_ok(db, env, conjs@, subs),
        j < conjs@.len(),
    ensures
        r matches Some((kn, kk)) ==> {
            &&& kk < env.inputs@.len()
            &&& crate::agent::filters::scan_kernels::kern_wf(kn, input_len(db, &env.inputs@[kk as int]))
            &&& !crate::agent::filters::scan_kernels::has_like(kn)
            &&& forall|tup: Seq<u32>| #[trigger] full_tuple(db, env.inputs@, tup) ==>
                (conj_true(db, env, tup, view_pred(*conjs@[j as int]))
                    <==> crate::agent::filters::scan_kernels::kv(kn, tup[kk as int] as int) == Truth::True)
        },
{
    match &subs.entries[j] {
        SubEntry::InSet { key, set, neg } => {
            let i = match key {
                EExpr::Col(i) => *i,
                _ => {
                    return None;
                },
            };
            let kk = crate::agent::subqueries::batched::batched_subquery_conjuncts::input_of(env, i, Ghost(db))?;
            match &env.inputs[kk] {
                Input::Base(_) => {},
                _ => {
                    return None;
                },
            }
            let kn = crate::agent::filters::scan_kernels::bits_kern(env, kk, key, set, *neg, Ghost(db))?;
            proof {
                let p = view_pred(*conjs@[j as int]);
                assert(sub_entry_ok(db, env, p, subs.entries@[j as int]));
                assert forall|tup: Seq<u32>| #[trigger] full_tuple(db, env.inputs@, tup) implies
                    (conj_true(db, env, tup, p) <==> crate::agent::filters::scan_kernels::kv(kn, tup[kk as int] as int) == Truth::True) by {
                    let id = tup[kk as int];
                    let n = env.inputs@.len() as nat;
                    let st = single_tuple(n, kk as int, id);
                    assert(in_set_ok(db, env_row(db, env, tup), p, **key, *set, *neg));
                    assert(tuple_ok(db, env.inputs@, tup));
                    assert(tuple_ok(db, env.inputs@, st));
                    crate::agent::relations::conjunct_reads::lemma_env_same_col(db, env, tup, st, i as int);
                    assert(view_expr(**key) == Expr::Col(i as nat));
                    assert(eval_expr(db, env_row(db, env, tup), Expr::Col(i as nat))
                        == eval_expr(db, env_row(db, env, st), Expr::Col(i as nat)));
                    assert(key_val(db, env_row(db, env, tup), **key) == key_val(db, env_row(db, env, st), **key));
                }
            }
            Some((kn, kk))
        },
        _ => None,
    }
}

/// Answers the IN conjuncts planned as integer sets among the unmarked conjuncts `l[x]` whose key is a column of a
/// base input: per tuple of `rs`, the membership kernel at the tuple's row of that input (one tight pass each).
fn inset_phase<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, rs: &RowSet, l: &Vec<usize>,
    pm: Vec<bool>, pl: Vec<bool>, Ghost(db): Ghost<Database>) -> (r: (Vec<bool>, Vec<bool>))
    requires
        env_ok(env, db),
        subs_ok(db, env, conjs@, subs),
        rowset_wf(db, env.inputs@, rs),
        all_full(db, env.inputs@, rs),
        pm@.len() == rs.n,
        pl@.len() == l@.len(),
        forall|x: int| 0 <= x < l@.len() ==> (#[trigger] l@[x]) < conjs@.len(),
        forall|q: int| 0 <= q < rs.n ==> #[trigger] pm@[q]
            == crate::agent::subqueries::batched::batched_scalar_comparisons::marked_true(db, env, conj_views(conjs@), l@, pl@, src_tuple(rs, q)),
    ensures
        r.0@.len() == rs.n,
        r.1@.len() == l@.len(),
        forall|x: int| 0 <= x < l@.len() && #[trigger] pl@[x] ==> r.1@[x],
        forall|q: int| 0 <= q < rs.n ==> #[trigger] r.0@[q]
            == crate::agent::subqueries::batched::batched_scalar_comparisons::marked_true(db, env, conj_views(conjs@), l@, r.1@, src_tuple(rs, q)),
{
    let ghost pv = conj_views(conjs@);
    let ghost pl0 = pl@;
    let mut pm = pm;
    let mut pl = pl;
    let n = rs.n;
    let nl = l.len();
    let mut x: usize = 0;
    while x < nl
        invariant
            env_ok(env, db),
            subs_ok(db, env, conjs@, subs),
            rowset_wf(db, env.inputs@, rs),
            all_full(db, env.inputs@, rs),
            pv == conj_views(conjs@),
            n == rs.n,
            nl == l@.len(),
            x <= nl,
            pm@.len() == n,
            pl@.len() == nl,
            pl0.len() == nl,
            forall|x2: int| 0 <= x2 < nl ==> (#[trigger] l@[x2]) < conjs@.len(),
            forall|x2: int| 0 <= x2 < nl && #[trigger] pl0[x2] ==> pl@[x2],
            forall|q: int| 0 <= q < n ==> #[trigger] pm@[q]
                == crate::agent::subqueries::batched::batched_scalar_comparisons::marked_true(db, env, pv, l@, pl@, src_tuple(rs, q)),
        decreases nl - x,
    {
        if !pl[x] {
            let j = l[x];
            match inset_kern(env, conjs, subs, j, Ghost(db)) {
                Some((kn, kk)) => {
                    let ghost nk = input_len(db, &env.inputs@[kk as int]);
                    let col = &rs.ids[kk];
                    let ghost pm0 = pm@;
                    let ghost plb = pl@;
                    let mut q: usize = 0;
                    while q < n
                        invariant
                            n == rs.n,
                            rowset_wf(db, env.inputs@, rs),
                            all_full(db, env.inputs@, rs),
                            kk < env.inputs@.len(),
                            nk == input_len(db, &env.inputs@[kk as int]),
                            crate::agent::filters::scan_kernels::kern_wf(kn, nk),
                            !crate::agent::filters::scan_kernels::has_like(kn),
                            *col == rs.ids@[kk as int],
                            pm@.len() == n,
                            q <= n,
                            forall|q2: int| 0 <= q2 < q ==> #[trigger] pm@[q2]
                                == (pm0[q2] && crate::agent::filters::scan_kernels::kv(kn, src_tuple(rs, q2)[kk as int] as int) == Truth::True),
                            forall|q2: int| q <= q2 < n ==> #[trigger] pm@[q2] == pm0[q2],
                        decreases n - q,
                    {
                        proof {
                            assert(full_tuple(db, env.inputs@, src_tuple(rs, q as int)));
                            assert(src_tuple(rs, q as int)[kk as int] == col@[q as int]);
                        }
                        let id = col[q];
                        let b = crate::agent::filters::scan_kernels::kern_true(&kn, id as usize, Ghost(nk));
                        let v = pm[q] && b;
                        pm.set(q, v);
                        q = q + 1;
                    }
                    pl.set(x, true);
                    proof {
                        assert forall|q2: int| 0 <= q2 < n implies #[trigger] pm@[q2]
                            == crate::agent::subqueries::batched::batched_scalar_comparisons::marked_true(db, env, pv, l@, pl@, src_tuple(rs, q2)) by {
                            let t = src_tuple(rs, q2);
                            assert(full_tuple(db, env.inputs@, t));
                            assert(pv[j as int] == view_pred(*conjs@[j as int]));
                            crate::agent::subqueries::batched::batched_scalar_comparisons::lemma_mark(db, env, pv, l@, plb, x as int, t);
                            assert(pl@ == plb.update(x as int, true));
                        }
                    }
                },
                None => {},
            }
        }
        x = x + 1;
    }
    (pm, pl)
}

pub open spec fn in_rest(resid: Seq<usize>, pl: Seq<bool>, n: int, v: usize) -> bool {
    exists|x: int| 0 <= x < n && x < resid.len() && !pl[x] && #[trigger] resid[x] == v
}

fn rest_list(resid: &Vec<usize>, pl: &Vec<bool>) -> (rl: Vec<usize>)
    requires pl@.len() == resid@.len(),
    ensures
        forall|z: int| 0 <= z < rl@.len() ==> in_rest(resid@, pl@, resid@.len() as int, #[trigger] rl@[z]),
        forall|x: int| 0 <= x < resid@.len() && !pl@[x] ==> #[trigger] in_prefix(rl@, rl@.len() as int, resid@[x]),
{
    let nr = resid.len();
    let mut rl: Vec<usize> = Vec::new();
    let mut x: usize = 0;
    while x < nr
        invariant
            nr == resid@.len(),
            pl@.len() == nr,
            x <= nr,
            forall|z: int| 0 <= z < rl@.len() ==> in_rest(resid@, pl@, x as int, #[trigger] rl@[z]),
            forall|x2: int| 0 <= x2 < x && !pl@[x2] ==> #[trigger] in_prefix(rl@, rl@.len() as int, resid@[x2]),
        decreases nr - x,
    {
        let ghost rl0 = rl@;
        if !pl[x] {
            rl.push(resid[x]);
            proof {
                assert forall|z: int| 0 <= z < rl@.len() implies in_rest(resid@, pl@, x as int + 1, #[trigger] rl@[z]) by {
                    if z < rl0.len() {
                        assert(rl@[z] == rl0[z]);
                        assert(in_rest(resid@, pl@, x as int, rl0[z]));
                        let x2 = choose|x2: int| 0 <= x2 < x && x2 < resid@.len() && !pl@[x2] && #[trigger] resid@[x2] == rl0[z];
                        assert(resid@[x2] == rl@[z]);
                    } else {
                        assert(rl@[z] == resid@[x as int]);
                    }
                }
                assert forall|x2: int| 0 <= x2 < x + 1 && !pl@[x2] implies #[trigger] in_prefix(rl@, rl@.len() as int, resid@[x2]) by {
                    if x2 < x {
                        assert(in_prefix(rl0, rl0.len() as int, resid@[x2]));
                        let z = choose|z: int| 0 <= z < rl0.len() as int && z < rl0.len() && rl0[z] == resid@[x2];
                        assert(rl@[z] == resid@[x2]);
                    } else {
                        assert(rl@[rl0.len() as int] == resid@[x2]);
                    }
                }
            }
        }
        x = x + 1;
    }
    rl
}

proof fn lemma_keep<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, resid: Seq<usize>, pl: Seq<bool>, rl: Seq<usize>,
    t: Seq<u32>, pm: bool, b: bool)
    requires
        pl.len() == resid.len(),
        forall|z: int| 0 <= z < rl.len() ==> in_rest(resid, pl, resid.len() as int, #[trigger] rl[z]),
        forall|x: int| 0 <= x < resid.len() && !pl[x] ==> #[trigger] in_prefix(rl, rl.len() as int, resid[x]),
        pm == marked_true(db, env, pv, resid, pl, t),
        pm ==> b == (forall|z: int| 0 <= z < rl.len() ==> #[trigger] conj_true(db, env, t, pv[rl[z] as int])),
    ensures
        (pm && b) == resid_true(db, env, pv, resid, t),
{
    if resid_true(db, env, pv, resid, t) {
        assert forall|x: int| 0 <= x < pl.len() && #[trigger] pl[x] implies conj_true(db, env, t, pv[resid[x] as int]) by {}
        assert(pm);
        assert forall|z: int| 0 <= z < rl.len() implies #[trigger] conj_true(db, env, t, pv[rl[z] as int]) by {
            assert(in_rest(resid, pl, resid.len() as int, rl[z]));
            let x = choose|x: int| 0 <= x < resid.len() && x < resid.len() && !pl[x] && #[trigger] resid[x] == rl[z];
            assert(conj_true(db, env, t, pv[resid[x] as int]));
        }
    }
    if pm && b {
        assert forall|x: int| 0 <= x < resid.len() implies #[trigger] conj_true(db, env, t, pv[resid[x] as int]) by {
            if pl[x] {
            } else {
                assert(in_prefix(rl, rl.len() as int, resid[x]));
                let z = choose|z: int| 0 <= z < rl.len() as int && z < rl.len() && rl[z] == resid[x];
                assert(conj_true(db, env, t, pv[rl[z] as int]));
            }
        }
    }
}

/// `from_block::finish_rows` with the batch answers `pm` of the residuals marked in `pl`: the pairs on which every
/// residual is `True`.
#[verifier::spinoff_prover]
fn finish_masked<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, Ghost(db): Ghost<Database>, Ghost(ms): Ghost<Seq<Seq<bool>>>,
    jset: &Vec<bool>, ids: &Vec<Vec<u32>>, cnt: usize, y: usize, Ghost(cy): Ghost<Seq<u32>>, resid: &Vec<usize>, Ghost(ks): Ghost<Seq<JKey>>,
    s: &Vec<usize>, w: &Vec<u32>, pm: &Vec<bool>, pl: &Vec<bool>) -> (res: Option<(Vec<usize>, Vec<u32>)>)
    requires
        subs_ok(db, env, conjs@, subs),
        step_ok(db, env, conj_views(conjs@), ms, jset@, ids@, cnt as nat, y as int, cy, ks, resid@),
        rpairs_exact(db, env, conj_views(conjs@), ms, jset@, ids@, cnt as nat, y as int, ks, s@, w@),
        pm@.len() == s@.len(),
        pl@.len() == resid@.len(),
        forall|q: int| 0 <= q < s@.len() ==> #[trigger] pm@[q]
            == marked_true(db, env, conj_views(conjs@), resid@, pl@, ext(ids@, jset@, y as int, s@, w@, q)),
    ensures
        res matches Some(p) ==> pairs_exact(db, env, conj_views(conjs@), ms, jset@, ids@, cnt as nat, y as int, p.0@, p.1@),
{
    let ghost pv = conj_views(conjs@);
    let n = jset.len();
    let len = s.len();
    let rl = rest_list(resid, pl);
    proof {
        assert forall|z: int| 0 <= z < rl@.len() implies (#[trigger] rl@[z]) < conjs@.len() by {
            assert(in_rest(resid@, pl@, resid@.len() as int, rl@[z]));
            let x = choose|x: int| 0 <= x < resid@.len() && x < resid@.len() && !pl@[x] && #[trigger] resid@[x] == rl@[z];
            assert(resid@[x] < ms.len());
        }
    }
    let nr = rl.len();
    let mut scratch = null_ids(n);
    let mut os: Vec<usize> = Vec::with_capacity(len);
    let mut on: Vec<u32> = Vec::with_capacity(len);
    let ghost mut from: Seq<int> = Seq::empty();
    let ghost j2 = jset@.update(y as int, true);
    let mut q: usize = 0;
    while q < len
        invariant
            subs_ok(db, env, conjs@, subs),
            pv == conj_views(conjs@),
            j2 == jset@.update(y as int, true),
            step_ok(db, env, pv, ms, jset@, ids@, cnt as nat, y as int, cy, ks, resid@),
            rpairs_exact(db, env, pv, ms, jset@, ids@, cnt as nat, y as int, ks, s@, w@),
            pm@.len() == s@.len(),
            pl@.len() == resid@.len(),
            forall|q: int| 0 <= q < s@.len() ==> #[trigger] pm@[q]
                == marked_true(db, env, pv, resid@, pl@, ext(ids@, jset@, y as int, s@, w@, q)),
            forall|z: int| 0 <= z < rl@.len() ==> in_rest(resid@, pl@, resid@.len() as int, #[trigger] rl@[z]),
            forall|x: int| 0 <= x < resid@.len() && !pl@[x] ==> #[trigger] in_prefix(rl@, rl@.len() as int, resid@[x]),
            forall|z: int| 0 <= z < rl@.len() ==> (#[trigger] rl@[z]) < conjs@.len(),
            len == s@.len(),
            nr == rl@.len(),
            n == jset@.len(),
            q <= len,
            scratch_ok(scratch@, jset@),
            os@.len() == from.len(),
            on@.len() == from.len(),
            forall|j: int| 0 <= j < from.len() ==> 0 <= #[trigger] from[j] < q,
            forall|j1: int, j3: int| 0 <= j1 < j3 < from.len() ==> #[trigger] from[j1] < #[trigger] from[j3],
            forall|j: int| 0 <= j < from.len() ==> #[trigger] os@[j] == s@[from[j]] && on@[j] == w@[from[j]],
            forall|j: int| 0 <= j < from.len() ==> (#[trigger] os@[j]) < cnt,
            forall|j: int| 0 <= j < from.len() ==> good(db, env, pv, ms, j2, #[trigger] ext(ids@, jset@, y as int, os@, on@, j)),
            forall|q2: int| 0 <= q2 < q && resid_true(db, env, pv, resid@, #[trigger] ext(ids@, jset@, y as int, s@, w@, q2)) ==>
                exists|j: int| 0 <= j < from.len() && from[j] == q2,
        decreases len - q,
    {
        let r = s[q];
        let id = w[q];
        let ghost t = ltup(ids@, jset@, r as int);
        let ghost t2 = t.update(y as int, id);
        proof {
            assert(r < cnt);
            assert(keys_true(db, env, pv, ks, t2));
            assert(good(db, env, pv, ms, jset@, t));
            lemma_good_shaped(db, env, pv, ms, jset@, t);
            assert(cand_ok(db, env, pv, ms, y as int, id));
            lemma_cand_lt(db, env, pv, ms, y as int, id);
            assert(shaped(db, env.inputs@, j2, t2));
            lemma_shaped_ok(db, env.inputs@, j2, t2);
            assert(ext(ids@, jset@, y as int, s@, w@, q as int) == t2);
        }
        let p = pm[q];
        let b = if !p || nr == 0 {
            true
        } else {
            fill_scratch(jset, ids, cnt, r, &mut scratch);
            scratch.set(y, id);
            proof { assert(scratch@ =~= t2); }
            let res = all_true_at(env, conjs, subs, &rl, &scratch, Ghost(db));
            scratch.set(y, NULL_ID);
            proof { assert(scratch@ =~= t); }
            match res {
                None => { return None; },
                Some(b) => b,
            }
        };
        let keep = p && b;
        proof {
            lemma_keep(db, env, pv, resid@, pl@, rl@, t2, p, b);
            assert(keep == resid_true(db, env, pv, resid@, t2));
        }
        let ghost from_b = from;
        if keep {
            let ghost os0 = os@;
            let ghost on0 = on@;
            let ghost from0 = from;
            os.push(r);
            on.push(id);
            proof {
                from = from.push(q as int);
                lemma_extend_good(db, env, pv, ms, jset@, y as int, t, id, ks, resid@);
                assert forall|j: int| 0 <= j < from.len() implies #[trigger] os@[j] == s@[from[j]] && on@[j] == w@[from[j]] by {
                    if j < from0.len() { assert(os@[j] == os0[j] && on@[j] == on0[j] && from[j] == from0[j]); }
                }
                assert forall|j: int| 0 <= j < from.len() implies good(db, env, pv, ms, j2, #[trigger] ext(ids@, jset@, y as int, os@, on@, j)) by {
                    if j < from0.len() {
                        assert(ext(ids@, jset@, y as int, os@, on@, j) == ext(ids@, jset@, y as int, os0, on0, j));
                    } else {
                        assert(ext(ids@, jset@, y as int, os@, on@, j) == t2);
                    }
                }
                assert forall|j: int| 0 <= j < from.len() implies (#[trigger] os@[j]) < cnt by {
                    if j < from0.len() { assert(os@[j] == os0[j]); }
                }
            }
        }
        proof {
            assert forall|q2: int| 0 <= q2 < q + 1 && resid_true(db, env, pv, resid@, #[trigger] ext(ids@, jset@, y as int, s@, w@, q2)) implies
                exists|j: int| 0 <= j < from.len() && from[j] == q2 by {
                if q2 == q {
                    assert(keep);
                    assert(from[from.len() - 1] == q2);
                } else {
                    let j = choose|j: int| 0 <= j < from_b.len() && from_b[j] == q2;
                    assert(from[j] == q2);
                }
            }
        }
        q = q + 1;
    }
    proof {
        let src = os@;
        let nid = on@;
        assert forall|r1: int, r2: int| 0 <= r1 < r2 < src.len() implies (#[trigger] src[r1] != #[trigger] src[r2] || nid[r1] != nid[r2]) by {
            let q1 = from[r1];
            let q2 = from[r2];
            assert(q1 < q2);
            assert(s@[q1] != s@[q2] || w@[q1] != w@[q2]);
        }
        assert(pairs_sound(db, env, pv, ms, jset@, ids@, y as int, src, nid));
        assert forall|t2: Seq<u32>| #[trigger] good(db, env, pv, ms, j2, t2) implies listed(ids@, jset@, y as int, src, nid, t2) by {
            lemma_restrict_good(db, env, pv, ms, jset@, y as int, t2);
            let t0 = t2.update(y as int, NULL_ID);
            let id = t2[y as int];
            let r0 = choose|r0: int| 0 <= r0 < cnt && ltup(ids@, jset@, r0) == t0;
            lemma_good_keys(db, env, pv, ms, jset@, y as int, ks, t2);
            assert(ltup(ids@, jset@, r0).update(y as int, id) == t2);
            assert(keys_true(db, env, pv, ks, ltup(ids@, jset@, r0).update(y as int, id)));
            let q0 = choose|q0: int| 0 <= q0 < s@.len() && s@[q0] == r0 && w@[q0] == id;
            assert(ext(ids@, jset@, y as int, s@, w@, q0) == t2);
            assert forall|x: int| 0 <= x < resid@.len() implies #[trigger] conj_true(db, env, t2, pv[resid@[x] as int]) by {
                lemma_good_conj(db, env, pv, ms, j2, t2, resid@[x] as int);
            }
            assert(resid_true(db, env, pv, resid@, ext(ids@, jset@, y as int, s@, w@, q0)));
            let j = choose|j: int| 0 <= j < from.len() && from[j] == q0;
            assert(ext(ids@, jset@, y as int, src, nid, j) == t2);
        }
    }
    Some((os, on))
}

/// The outputs of a step from its row pairs (`from_block::finish_rows`), with the typed lazy EXISTS residuals answered in
/// batch on up to `workers` tasks when the step joins the last input (several workers).
pub fn par_finish_rows<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, Ghost(db): Ghost<Database>, Ghost(ms): Ghost<Seq<Seq<bool>>>,
    jset: &Vec<bool>, ids: &Vec<Vec<u32>>, cnt: usize, y: usize, Ghost(cy): Ghost<Seq<u32>>, resid: &Vec<usize>, Ghost(ks): Ghost<Seq<JKey>>,
    s: &Vec<usize>, w: &Vec<u32>, workers: usize, dispatch: &mut Dispatch) -> (res: Option<(Vec<usize>, Vec<u32>)>)
    requires
        1 <= workers <= MAX_WORKERS,
        subs_ok(db, env, conjs@, subs),
        step_ok(db, env, conj_views(conjs@), ms, jset@, ids@, cnt as nat, y as int, cy, ks, resid@),
        rpairs_exact(db, env, conj_views(conjs@), ms, jset@, ids@, cnt as nat, y as int, ks, s@, w@),
    ensures
        res matches Some(p) ==> pairs_exact(db, env, conj_views(conjs@), ms, jset@, ids@, cnt as nat, y as int, p.0@, p.1@),
{
    if s.len() >= BATCH_MIN && all_joined_exec(jset, y)
        && ((workers > 1 && (has_typed_semi(subs, resid) || crate::agent::subqueries::batched::batched_scalar_comparisons::has_pre_agg(subs, resid)))
            || has_inset(subs, resid)) {
        match batch_mask(env, conjs, subs, Ghost(db), Ghost(ms), jset, ids, cnt, y, Ghost(cy), resid, Ghost(ks), s, w, workers, dispatch) {
            Some((pm, pl)) => {
                return finish_masked(env, conjs, subs, Ghost(db), Ghost(ms), jset, ids, cnt, y, Ghost(cy), resid, Ghost(ks), s, w, &pm, &pl);
            },
            None => {},
        }
    }
    finish_rows(env, conjs, subs, Ghost(db), Ghost(ms), jset, ids, cnt, y, Ghost(cy), resid, Ghost(ks), s, w)
}

} // verus!
