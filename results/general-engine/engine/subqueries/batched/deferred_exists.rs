//! Correlated EXISTS / NOT EXISTS conjuncts of a FROM block checked after the joins. A conjunct planned as a typed
//! lazy key-bucket scan (`subquery_conjunct_plans::SubEntry::IxSemi` with a typed form, no precomputed answers) reads every input of a
//! block of several inputs (`from_block::conj_mask`) unless `single_input_subqueries` makes it a filter of one input; it is then a residual
//! of the join step that joins the last input, which forces that step onto the flat tuple list (pair lists, tuple by
//! tuple residual checks on the calling thread). Such conjuncts are deferred: the block is evaluated without them
//! (every step may run on the chunked blocks of `chunked_tuple_lists`), and the full tuples it lists are then filtered by the
//! deferred conjuncts in one pass (`SelTask`s: each tuple's inner buckets walked once for all of them, tuples taken in
//! groups whose loads overlap, every task listing the positions it keeps; when some conjunct has no typed job,
//! `keep_all` with `batched_subquery_conjuncts::sub_mask`). The kept tuples are gathered (`gather`): exactly the full tuples on which
//! every conjunct is `True`, each once (the block was exact for the others).
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::exec::ast::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::joins::from_block::{eval_block, conj_mask};
use crate::agent::subqueries::batched::batched_subquery_conjuncts::{typed_job, all_full, SemiJob, job_wf, job_answers};
use crate::agent::subqueries::batched::batched_join_residuals::{run_multi, jobs_ok, job_ok, jobs_wf, touch_group, jobs_at, TOUCH_GROUP, TOUCH_MAGIC};
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::work::put;
use std::sync::Arc;
use crate::agent::planning::subquery_conjunct_plans::{SubEntry, Subs, entry_total, sub_entry_ok, subs_ok};

verus! {

/// Conjunct `j` is deferred: a typed lazy EXISTS scan without precomputed answers that reads every input and that
/// `single_input_subqueries` does not turn into a filter of one input.
fn deferrable<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, j: usize, Ghost(db): Ghost<Database>)
    -> (r: bool)
    requires
        env_ok(env, db),
        subs_ok(db, env, conjs@, subs),
        j < conjs@.len(),
{
    let typed = match &subs.entries[j] {
        SubEntry::IxSemi { sc, pre, .. } => match (&sc.ty, pre) {
            (Some(_), None) => true,
            _ => false,
        },
        _ => false,
    };
    if !typed {
        return false;
    }
    let n = env.inputs.len();
    let m = conj_mask(conjs[j], env, false, false, Ghost(db));
    let mut k: usize = 0;
    while k < n
        invariant n == m@.len(), k <= n,
        decreases n - k,
    {
        if !m[k] {
            return false;
        }
        k = k + 1;
    }
    match crate::agent::subqueries::single_input_subqueries::sub_mask(conjs[j], env, &subs.entries[j], &m, Ghost(db)) {
        Some(_) => false,
        None => true,
    }
}

pub open spec fn cs_true<'a, 'b>(db: Database, env: &Env<'a, 'b>, cs: Seq<&'a EPred>, tup: Seq<u32>) -> bool {
    forall|x: int| 0 <= x < cs.len() ==> #[trigger] conj_true(db, env, tup, view_pred(*cs[x]))
}

pub open spec fn in_list(l: Seq<usize>, v: int) -> bool {
    exists|q: int| 0 <= q < l.len() && #[trigger] l[q] == v
}

/// Conjunct `v` has a typed job (`xs`) or is evaluated on its own (`gen`).
pub open spec fn covered(xs: Seq<usize>, gen: Seq<usize>, v: int) -> bool {
    in_list(xs, v) || in_list(gen, v)
}

/// `keep[i]`: every conjunct of `cs` is `True` on tuple `i` of the full tuple list (`None`: a failed task or an
/// undecided conjunct).
fn keep_all<'a, 'b>(env: &Env<'a, 'b>, cs: &Vec<&'a EPred>, subs: &Subs<'a>, rs: &RowSet, workers: usize,
    dispatch: &mut Dispatch, Ghost(db): Ghost<Database>) -> (r: Option<Vec<bool>>)
    requires
        1 <= workers <= MAX_WORKERS,
        env_ok(env, db),
        subs_ok(db, env, cs@, subs),
        rowset_wf(db, env.inputs@, rs),
        all_full(db, env.inputs@, rs),
    ensures
        r matches Some(keep) ==> keep@.len() == rs.n
            && forall|i: int| 0 <= i < rs.n ==> #[trigger] keep@[i] == cs_true(db, env, cs@, src_tuple(rs, i)),
{
    let nd = cs.len();
    let mut jobs: Vec<SemiJob> = Vec::new();
    let mut colss: Vec<Vec<Vec<u32>>> = Vec::new();
    let ghost mut ts: Seq<int> = Seq::empty();
    let ghost mut kcs: Seq<int> = Seq::empty();
    // `xs[q]`: the conjunct of job `q`; `gen`: the conjuncts without a typed job.
    let mut xs: Vec<usize> = Vec::new();
    let mut gen: Vec<usize> = Vec::new();
    let mut x: usize = 0;
    while x < nd
        invariant
            env_ok(env, db),
            subs_ok(db, env, cs@, subs),
            rowset_wf(db, env.inputs@, rs),
            all_full(db, env.inputs@, rs),
            nd == cs@.len(),
            x <= nd,
            jobs_wf(db, jobs@, colss@, ts, kcs, rs.n as nat),
            xs@.len() == jobs@.len(),
            forall|q: int| 0 <= q < xs@.len() ==> (#[trigger] xs@[q]) < x
                && job_answers(db, env, rs, jobs@[q], colss@[q]@, view_pred(*cs@[xs@[q] as int])),
            forall|q: int| 0 <= q < gen@.len() ==> (#[trigger] gen@[q]) < x,
            forall|x2: int| 0 <= x2 < x ==> #[trigger] covered(xs@, gen@, x2),
        decreases nd - x,
    {
        let ghost j0 = jobs@;
        let ghost c0 = colss@;
        let ghost x0 = xs@;
        let ghost g0 = gen@;
        let ghost ts0 = ts;
        let ghost kcs0 = kcs;
        match typed_job(env, cs, subs, x, rs, Ghost(db)) {
            Some((job, cols, tg, kg)) => {
                jobs.push(job);
                colss.push(cols);
                xs.push(x);
                proof {
                    ts = ts.push(tg@);
                    kcs = kcs.push(kg@);
                    assert forall|q: int| 0 <= q < jobs@.len() implies job_wf(db, #[trigger] jobs@[q], ts[q], kcs[q], colss@[q]@, rs.n as nat) by {
                        if q < j0.len() {
                            assert(jobs@[q] == j0[q] && colss@[q] == c0[q] && ts[q] == ts0[q] && kcs[q] == kcs0[q]);
                        }
                    }
                    assert forall|q: int| 0 <= q < xs@.len() implies (#[trigger] xs@[q]) < x + 1
                        && job_answers(db, env, rs, jobs@[q], colss@[q]@, view_pred(*cs@[xs@[q] as int])) by {
                        if q < x0.len() {
                            assert(xs@[q] == x0[q] && jobs@[q] == j0[q] && colss@[q] == c0[q]);
                        }
                    }
                    assert forall|x2: int| 0 <= x2 < x + 1 implies #[trigger] covered(xs@, gen@, x2) by {
                        if x2 == x {
                            assert(xs@[x0.len() as int] == x2);
                        } else {
                            assert(covered(x0, g0, x2));
                            if in_list(x0, x2) {
                                let q = choose|q: int| 0 <= q < x0.len() && #[trigger] x0[q] == x2;
                                assert(xs@[q] == x2);
                            } else {
                                let q = choose|q: int| 0 <= q < g0.len() && #[trigger] g0[q] == x2;
                                assert(gen@[q] == x2);
                            }
                        }
                    }
                }
            },
            None => {
                gen.push(x);
                proof {
                    assert forall|x2: int| 0 <= x2 < x + 1 implies #[trigger] covered(xs@, gen@, x2) by {
                        if x2 == x {
                            assert(gen@[g0.len() as int] == x2);
                        } else {
                            assert(covered(x0, g0, x2));
                            if in_list(x0, x2) {
                                let q = choose|q: int| 0 <= q < x0.len() && #[trigger] x0[q] == x2;
                                assert(xs@[q] == x2);
                            } else {
                                let q = choose|q: int| 0 <= q < g0.len() && #[trigger] g0[q] == x2;
                                assert(gen@[q] == x2);
                            }
                        }
                    }
                    assert forall|q: int| 0 <= q < gen@.len() implies (#[trigger] gen@[q]) < x + 1 by {
                        if q < g0.len() {
                            assert(gen@[q] == g0[q]);
                        }
                    }
                }
            },
        }
        x = x + 1;
    }
    let n = rs.n;
    let ghost jg = jobs@;
    let ghost cg = colss@;
    let nj = jobs.len();
    let mut keep: Vec<bool> = if nj == 0 {
        vec![true; n]
    } else {
        run_multi(jobs, colss, n, workers, dispatch, Ghost(db), Ghost(ts), Ghost(kcs))?
    };
    proof {
        assert forall|i: int| 0 <= i < n implies #[trigger] keep@[i] == (forall|q: int| 0 <= q < xs@.len() ==>
            #[trigger] conj_true(db, env, src_tuple(rs, i), view_pred(*cs@[xs@[q] as int]))) by {
            if nj == 0 {
            } else {
                assert(keep@[i] == jobs_ok(jg, cg, i));
                if jobs_ok(jg, cg, i) {
                    assert forall|q: int| 0 <= q < xs@.len() implies
                        #[trigger] conj_true(db, env, src_tuple(rs, i), view_pred(*cs@[xs@[q] as int])) by {
                        assert(job_ok(jg[q], cg[q]@, i));
                        assert(job_answers(db, env, rs, jg[q], cg[q]@, view_pred(*cs@[xs@[q] as int])));
                    }
                } else {
                    let q = choose|q: int| 0 <= q < jg.len() && !#[trigger] job_ok(jg[q], cg[q]@, i);
                    assert(job_answers(db, env, rs, jg[q], cg[q]@, view_pred(*cs@[xs@[q] as int])));
                    assert(!conj_true(db, env, src_tuple(rs, i), view_pred(*cs@[xs@[q] as int])));
                }
            }
        }
    }
    let ng = gen.len();
    let mut g: usize = 0;
    while g < ng
        invariant
            1 <= workers <= MAX_WORKERS,
            env_ok(env, db),
            subs_ok(db, env, cs@, subs),
            rowset_wf(db, env.inputs@, rs),
            all_full(db, env.inputs@, rs),
            nd == cs@.len(),
            n == rs.n,
            ng == gen@.len(),
            g <= ng,
            keep@.len() == n,
            forall|q: int| 0 <= q < gen@.len() ==> (#[trigger] gen@[q]) < nd,
            forall|i: int| 0 <= i < n ==> #[trigger] keep@[i] == (
                (forall|q: int| 0 <= q < xs@.len() ==> #[trigger] conj_true(db, env, src_tuple(rs, i), view_pred(*cs@[xs@[q] as int])))
                && (forall|q: int| 0 <= q < g ==> #[trigger] conj_true(db, env, src_tuple(rs, i), view_pred(*cs@[gen@[q] as int])))),
        decreases ng - g,
    {
        let xg = gen[g];
        let m = crate::agent::subqueries::batched::batched_subquery_conjuncts::sub_mask(env, cs, subs, xg, rs, workers, dispatch, Ghost(db))?;
        let ghost k0 = keep@;
        let mut i: usize = 0;
        while i < n
            invariant
                n == rs.n,
                m@.len() == n,
                keep@.len() == n,
                xg < nd,
                nd == cs@.len(),
                i <= n,
                forall|i2: int| 0 <= i2 < n ==> #[trigger] m@[i2] == (eval_pred(db, env_row(db, env, src_tuple(rs, i2)),
                    view_pred(*cs@[xg as int])) == Ok::<Truth, SqlError>(Truth::True)),
                forall|i2: int| 0 <= i2 < i ==> #[trigger] keep@[i2] == (k0[i2] && m@[i2]),
                forall|i2: int| i <= i2 < n ==> #[trigger] keep@[i2] == k0[i2],
            decreases n - i,
        {
            let b = keep[i] && m[i];
            keep.set(i, b);
            i = i + 1;
        }
        proof {
            assert forall|i: int| 0 <= i < n implies #[trigger] keep@[i] == (
                (forall|q: int| 0 <= q < xs@.len() ==> #[trigger] conj_true(db, env, src_tuple(rs, i), view_pred(*cs@[xs@[q] as int])))
                && (forall|q: int| 0 <= q < g + 1 ==> #[trigger] conj_true(db, env, src_tuple(rs, i), view_pred(*cs@[gen@[q] as int])))) by {
                assert(keep@[i] == (k0[i] && m@[i]));
                assert(m@[i] == conj_true(db, env, src_tuple(rs, i), view_pred(*cs@[gen@[g as int] as int])));
                if (forall|q: int| 0 <= q < g ==> #[trigger] conj_true(db, env, src_tuple(rs, i), view_pred(*cs@[gen@[q] as int])))
                    && m@[i] {
                    assert forall|q: int| 0 <= q < g + 1 implies #[trigger] conj_true(db, env, src_tuple(rs, i), view_pred(*cs@[gen@[q] as int])) by {
                        if q == g {
                        } else {
                        }
                    }
                }
            }
        }
        g = g + 1;
    }
    proof {
        assert forall|i: int| 0 <= i < n implies #[trigger] keep@[i] == cs_true(db, env, cs@, src_tuple(rs, i)) by {
            let t = src_tuple(rs, i);
            if keep@[i] {
                assert forall|x2: int| 0 <= x2 < cs@.len() implies #[trigger] conj_true(db, env, t, view_pred(*cs@[x2])) by {
                    assert(covered(xs@, gen@, x2));
                    if in_list(xs@, x2) {
                        let q = choose|q: int| 0 <= q < xs@.len() && #[trigger] xs@[q] == x2;
                        assert(conj_true(db, env, t, view_pred(*cs@[xs@[q] as int])));
                    } else {
                        let q = choose|q: int| 0 <= q < gen@.len() && #[trigger] gen@[q] == x2;
                        assert(conj_true(db, env, t, view_pred(*cs@[gen@[q] as int])));
                    }
                }
            } else {
                if cs_true(db, env, cs@, t) {
                    assert forall|q: int| 0 <= q < xs@.len() implies #[trigger] conj_true(db, env, t, view_pred(*cs@[xs@[q] as int])) by {
                        assert(conj_true(db, env, t, view_pred(*cs@[xs@[q] as int])));
                    }
                    assert forall|q: int| 0 <= q < ng implies #[trigger] conj_true(db, env, t, view_pred(*cs@[gen@[q] as int])) by {
                        assert(conj_true(db, env, t, view_pred(*cs@[gen@[q] as int])));
                    }
                }
            }
        }
    }
    Some(keep)
}

pub open spec fn has_pos(l: Seq<u32>, cnt: int, v: int) -> bool {
    exists|q: int| 0 <= q < cnt && #[trigger] l[q] as int == v
}

/// The first `cnt` entries of `buf` list, increasing, exactly the tuples of `lo .. hi` on which every job says its
/// conjunct is `True`.
pub open spec fn bsel_ok(buf: Seq<u32>, cnt: int, jobs: Seq<SemiJob>, cols: Seq<Vec<Vec<u32>>>, lo: int, hi: int) -> bool {
    &&& 0 <= cnt <= buf.len()
    &&& forall|q: int| 0 <= q < cnt ==> lo <= #[trigger] buf[q] < hi && jobs_ok(jobs, cols, buf[q] as int)
    &&& forall|q1: int, q2: int| 0 <= q1 < q2 < cnt ==> #[trigger] buf[q1] < #[trigger] buf[q2]
    &&& forall|i: int| lo <= i < hi && #[trigger] jobs_ok(jobs, cols, i) ==> has_pos(buf, cnt, i)
}

/// The tuples `lo .. hi` of several semi-join jobs: the positions of the tuples on which every job says its
/// conjunct is `True`, into a buffer allocated by the calling thread (`(buffer, count)`).
pub struct SelTask {
    pub jobs: Arc<Vec<SemiJob>>,
    pub cols: Arc<Vec<Vec<Vec<u32>>>>,
    pub lo: usize,
    pub hi: usize,
    pub n: usize,
    pub out: Vec<u32>,
    pub db: Ghost<Database>,
    pub ts: Ghost<Seq<int>>,
    pub kcs: Ghost<Seq<int>>,
}

impl WorkerTask for SelTask {
    type Output = (Vec<u32>, usize);

    open spec fn pre(&self) -> bool {
        &&& jobs_wf(self.db@, (*self.jobs)@, (*self.cols)@, self.ts@, self.kcs@, self.n as nat)
        &&& self.lo <= self.hi <= self.n
        &&& self.n <= u32::MAX
        &&& self.out@.len() == self.hi - self.lo
    }

    open spec fn post(&self, o: (Vec<u32>, usize)) -> bool {
        bsel_ok(o.0@, o.1 as int, (*self.jobs)@, (*self.cols)@, self.lo as int, self.hi as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (o: (Vec<u32>, usize)) {
        let SelTask { jobs, cols, lo, hi, n, out, db, ts, kcs } = self;
        let mut out = out;
        let jr: &Vec<SemiJob> = &*jobs;
        let cr: &Vec<Vec<Vec<u32>>> = &*cols;
        let mut cnt: usize = 0;
        let mut i = lo;
        // Tuples in groups whose loads overlap (`batched_join_residuals::touch_group`).
        let mut gend = lo;
        let mut gs: usize = TOUCH_GROUP;
        while i < hi
            invariant
                jobs_wf(db@, jr@, cr@, ts@, kcs@, n as nat),
                lo <= i <= hi <= n,
                n <= u32::MAX,
                out@.len() == hi - lo,
                cnt <= i - lo,
                bsel_ok(out@, cnt as int, jr@, cr@, lo as int, i as int),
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
            if b {
                put(&mut out, cnt, i as u32);
                proof {
                    assert forall|q: int| 0 <= q < cnt + 1 implies lo <= #[trigger] out@[q] < i + 1
                        && jobs_ok(jr@, cr@, out@[q] as int) by {
                        if q < cnt {
                            assert(out@[q] == before[q]);
                        }
                    }
                    assert forall|q1: int, q2: int| 0 <= q1 < q2 < cnt + 1 implies #[trigger] out@[q1] < #[trigger] out@[q2] by {
                        assert(out@[q1] == before[q1]);
                        if q2 < cnt {
                            assert(out@[q2] == before[q2]);
                        }
                    }
                    assert forall|y: int| lo <= y < i + 1 && #[trigger] jobs_ok(jr@, cr@, y) implies has_pos(out@, cnt + 1, y) by {
                        if y == i {
                            assert(out@[cnt as int] as int == y);
                        } else {
                            assert(has_pos(before, cnt as int, y));
                            let q = choose|q: int| 0 <= q < cnt && #[trigger] before[q] as int == y;
                            assert(out@[q] == before[q]);
                        }
                    }
                }
                cnt = cnt + 1;
            } else {
                proof {
                    assert forall|y: int| lo <= y < i + 1 && #[trigger] jobs_ok(jr@, cr@, y) implies has_pos(out@, cnt as int, y) by {
                        assert(y != i);
                    }
                }
            }
            i = i + 1;
        }
        (out, cnt)
    }
}

/// The positions, increasing, of the tuples on which every job says its conjunct is `True`, on up to `workers`
/// tasks (`None`: a failed join or too many tuples).
pub fn run_sel(jobs: Vec<SemiJob>, cols: Vec<Vec<Vec<u32>>>, n: usize, workers: usize, dispatch: &mut Dispatch,
    Ghost(db): Ghost<Database>, Ghost(ts): Ghost<Seq<int>>, Ghost(kcs): Ghost<Seq<int>>) -> (r: Option<Vec<u32>>)
    requires
        jobs_wf(db, jobs@, cols@, ts, kcs, n as nat),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(sel) ==> bsel_ok(sel@, sel@.len() as int, jobs@, cols@, 0, n as int),
{
    if n > u32::MAX as usize {
        return None;
    }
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
    let mut tasks: Vec<SelTask> = Vec::with_capacity(nt);
    let mut i: usize = 0;
    while i < nt
        invariant
            i <= nt,
            1 <= nt <= MAX_WORKERS,
            size * nt <= n,
            n <= u32::MAX,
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
        let out: Vec<u32> = vec![0u32; hi - lo];
        let task = SelTask { jobs: ja.clone(), cols: ca.clone(), lo, hi, n, out, db: Ghost(db), ts: Ghost(ts), kcs: Ghost(kcs) };
        proof {
            assert(task.pre());
        }
        tasks.push(task);
        i = i + 1;
    }
    let ghost tg = tasks@;
    let outs: Vec<(Vec<u32>, usize)> = if nt == 1 {
        let mut tasks = tasks;
        let task = match tasks.pop() {
            Some(t) => t,
            None => { return None; },
        };
        proof { assert(task == tg[0]); }
        let o = task.run();
        let mut v: Vec<(Vec<u32>, usize)> = Vec::with_capacity(1);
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
    let mut sel: Vec<u32> = Vec::new();
    let mut y: usize = 0;
    while y < nt
        invariant
            1 <= nt <= MAX_WORKERS,
            size * nt <= n,
            outs@.len() == nt,
            tg.len() == nt,
            y <= nt,
            forall|z: int| 0 <= z < nt ==> {
                &&& #[trigger] tg[z].post(outs@[z])
                &&& (*tg[z].jobs)@ == jg
                &&& (*tg[z].cols)@ == cg
                &&& tg[z].lo == z * size
                &&& tg[z].hi == if z + 1 == nt { n as int } else { (z + 1) * size }
            },
            bsel_ok(sel@, sel@.len() as int, jg, cg, 0, if y == nt { n as int } else { y * size }),
        decreases nt - y,
    {
        let o = &outs[y].0;
        let c = outs[y].1;
        let ghost lo = tg[y as int].lo as int;
        let ghost hi = tg[y as int].hi as int;
        proof {
            assert(tg[y as int].post(outs@[y as int]));
            assert((y + 1) * size == y * size + size) by (nonlinear_arith);
            assert(y * size <= n) by (nonlinear_arith) requires y < nt, size * nt <= n, size >= 0;
            if y + 1 < nt {
                assert((y + 1) * size <= n) by (nonlinear_arith) requires y + 1 < nt, size * nt <= n, size >= 0;
            }
            assert(lo == y * size);
        }
        let ghost s0 = sel@;
        let k0 = sel.len();
        let mut z: usize = 0;
        while z < c
            invariant
                bsel_ok(o@, c as int, jg, cg, lo, hi),
                bsel_ok(s0, s0.len() as int, jg, cg, 0, lo),
                k0 == s0.len(),
                z <= c,
                sel@.len() == k0 + z,
                forall|q: int| 0 <= q < k0 ==> #[trigger] sel@[q] == s0[q],
                forall|q: int| 0 <= q < z ==> #[trigger] sel@[k0 + q] == o@[q],
            decreases c - z,
        {
            sel.push(o[z]);
            proof {
                assert forall|q: int| 0 <= q < z + 1 implies #[trigger] sel@[k0 + q] == o@[q] by {}
            }
            z = z + 1;
        }
        proof {
            let s = sel@;
            let ln = s.len() as int;
            let nhi = if y + 1 == nt { n as int } else { (y + 1) * size };
            assert(hi == nhi);
            assert forall|q: int| 0 <= q < ln implies 0 <= #[trigger] s[q] < nhi && jobs_ok(jg, cg, s[q] as int) by {
                if q < k0 {
                    assert(s[q] == s0[q]);
                } else {
                    assert(s[k0 + (q - k0)] == o@[q - k0]);
                }
            }
            assert forall|q1: int, q2: int| 0 <= q1 < q2 < ln implies #[trigger] s[q1] < #[trigger] s[q2] by {
                if q2 < k0 {
                    assert(s[q1] == s0[q1] && s[q2] == s0[q2]);
                } else if q1 < k0 {
                    assert(s[q1] == s0[q1]);
                    assert(s[k0 + (q2 - k0)] == o@[q2 - k0]);
                } else {
                    assert(s[k0 + (q1 - k0)] == o@[q1 - k0]);
                    assert(s[k0 + (q2 - k0)] == o@[q2 - k0]);
                }
            }
            assert forall|i2: int| 0 <= i2 < nhi && #[trigger] jobs_ok(jg, cg, i2) implies has_pos(s, ln, i2) by {
                if i2 < lo {
                    assert(has_pos(s0, k0 as int, i2));
                    let q = choose|q: int| 0 <= q < k0 && #[trigger] s0[q] as int == i2;
                    assert(s[q] == s0[q]);
                } else {
                    assert(has_pos(o@, c as int, i2));
                    let q = choose|q: int| 0 <= q < c && #[trigger] o@[q] as int == i2;
                    assert(s[k0 + q] == o@[q]);
                }
            }
        }
        y = y + 1;
    }
    Some(sel)
}

fn sel_of(keep: &Vec<bool>) -> (r: Option<Vec<u32>>)
    ensures
        r matches Some(sel) ==> {
            &&& forall|q: int| 0 <= q < sel@.len() ==> (#[trigger] sel@[q]) < keep@.len() && keep@[sel@[q] as int]
            &&& forall|q1: int, q2: int| 0 <= q1 < q2 < sel@.len() ==> #[trigger] sel@[q1] < #[trigger] sel@[q2]
            &&& forall|i: int| 0 <= i < keep@.len() && #[trigger] keep@[i] ==> has_pos(sel@, sel@.len() as int, i)
        },
{
    let n = keep.len();
    if n > u32::MAX as usize {
        return None;
    }
    let mut sel: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            n == keep@.len(),
            n <= u32::MAX,
            i <= n,
            forall|q: int| 0 <= q < sel@.len() ==> (#[trigger] sel@[q]) < i && keep@[sel@[q] as int],
            forall|q1: int, q2: int| 0 <= q1 < q2 < sel@.len() ==> #[trigger] sel@[q1] < #[trigger] sel@[q2],
            forall|i2: int| 0 <= i2 < i && #[trigger] keep@[i2] ==> has_pos(sel@, sel@.len() as int, i2),
        decreases n - i,
    {
        if keep[i] {
            let ghost s0 = sel@;
            sel.push(i as u32);
            proof {
                assert forall|i2: int| 0 <= i2 < i + 1 && #[trigger] keep@[i2] implies has_pos(sel@, sel@.len() as int, i2) by {
                    if i2 == i {
                        assert(sel@[s0.len() as int] as int == i2);
                    } else {
                        assert(has_pos(s0, s0.len() as int, i2));
                        let q = choose|q: int| 0 <= q < s0.len() && #[trigger] s0[q] as int == i2;
                        assert(sel@[q] == s0[q]);
                    }
                }
            }
        }
        i = i + 1;
    }
    Some(sel)
}

fn gather(rs: &RowSet, sel: &Vec<u32>) -> (r: RowSet)
    requires
        forall|k: int| 0 <= k < rs.ids@.len() ==> (#[trigger] rs.ids@[k])@.len() == rs.n,
        forall|q: int| 0 <= q < sel@.len() ==> (#[trigger] sel@[q]) < rs.n,
    ensures
        r.ids@.len() == rs.ids@.len(),
        r.n == sel@.len(),
        forall|k: int| 0 <= k < rs.ids@.len() ==> (#[trigger] r.ids@[k])@.len() == r.n,
        forall|q: int| 0 <= q < sel@.len() ==> #[trigger] src_tuple(&r, q) == src_tuple(rs, sel@[q] as int),
{
    let n = rs.n;
    let m = sel.len();
    let w = rs.ids.len();
    let mut out: Vec<Vec<u32>> = Vec::with_capacity(w);
    let mut k: usize = 0;
    while k < w
        invariant
            w == rs.ids@.len(),
            n == rs.n,
            m == sel@.len(),
            forall|k2: int| 0 <= k2 < rs.ids@.len() ==> (#[trigger] rs.ids@[k2])@.len() == rs.n,
            forall|q: int| 0 <= q < sel@.len() ==> (#[trigger] sel@[q]) < n,
            k <= w,
            out@.len() == k,
            forall|k2: int| 0 <= k2 < k ==> (#[trigger] out@[k2])@.len() == m,
            forall|k2: int, q: int| 0 <= k2 < k && 0 <= q < m ==> #[trigger] out@[k2]@[q] == rs.ids@[k2]@[sel@[q] as int],
        decreases w - k,
    {
        let col = &rs.ids[k];
        let mut v: Vec<u32> = Vec::with_capacity(m);
        let mut q: usize = 0;
        while q < m
            invariant
                m == sel@.len(),
                col@ == rs.ids@[k as int]@,
                col@.len() == n,
                forall|q2: int| 0 <= q2 < sel@.len() ==> (#[trigger] sel@[q2]) < n,
                q <= m,
                v@.len() == q,
                forall|q2: int| 0 <= q2 < q ==> #[trigger] v@[q2] == col@[sel@[q2] as int],
            decreases m - q,
        {
            v.push(col[sel[q] as usize]);
            q = q + 1;
        }
        let ghost o0 = out@;
        out.push(v);
        proof {
            assert forall|k2: int, q2: int| 0 <= k2 < k + 1 && 0 <= q2 < m implies #[trigger] out@[k2]@[q2] == rs.ids@[k2]@[sel@[q2] as int] by {
                if k2 < k {
                    assert(out@[k2] == o0[k2]);
                }
            }
            assert forall|k2: int| 0 <= k2 < k + 1 implies (#[trigger] out@[k2])@.len() == m by {
                if k2 < k {
                    assert(out@[k2] == o0[k2]);
                }
            }
        }
        k = k + 1;
    }
    let r = RowSet { n: m, ids: out };
    proof {
        assert forall|q: int| 0 <= q < sel@.len() implies #[trigger] src_tuple(&r, q) == src_tuple(rs, sel@[q] as int) by {
            assert(src_tuple(&r, q) =~= src_tuple(rs, sel@[q] as int));
        }
    }
    r
}

/// The positions, increasing, of the tuples of the full tuple list on which every conjunct of `cs` is `True`: one
/// pass of `SelTask`s when every conjunct has a typed job, else `keep_all` (`None`: a failed task or an undecided
/// conjunct).
fn sel_all<'a, 'b>(env: &Env<'a, 'b>, cs: &Vec<&'a EPred>, subs: &Subs<'a>, rs: &RowSet, workers: usize,
    dispatch: &mut Dispatch, Ghost(db): Ghost<Database>) -> (r: Option<Vec<u32>>)
    requires
        1 <= workers <= MAX_WORKERS,
        env_ok(env, db),
        subs_ok(db, env, cs@, subs),
        rowset_wf(db, env.inputs@, rs),
        all_full(db, env.inputs@, rs),
    ensures
        r matches Some(sel) ==> {
            &&& forall|q: int| 0 <= q < sel@.len() ==> (#[trigger] sel@[q]) < rs.n
                    && cs_true(db, env, cs@, src_tuple(rs, sel@[q] as int))
            &&& forall|q1: int, q2: int| 0 <= q1 < q2 < sel@.len() ==> #[trigger] sel@[q1] < #[trigger] sel@[q2]
            &&& forall|i: int| 0 <= i < rs.n && #[trigger] cs_true(db, env, cs@, src_tuple(rs, i)) ==>
                    has_pos(sel@, sel@.len() as int, i)
        },
{
    let nd = cs.len();
    let mut jobs: Vec<SemiJob> = Vec::new();
    let mut colss: Vec<Vec<Vec<u32>>> = Vec::new();
    let ghost mut ts: Seq<int> = Seq::empty();
    let ghost mut kcs: Seq<int> = Seq::empty();
    let mut typed = nd > 0;
    let mut x: usize = 0;
    while x < nd && typed
        invariant
            env_ok(env, db),
            subs_ok(db, env, cs@, subs),
            rowset_wf(db, env.inputs@, rs),
            all_full(db, env.inputs@, rs),
            nd == cs@.len(),
            x <= nd,
            jobs@.len() == x,
            jobs_wf(db, jobs@, colss@, ts, kcs, rs.n as nat),
            forall|q: int| 0 <= q < x ==> #[trigger] job_answers(db, env, rs, jobs@[q], colss@[q]@, view_pred(*cs@[q])),
            typed ==> nd > 0,
        decreases nd - x + (if typed { 1int } else { 0int }),
    {
        let ghost j0 = jobs@;
        let ghost c0 = colss@;
        let ghost ts0 = ts;
        let ghost kcs0 = kcs;
        match typed_job(env, cs, subs, x, rs, Ghost(db)) {
            Some((job, cols, tg, kg)) => {
                jobs.push(job);
                colss.push(cols);
                proof {
                    ts = ts.push(tg@);
                    kcs = kcs.push(kg@);
                    assert forall|q: int| 0 <= q < jobs@.len() implies job_wf(db, #[trigger] jobs@[q], ts[q], kcs[q], colss@[q]@, rs.n as nat) by {
                        if q < j0.len() {
                            assert(jobs@[q] == j0[q] && colss@[q] == c0[q] && ts[q] == ts0[q] && kcs[q] == kcs0[q]);
                        }
                    }
                    assert forall|q: int| 0 <= q < x + 1 implies #[trigger] job_answers(db, env, rs, jobs@[q], colss@[q]@, view_pred(*cs@[q])) by {
                        if q < x {
                            assert(jobs@[q] == j0[q] && colss@[q] == c0[q]);
                        }
                    }
                }
                x = x + 1;
            },
            None => {
                typed = false;
            },
        }
    }
    if typed {
        let ghost jg = jobs@;
        let ghost cg = colss@;
        let n = rs.n;
        let sel = run_sel(jobs, colss, n, workers, dispatch, Ghost(db), Ghost(ts), Ghost(kcs))?;
        proof {
            assert(x == nd);
            assert forall|i: int| 0 <= i < n implies #[trigger] jobs_ok(jg, cg, i) == cs_true(db, env, cs@, src_tuple(rs, i)) by {
                if jobs_ok(jg, cg, i) {
                    assert forall|q: int| 0 <= q < cs@.len() implies #[trigger] conj_true(db, env, src_tuple(rs, i), view_pred(*cs@[q])) by {
                        assert(job_ok(jg[q], cg[q]@, i));
                        assert(job_answers(db, env, rs, jg[q], cg[q]@, view_pred(*cs@[q])));
                    }
                } else {
                    let q = choose|q: int| 0 <= q < jg.len() && !#[trigger] job_ok(jg[q], cg[q]@, i);
                    assert(job_answers(db, env, rs, jg[q], cg[q]@, view_pred(*cs@[q])));
                    assert(!conj_true(db, env, src_tuple(rs, i), view_pred(*cs@[q])));
                }
            }
            assert forall|q: int| 0 <= q < sel@.len() implies (#[trigger] sel@[q]) < rs.n
                && cs_true(db, env, cs@, src_tuple(rs, sel@[q] as int)) by {
                assert(jobs_ok(jg, cg, sel@[q] as int));
            }
            assert forall|i: int| 0 <= i < rs.n && #[trigger] cs_true(db, env, cs@, src_tuple(rs, i)) implies
                has_pos(sel@, sel@.len() as int, i) by {
                assert(jobs_ok(jg, cg, i));
            }
        }
        return Some(sel);
    }
    let keep = keep_all(env, cs, subs, rs, workers, dispatch, Ghost(db))?;
    let sel = sel_of(&keep)?;
    proof {
        assert forall|q: int| 0 <= q < sel@.len() implies (#[trigger] sel@[q]) < rs.n
            && cs_true(db, env, cs@, src_tuple(rs, sel@[q] as int)) by {
            assert(keep@[sel@[q] as int]);
        }
        assert forall|i: int| 0 <= i < rs.n && #[trigger] cs_true(db, env, cs@, src_tuple(rs, i)) implies
            has_pos(sel@, sel@.len() as int, i) by {
            assert(keep@[i]);
        }
    }
    Some(sel)
}

/// `from_block::eval_block`, with the deferrable conjuncts checked after the joins on the full tuples of the others.
pub fn eval_block_d<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: Subs<'a>, workers: usize,
    dispatch: &mut Dispatch, Ghost(db): Ghost<Database>) -> (r: Option<RowSet>)
    requires
        1 <= workers <= MAX_WORKERS,
        env_ok(env, db),
        subs_ok(db, env, conjs@, &subs),
        env.inputs@.len() >= 1,
        conjs_total(db, env, conj_views(conjs@)),
    ensures
        r matches Some(rs) ==> rowset_wf(db, env.inputs@, &rs) && block_exact(db, env, conj_views(conjs@), &rs),
{
    let ghost pv = conj_views(conjs@);
    let nc = conjs.len();
    let n = env.inputs.len();
    let mut d: Vec<bool> = Vec::with_capacity(nc);
    let mut nd: usize = 0;
    let mut j: usize = 0;
    while j < nc
        invariant
            env_ok(env, db),
            subs_ok(db, env, conjs@, &subs),
            nc == conjs@.len(),
            n == env.inputs@.len(),
            j <= nc,
            d@.len() == j,
            nd <= j,
        decreases nc - j,
    {
        let b = n >= 2 && deferrable(env, conjs, &subs, j, Ghost(db));
        d.push(b);
        if b {
            nd = nd + 1;
        }
        j = j + 1;
    }
    if nd == 0 || nd == nc {
        return eval_block(env, conjs, &subs, workers, dispatch, Ghost(db));
    }
    // Split the conjuncts and their plans: kept (`ck`, `ek`) and deferred (`cd`, `ed`).
    let ghost e0 = subs.entries@;
    let mut ents = subs.entries;
    let mut rev: Vec<SubEntry<'a>> = Vec::with_capacity(nc);
    while ents.len() > 0
        invariant
            nc == e0.len(),
            ents@.len() + rev@.len() == nc,
            ents@ == e0.subrange(0, ents@.len() as int),
            forall|i: int| 0 <= i < rev@.len() ==> #[trigger] rev@[i] == e0[nc - 1 - i],
        decreases ents@.len(),
    {
        let ghost r0 = rev@;
        let ghost l0 = ents@.len();
        match ents.pop() {
            Some(e) => {
                rev.push(e);
                proof {
                    assert(e == e0[l0 - 1]);
                    assert forall|i: int| 0 <= i < rev@.len() implies #[trigger] rev@[i] == e0[nc - 1 - i] by {
                        if i < r0.len() {
                            assert(rev@[i] == r0[i]);
                        }
                    }
                }
            },
            None => {},
        }
    }
    let mut ck: Vec<&'a EPred> = Vec::new();
    let mut ek: Vec<SubEntry<'a>> = Vec::new();
    let mut cd: Vec<&'a EPred> = Vec::new();
    let mut ed: Vec<SubEntry<'a>> = Vec::new();
    let ghost mut mk: Seq<int> = Seq::empty();
    let ghost mut md: Seq<int> = Seq::empty();
    let ghost mut pos: Seq<int> = Seq::empty();
    let mut j: usize = 0;
    while j < nc
        invariant
            nc == conjs@.len(),
            nc == e0.len(),
            d@.len() == nc,
            j <= nc,
            rev@.len() == nc - j,
            forall|i: int| 0 <= i < rev@.len() ==> #[trigger] rev@[i] == e0[nc - 1 - i],
            ck@.len() == mk.len(),
            ek@.len() == mk.len(),
            cd@.len() == md.len(),
            ed@.len() == md.len(),
            forall|i: int| 0 <= i < mk.len() ==> 0 <= #[trigger] mk[i] < j && ck@[i] == conjs@[mk[i]] && ek@[i] == e0[mk[i]],
            forall|i: int| 0 <= i < md.len() ==> 0 <= #[trigger] md[i] < j && cd@[i] == conjs@[md[i]] && ed@[i] == e0[md[i]],
            pos.len() == j,
            forall|j2: int| 0 <= j2 < j ==> (d@[j2] ==> 0 <= #[trigger] pos[j2] < cd@.len() && cd@[pos[j2]] == conjs@[j2])
                && (!d@[j2] ==> 0 <= pos[j2] < ck@.len() && ck@[pos[j2]] == conjs@[j2]),
        decreases nc - j,
    {
        let ghost r0 = rev@;
        let e = match rev.pop() {
            Some(e) => e,
            None => { return None; },
        };
        proof {
            assert(e == e0[j as int]);
        }
        if d[j] {
            proof {
                pos = pos.push(cd@.len() as int);
                md = md.push(j as int);
            }
            cd.push(conjs[j]);
            ed.push(e);
        } else {
            proof {
                pos = pos.push(ck@.len() as int);
                mk = mk.push(j as int);
            }
            ck.push(conjs[j]);
            ek.push(e);
        }
        proof {
            assert forall|i: int| 0 <= i < rev@.len() implies #[trigger] rev@[i] == e0[nc - 1 - i] by {
                assert(rev@[i] == r0[i]);
            }
        }
        j = j + 1;
    }
    let subs_k = Subs { entries: ek };
    let subs_d = Subs { entries: ed };
    proof {
        assert forall|i: int| 0 <= i < ck@.len() implies
            sub_entry_ok(db, env, view_pred(*ck@[i]), #[trigger] subs_k.entries@[i]) by {
            assert(sub_entry_ok(db, env, view_pred(*conjs@[mk[i]]), subs.entries@[mk[i]]));
        }
        assert forall|i: int| 0 <= i < ck@.len() implies
            entry_total(db, env, view_pred(*ck@[i]), #[trigger] subs_k.entries@[i]) by {
            assert(entry_total(db, env, view_pred(*conjs@[mk[i]]), subs.entries@[mk[i]]));
        }
        assert forall|i: int| 0 <= i < cd@.len() implies
            sub_entry_ok(db, env, view_pred(*cd@[i]), #[trigger] subs_d.entries@[i]) by {
            assert(sub_entry_ok(db, env, view_pred(*conjs@[md[i]]), subs.entries@[md[i]]));
        }
        assert forall|i: int| 0 <= i < cd@.len() implies
            entry_total(db, env, view_pred(*cd@[i]), #[trigger] subs_d.entries@[i]) by {
            assert(entry_total(db, env, view_pred(*conjs@[md[i]]), subs.entries@[md[i]]));
        }
        assert(subs_ok(db, env, ck@, &subs_k));
        assert(subs_ok(db, env, cd@, &subs_d));
        let kv = conj_views(ck@);
        assert forall|x: int, tup: Seq<u32>| 0 <= x < kv.len() && full_tuple(db, env.inputs@, tup) implies
            #[trigger] eval_pred(db, env_row(db, env, tup), kv[x]) is Ok by {
            assert(kv[x] == pv[mk[x]]);
            assert(eval_pred(db, env_row(db, env, tup), pv[mk[x]]) is Ok);
        }
        assert(conjs_total(db, env, kv));
    }
    let rs = eval_block(env, &ck, &subs_k, workers, dispatch, Ghost(db))?;
    let ghost kv = conj_views(ck@);
    proof {
        assert(block_exact(db, env, kv, &rs));
        assert forall|i: int| 0 <= i < rs.n implies #[trigger] full_tuple(db, env.inputs@, src_tuple(&rs, i)) by {}
        assert(all_full(db, env.inputs@, &rs));
    }
    let sel = sel_all(env, &cd, &subs_d, &rs, workers, dispatch, Ghost(db))?;
    let out = gather(&rs, &sel);
    proof {
        // every tuple of `out` is a tuple of `rs` on which the deferred conjuncts hold
        assert forall|q: int| 0 <= q < out.n implies #[trigger] full_tuple(db, env.inputs@, src_tuple(&out, q))
            && all_true(db, env, src_tuple(&out, q), pv) by {
            let r = sel@[q] as int;
            let t = src_tuple(&rs, r);
            assert(src_tuple(&out, q) == t);
            assert(full_tuple(db, env.inputs@, t));
            assert(all_true(db, env, t, kv));
            assert(cs_true(db, env, cd@, t));
            assert forall|j2: int| 0 <= j2 < pv.len() implies #[trigger] conj_true(db, env, t, pv[j2]) by {
                if d@[j2] {
                    assert(cd@[pos[j2]] == conjs@[j2]);
                    assert(conj_true(db, env, t, view_pred(*cd@[pos[j2]])));
                } else {
                    assert(ck@[pos[j2]] == conjs@[j2]);
                    assert(kv[pos[j2]] == view_pred(*ck@[pos[j2]]));
                    assert(conj_true(db, env, t, kv[pos[j2]]));
                }
            }
        }
        assert forall|q1: int, q2: int| 0 <= q1 < out.n && 0 <= q2 < out.n && q1 != q2 implies
            #[trigger] src_tuple(&out, q1) != #[trigger] src_tuple(&out, q2) by {
            assert(src_tuple(&out, q1) == src_tuple(&rs, sel@[q1] as int));
            assert(src_tuple(&out, q2) == src_tuple(&rs, sel@[q2] as int));
            if q1 < q2 {
                assert(sel@[q1] < sel@[q2]);
            } else {
                assert(sel@[q2] < sel@[q1]);
            }
        }
        assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) && #[trigger] all_true(db, env, tup, pv) implies
            exists|q: int| 0 <= q < out.n && #[trigger] src_tuple(&out, q) == tup by {
            assert forall|x: int| 0 <= x < kv.len() implies #[trigger] conj_true(db, env, tup, kv[x]) by {
                assert(kv[x] == pv[mk[x]]);
                assert(conj_true(db, env, tup, pv[mk[x]]));
            }
            assert(all_true(db, env, tup, kv));
            let r = choose|r: int| 0 <= r < rs.n && #[trigger] src_tuple(&rs, r) == tup;
            assert forall|x: int| 0 <= x < cd@.len() implies #[trigger] conj_true(db, env, tup, view_pred(*cd@[x])) by {
                assert(pv[md[x]] == view_pred(*cd@[x]));
                assert(conj_true(db, env, tup, pv[md[x]]));
            }
            assert(cs_true(db, env, cd@, src_tuple(&rs, r)));
            assert(has_pos(sel@, sel@.len() as int, r));
            let q = choose|q: int| 0 <= q < sel@.len() && #[trigger] sel@[q] as int == r;
            assert(src_tuple(&out, q) == tup);
        }
        assert(block_exact(db, env, pv, &out));
        assert forall|q: int| 0 <= q < out.n implies tuple_ok(db, env.inputs@, #[trigger] src_tuple(&out, q)) by {
            assert(src_tuple(&out, q) == src_tuple(&rs, sel@[q] as int));
        }
        assert(rowset_wf(db, env.inputs@, &out));
    }
    Some(out)
}

} // verus!
