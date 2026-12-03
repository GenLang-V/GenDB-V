//! A conjunct with a subquery plan (`subquery_conjunct_plans::SubEntry`) over a whole list of full tuples at once: `sub_mask` returns
//! whether the conjunct is `True` on each tuple. A lazy EXISTS / NOT EXISTS scan with a typed form (`subquery_conjunct_plans::TyScan`)
//! whose outer values are typed columns of base inputs (or constants) runs on worker tasks: each task walks, for
//! its tuples, the outer key's bucket of the inner key index and checks the compiled rest and the residuals on
//! typed keys (`semi_has_at`, `no_unwind`); the task's result is stated on those keys (`job_has`) and related to
//! the conjunct's SQL outcome on the calling thread (`lemma_job_has`). Every other plan is evaluated tuple by
//! tuple with `subquery_plans::ev_conj`.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::scalar::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::exec::ast::*;
use crate::agent::values::sql_values::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::storage_access::base_tables::*;
use crate::agent::storage_access::key_indexes::*;
use crate::agent::subqueries::subquery_plans::{okey, ev_conj};
use crate::agent::storage_access::typed_column_reads::*;
use crate::flat_tables::TABLE_COUNT;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::work::put;
use crate::agent::planning::subquery_conjunct_plans::{
    IxScan, SubEntry, Subs, TyScan, cmp3, conjs_true, ix_has, ixsemi_ok, resid_cmps_true, scan_match, scan_row_ok,
    scan_wf, sub_entry_ok, subs_ok, ty_ok
};

verus! {

// ------------------------------------------------------------------------------------------- outer values

/// Where a task reads an outer value: a typed column of a base input whose ids are `cols[slot]`, a constant key,
/// or NULL.
#[derive(Clone, Copy)]
pub enum OSrc {
    Col { slot: usize, col: TyCol },
    Key(i128),
    Null,
}

pub open spec fn osrc_val(s: OSrc, f: TyFam, cols: Seq<Vec<u32>>, i: int) -> Val {
    match s {
        OSrc::Col { slot, col } => ty_val(col, cols[slot as int]@[i] as int),
        OSrc::Key(k) => kval(f, k as int),
        OSrc::Null => Val::Null,
    }
}

/// The key of the outer value of tuple `i` (`None`: NULL).
pub open spec fn osrc_key(s: OSrc, cols: Seq<Vec<u32>>, i: int) -> Option<int> {
    match s {
        OSrc::Col { slot, col } => Some(ty_raw(col.data, cols[slot as int]@[i] as int)),
        OSrc::Key(k) => Some(k as int),
        OSrc::Null => None,
    }
}

pub open spec fn osrc_wf(s: OSrc, f: TyFam, cols: Seq<Vec<u32>>, n: nat) -> bool {
    match s {
        OSrc::Col { slot, col } => {
            &&& slot < cols.len()
            &&& cols[slot as int]@.len() == n
            &&& tycol_wf(col)
            &&& col.fam == f
            &&& forall|i: int| 0 <= i < n ==> (#[trigger] cols[slot as int]@[i]) < col.n
        },
        _ => true,
    }
}

/// The source's keys fit `i64` (an integer outer key).
pub open spec fn osrc_i64(s: OSrc) -> bool {
    match s {
        OSrc::Col { slot, col } => !(col.data is W128),
        OSrc::Key(k) => i64::MIN <= k <= i64::MAX,
        OSrc::Null => false,
    }
}

pub fn osrc_get(s: &OSrc, cols: &Vec<Vec<u32>>, i: usize, Ghost(f): Ghost<TyFam>, Ghost(n): Ghost<nat>) -> (r: Option<i128>)
    requires
        osrc_wf(*s, f, cols@, n),
        i < n,
    ensures
        r matches Some(k) ==> osrc_key(*s, cols@, i as int) == Some(k as int),
        r is None ==> osrc_key(*s, cols@, i as int) is None,
    no_unwind
{
    match s {
        OSrc::Col { slot, col } => {
            let id = cols[*slot][i] as usize;
            Some(ty_get(col, id))
        },
        OSrc::Key(k) => Some(*k),
        OSrc::Null => None,
    }
}

pub proof fn lemma_osrc_val(s: OSrc, f: TyFam, cols: Seq<Vec<u32>>, i: int, n: nat)
    requires osrc_wf(s, f, cols, n),
    ensures
        osrc_key(s, cols, i) matches Some(k) ==> osrc_val(s, f, cols, i) == kval(f, k),
        osrc_key(s, cols, i) is None ==> osrc_val(s, f, cols, i) is Null,
{
}

// ------------------------------------------------------------------------------------------- the semi-join job

/// A lazy EXISTS scan over many tuples: the inner key index `kix` (of table rows `ni`), the outer key source, the
/// residuals (inner column `rcols[q]`, outer source `osrc[q]`, operator, flip) and the compiled rest `chks`.
pub struct SemiJob {
    pub kix: KIx,
    pub okey: OSrc,
    pub osrc: Vec<OSrc>,
    pub rcols: Vec<TyCol>,
    pub rops: Vec<CmpOp>,
    pub rfl: Vec<bool>,
    pub chks: Vec<TyChk>,
    pub ni: usize,
    pub neg: bool,
}

pub open spec fn job_wf(db: Database, job: SemiJob, t: int, kc: int, cols: Seq<Vec<u32>>, n: nat) -> bool {
    &&& 0 <= t < db.tables.len()
    &&& kix_ok(job.kix, db.tables[t], kc)
    &&& job.ni == db.tables[t].len()
    &&& osrc_wf(job.okey, TyFam::Int, cols, n)
    &&& osrc_i64(job.okey)
    &&& job.osrc@.len() == job.rcols@.len()
    &&& job.rops@.len() == job.rcols@.len()
    &&& job.rfl@.len() == job.rcols@.len()
    &&& forall|q: int| 0 <= q < job.rcols@.len() ==> tycol_wf(#[trigger] job.rcols@[q]) && job.rcols@[q].n == job.ni
            && osrc_wf(job.osrc@[q], job.rcols@[q].fam, cols, n)
    &&& chks_wf(job.chks@, job.ni as nat)
}

pub open spec fn okey_of(job: SemiJob, cols: Seq<Vec<u32>>, i: int) -> int {
    osrc_key(job.okey, cols, i)->Some_0
}

/// Residual `q` holds between inner row `rid` and tuple `i` (false when the outer value is NULL).
pub open spec fn jres_holds(job: SemiJob, cols: Seq<Vec<u32>>, i: int, rid: int, q: int) -> bool {
    match osrc_key(job.osrc@[q], cols, i) {
        Some(ok) => {
            let iv = ty_raw(job.rcols@[q].data, rid);
            if job.rfl@[q] { key_cmp(job.rops@[q], ok, iv) } else { key_cmp(job.rops@[q], iv, ok) }
        },
        None => false,
    }
}

pub open spec fn tmatch(job: SemiJob, cols: Seq<Vec<u32>>, i: int, rid: int) -> bool {
    &&& chks_hold(job.chks@, rid)
    &&& forall|q: int| 0 <= q < job.rcols@.len() ==> #[trigger] jres_holds(job, cols, i, rid, q)
}

/// Some row of tuple `i`'s outer key bucket matches it.
pub open spec fn job_has(job: SemiJob, cols: Seq<Vec<u32>>, i: int) -> bool {
    let (b, e) = kbounds(job.kix, okey_of(job, cols, i));
    exists|p: int| b <= p < e && #[trigger] tmatch(job, cols, i, kix_row(job.kix, p))
}

pub fn semi_has_at(job: &SemiJob, cols: &Vec<Vec<u32>>, i: usize, Ghost(db): Ghost<Database>, Ghost(t): Ghost<int>,
    Ghost(kc): Ghost<int>, Ghost(n): Ghost<nat>) -> (r: bool)
    requires
        job_wf(db, *job, t, kc, cols@, n),
        i < n,
    ensures
        r == job_has(*job, cols@, i as int),
    no_unwind
{
    let ghost rows = db.tables[t];
    let xk = match osrc_get(&job.okey, cols, i, Ghost(TyFam::Int), Ghost(n)) {
        Some(k) => k,
        None => { return false; },
    };
    proof {
        match job.okey {
            OSrc::Col { slot, col } => {
                assert(cols@[slot as int]@[i as int] < col.n);
            },
            _ => {},
        }
        assert(i64::MIN <= xk <= i64::MAX);
    }
    let x = xk as i64;
    let (b, e) = kix_range(&job.kix, x, Ghost(rows), Ghost(kc));
    let nr = job.rcols.len();
    let mut p = b;
    while p < e
        invariant
            job_wf(db, *job, t, kc, cols@, n),
            rows == db.tables[t],
            i < n,
            x as int == okey_of(*job, cols@, i as int),
            kix_facts(job.kix, rows, kc, x as int),
            (b as int, e as int) == kbounds(job.kix, x as int),
            nr == job.rcols@.len(),
            b <= p <= e,
            forall|p2: int| b <= p2 < p ==> !#[trigger] tmatch(*job, cols@, i as int, kix_row(job.kix, p2)),
        decreases e - p,
    {
        let rid = kix_row_exec(&job.kix, p);
        proof {
            assert(0 <= kix_row(job.kix, p as int) < rows.len());
        }
        let mut ok = chks_eval(&job.chks, rid, Ghost(job.ni as nat));
        let mut q: usize = 0;
        while q < nr && ok
            invariant
                job_wf(db, *job, t, kc, cols@, n),
                i < n,
                rid < job.ni,
                nr == job.rcols@.len(),
                q <= nr,
                ok ==> chks_hold(job.chks@, rid as int),
                ok ==> forall|y: int| 0 <= y < q ==> #[trigger] jres_holds(*job, cols@, i as int, rid as int, y),
                !ok ==> !tmatch(*job, cols@, i as int, rid as int),
            decreases nr - q + (if ok { 1int } else { 0int }),
        {
            proof {
                assert(tycol_wf(job.rcols@[q as int]) && job.rcols@[q as int].n == job.ni);
                assert(osrc_wf(job.osrc@[q as int], job.rcols@[q as int].fam, cols@, n));
            }
            let h = match osrc_get(&job.osrc[q], cols, i, Ghost(job.rcols@[q as int].fam), Ghost(n)) {
                Some(okv) => {
                    let iv = ty_get(&job.rcols[q], rid);
                    if job.rfl[q] { key_cmp_exec(job.rops[q], okv, iv) } else { key_cmp_exec(job.rops[q], iv, okv) }
                },
                None => false,
            };
            if !h {
                proof {
                    assert(!jres_holds(*job, cols@, i as int, rid as int, q as int));
                }
                ok = false;
            } else {
                q = q + 1;
            }
        }
        if ok {
            proof {
                assert(tmatch(*job, cols@, i as int, kix_row(job.kix, p as int)));
            }
            return true;
        }
        p = p + 1;
    }
    false
}

/// Loads of tuple `i`'s outer values, summed (the value has no meaning): called over the next tuples of a task,
/// their loads overlap, so the later walks of their buckets find the outer values in cache.
pub fn touch_outer(job: &SemiJob, cols: &Vec<Vec<u32>>, i: usize, Ghost(db): Ghost<Database>, Ghost(t): Ghost<int>,
    Ghost(kc): Ghost<int>, Ghost(n): Ghost<nat>) -> (r: u64)
    requires
        job_wf(db, *job, t, kc, cols@, n),
        i < n,
    no_unwind
{
    let mut s: u64 = match osrc_get(&job.okey, cols, i, Ghost(TyFam::Int), Ghost(n)) {
        Some(k) => k as u64,
        None => 0,
    };
    let nr = job.osrc.len();
    let mut q: usize = 0;
    while q < nr
        invariant
            job_wf(db, *job, t, kc, cols@, n),
            i < n,
            nr == job.osrc@.len(),
            q <= nr,
        decreases nr - q,
    {
        proof {
            assert(osrc_wf(job.osrc@[q as int], job.rcols@[q as int].fam, cols@, n));
        }
        match osrc_get(&job.osrc[q], cols, i, Ghost(job.rcols@[q as int].fam), Ghost(n)) {
            Some(k) => { s = s.wrapping_add(k as u64); },
            None => {},
        }
        q = q + 1;
    }
    s
}

/// Loads of every column the job reads at the first row of tuple `i`'s bucket, summed (no meaning; see
/// `touch_outer`).
pub fn touch_bucket(job: &SemiJob, cols: &Vec<Vec<u32>>, i: usize, Ghost(db): Ghost<Database>, Ghost(t): Ghost<int>,
    Ghost(kc): Ghost<int>, Ghost(n): Ghost<nat>) -> (r: u64)
    requires
        job_wf(db, *job, t, kc, cols@, n),
        i < n,
    no_unwind
{
    let ghost rows = db.tables[t];
    let xk = match osrc_get(&job.okey, cols, i, Ghost(TyFam::Int), Ghost(n)) {
        Some(k) => k,
        None => { return 0; },
    };
    proof {
        match job.okey {
            OSrc::Col { slot, col } => {
                assert(cols@[slot as int]@[i as int] < col.n);
            },
            _ => {},
        }
        assert(i64::MIN <= xk <= i64::MAX);
    }
    let x = xk as i64;
    let (b, e) = kix_range(&job.kix, x, Ghost(rows), Ghost(kc));
    if b >= e {
        return 0;
    }
    let rid = kix_row_exec(&job.kix, b);
    proof {
        assert(0 <= kix_row(job.kix, b as int) < rows.len());
    }
    let mut s: u64 = 0;
    let nr = job.rcols.len();
    let mut q: usize = 0;
    while q < nr
        invariant
            job_wf(db, *job, t, kc, cols@, n),
            rid < job.ni,
            nr == job.rcols@.len(),
            q <= nr,
        decreases nr - q,
    {
        proof {
            assert(tycol_wf(job.rcols@[q as int]) && job.rcols@[q as int].n == job.ni);
        }
        s = s.wrapping_add(ty_get(&job.rcols[q], rid) as u64);
        q = q + 1;
    }
    let nk = job.chks.len();
    let mut k: usize = 0;
    while k < nk
        invariant
            job_wf(db, *job, t, kc, cols@, n),
            rid < job.ni,
            nk == job.chks@.len(),
            k <= nk,
        decreases nk - k,
    {
        proof {
            assert(chk_wf(job.chks@[k as int], job.ni as nat));
        }
        let ch = &job.chks[k];
        s = s.wrapping_add(side_get(&ch.a, rid, Ghost(ch.fam), Ghost(job.ni as nat)) as u64);
        s = s.wrapping_add(side_get(&ch.b, rid, Ghost(ch.fam), Ghost(job.ni as nat)) as u64);
        k = k + 1;
    }
    s
}

// ------------------------------------------------------------------------------------------- worker tasks

/// The tuples `lo .. hi` of a semi-join job.
pub struct SemiTask {
    pub job: Arc<SemiJob>,
    pub cols: Arc<Vec<Vec<u32>>>,
    pub lo: usize,
    pub hi: usize,
    pub n: usize,
    pub out: Vec<bool>,
    pub db: Ghost<Database>,
    pub t: Ghost<int>,
    pub kc: Ghost<int>,
}

impl WorkerTask for SemiTask {
    type Output = Vec<bool>;

    open spec fn pre(&self) -> bool {
        &&& job_wf(self.db@, *self.job, self.t@, self.kc@, (*self.cols)@, self.n as nat)
        &&& self.lo <= self.hi <= self.n
        &&& self.out@.len() == self.hi - self.lo
    }

    open spec fn post(&self, o: Vec<bool>) -> bool {
        &&& o@.len() == self.hi - self.lo
        &&& forall|i: int| self.lo <= i < self.hi ==>
                #[trigger] o@[i - self.lo] == (job_has(*self.job, (*self.cols)@, i) != self.job.neg)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (o: Vec<bool>) {
        let SemiTask { job, cols, lo, hi, n, out, db, t, kc } = self;
        let mut out = out;
        let jr: &SemiJob = &*job;
        let cr: &Vec<Vec<u32>> = &*cols;
        let mut i = lo;
        while i < hi
            invariant
                job_wf(db@, *jr, t@, kc@, cr@, n as nat),
                lo <= i <= hi <= n,
                out@.len() == hi - lo,
                forall|y: int| lo <= y < i ==> #[trigger] out@[y - lo] == (job_has(*jr, cr@, y) != jr.neg),
            decreases hi - i,
        {
            let h = semi_has_at(jr, cr, i, db, t, kc, Ghost(n as nat));
            let ghost before = out@;
            put(&mut out, i - lo, h != jr.neg);
            proof {
                assert forall|y: int| lo <= y < i + 1 implies #[trigger] out@[y - lo] == (job_has(*jr, cr@, y) != jr.neg) by {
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


// ------------------------------------------------------------------------------------------- outer sources

pub open spec fn cols_ok(cols: Seq<Vec<u32>>, need: Seq<usize>, rs: &RowSet) -> bool {
    &&& cols.len() == need.len()
    &&& forall|s: int| 0 <= s < need.len() ==> (#[trigger] need[s]) < rs.ids@.len() && cols[s]@ == rs.ids@[need[s] as int]@
}

pub open spec fn all_full<'a>(db: Database, inputs: Seq<Input<'a>>, rs: &RowSet) -> bool {
    forall|i: int| 0 <= i < rs.n ==> #[trigger] full_tuple(db, inputs, src_tuple(rs, i))
}

pub fn input_of<'a, 'b>(env: &Env<'a, 'b>, o: usize, Ghost(db): Ghost<Database>) -> (r: Option<usize>)
    requires env_ok(env, db),
    ensures
        r matches Some(k) ==> env.ctx@.len() <= o < env.ctx@.len() + env.posmap@.len()
            && k == env.posmap@[o - env.ctx@.len()].0 && k < env.inputs@.len(),
{
    let c = env.ctx.len();
    if o < c || o - c >= env.posmap.len() {
        return None;
    }
    proof { assert(posmap_ok(env.posmap@, env.inputs@)); }
    Some(env.posmap[o - c].0)
}

fn add_need(need: &mut Vec<usize>, k: usize)
    ensures
        final(need)@.len() >= old(need)@.len(),
        forall|s: int| 0 <= s < old(need)@.len() ==> #[trigger] final(need)@[s] == old(need)@[s],
        final(need)@.contains(k),
        forall|s: int| 0 <= s < final(need)@.len() ==> (#[trigger] final(need)@[s] == k || old(need)@.contains(final(need)@[s])),
{
    let n = need.len();
    let mut s: usize = 0;
    while s < n
        invariant n == need@.len(), s <= n, need@ == old(need)@,
            forall|y: int| 0 <= y < s ==> need@[y] != k,
        decreases n - s,
    {
        if need[s] == k {
            proof { assert(need@.contains(k)); }
            return;
        }
        s = s + 1;
    }
    need.push(k);
    proof {
        assert(need@[n as int] == k);
        assert forall|y: int| 0 <= y < need@.len() implies (#[trigger] need@[y] == k || old(need)@.contains(need@[y])) by {
            if y < n { assert(old(need)@[y] == need@[y]); }
        }
    }
}

fn slot_of(need: &Vec<usize>, k: usize) -> (r: Option<usize>)
    ensures r matches Some(s) ==> s < need@.len() && need@[s as int] == k,
{
    let n = need.len();
    let mut s: usize = 0;
    while s < n
        invariant n == need@.len(), s <= n,
        decreases n - s,
    {
        if need[s] == k {
            return Some(s);
        }
        s = s + 1;
    }
    None
}

pub fn copy_cols(rs: &RowSet, need: &Vec<usize>) -> (r: Option<Vec<Vec<u32>>>)
    ensures r matches Some(cols) ==> cols_ok(cols@, need@, rs),
{
    let m = need.len();
    let mut cols: Vec<Vec<u32>> = Vec::with_capacity(m);
    let mut s: usize = 0;
    while s < m
        invariant
            m == need@.len(),
            s <= m,
            cols@.len() == s,
            forall|y: int| 0 <= y < s ==> (#[trigger] need@[y]) < rs.ids@.len() && cols@[y]@ == rs.ids@[need@[y] as int]@,
        decreases m - s,
    {
        let k = need[s];
        if k >= rs.ids.len() {
            return None;
        }
        let src = &rs.ids[k];
        let mut v: Vec<u32> = Vec::with_capacity(src.len());
        v.extend_from_slice(src.as_slice());
        proof {
            assert forall|j: int| 0 <= j < src@.len() implies #[trigger] v@[j] == src@[j] by {
                assert(vstd::pervasive::cloned::<u32>(src@[j], v@[j]));
            }
            assert(v@ =~= src@);
        }
        cols.push(v);
        s = s + 1;
    }
    Some(cols)
}

/// The outer source of environment position `o` in family `f` (`None`: no typed form): a typed column of a base
/// input listed in `need` (ids in `cols`), or the context value.
pub fn osrc_of<'a, 'b>(env: &Env<'a, 'b>, rs: &RowSet, o: usize, f: TyFam, cols: &Vec<Vec<u32>>, need: &Vec<usize>,
    Ghost(db): Ghost<Database>) -> (r: Option<OSrc>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, rs),
        all_full(db, env.inputs@, rs),
        cols_ok(cols@, need@, rs),
    ensures
        r matches Some(s) ==> osrc_wf(s, f, cols@, rs.n as nat) && forall|i: int| 0 <= i < rs.n ==>
            o < env_row(db, env, #[trigger] src_tuple(rs, i)).len()
            && env_row(db, env, src_tuple(rs, i))[o as int] == osrc_val(s, f, cols@, i),
{
    let c = env.ctx.len();
    if o < c {
        let v = env.ctx[o];
        let s = match sval_key(v, f) {
            Some(Some(k)) => OSrc::Key(k),
            Some(None) => OSrc::Null,
            None => { return None; },
        };
        proof {
            assert forall|i: int| 0 <= i < rs.n implies o < env_row(db, env, #[trigger] src_tuple(rs, i)).len()
                && env_row(db, env, src_tuple(rs, i))[o as int] == osrc_val(s, f, cols@, i) by {
                let tup = src_tuple(rs, i);
                assert(svals_view(env.ctx@)[o as int] == env.ctx@[o as int]@);
                assert(env_row(db, env, tup)[o as int] == svals_view(env.ctx@)[o as int]);
            }
        }
        return Some(s);
    }
    let k = match input_of(env, o, Ghost(db)) {
        Some(k) => k,
        None => { return None; },
    };
    let col = env.posmap[o - c].1;
    let t = match &env.inputs[k] {
        Input::Base(t) => *t,
        Input::Mat(_) => { return None; },
    };
    proof {
        assert(inputs_wf(db, env.inputs@));
        assert(input_wf(db, &env.inputs@[k as int]));
        assert(posmap_ok(env.posmap@, env.inputs@));
        assert(col < input_width(&env.inputs@[k as int]));
    }
    let tc = match ty_col(env.tabs, t, col, Ghost(db)) {
        Some(tc) => tc,
        None => { return None; },
    };
    if !fam_eq(tc.fam, f) {
        return None;
    }
    let slot = match slot_of(need, k) {
        Some(s) => s,
        None => { return None; },
    };
    let s = OSrc::Col { slot, col: tc };
    proof {
        assert(cols@[slot as int]@ == rs.ids@[k as int]@);
        assert forall|i: int| 0 <= i < rs.n implies (#[trigger] cols@[slot as int]@[i]) < tc.n by {
            let tup = src_tuple(rs, i);
            assert(full_tuple(db, env.inputs@, tup));
            assert(tup[k as int] < input_len(db, &env.inputs@[k as int]));
        }
        assert forall|i: int| 0 <= i < rs.n implies o < env_row(db, env, #[trigger] src_tuple(rs, i)).len()
            && env_row(db, env, src_tuple(rs, i))[o as int] == osrc_val(s, f, cols@, i) by {
            let tup = src_tuple(rs, i);
            assert(full_tuple(db, env.inputs@, tup));
            assert(tuple_ok(db, env.inputs@, tup));
            crate::agent::relations::conjunct_reads::lemma_env_col(db, env, tup, o as int);
            assert(tup[k as int] < input_len(db, &env.inputs@[k as int]));
            assert(tup[k as int] != NULL_ID);
            assert(slot_row(db, &env.inputs@[k as int], tup[k as int]) == db.tables[t as int][tup[k as int] as int]);
            assert(cols@[slot as int]@[i] == tup[k as int]);
            assert(ty_val(tc, tup[k as int] as int) == db.tables[t as int][tup[k as int] as int][col as int]);
        }
    }
    Some(s)
}

// ------------------------------------------------------------------------------------------- the semi-join job over a list

pub open spec fn job_of<'c>(job: SemiJob, sc: IxScan<'c>, ty: TyScan, neg: bool) -> bool {
    &&& job.kix == sc.kix
    &&& job.rcols@ == ty.rcols@
    &&& job.rops@ == sc.rops@
    &&& job.rfl@ == sc.rfl@
    &&& job.chks@ == ty.chks@
    &&& job.ni == ty.n
    &&& job.neg == neg
}

pub proof fn lemma_job_has<'c>(db: Database, sc: IxScan<'c>, ty: TyScan, job: SemiJob, cols: Seq<Vec<u32>>, n: nat, i: int,
    row: Row)
    requires
        scan_wf(db, sc),
        ty_ok(db, sc, ty),
        scan_row_ok(sc, row),
        job_of(job, sc, ty, job.neg),
        job_wf(db, job, sc.t as int, sc.kpos - sc.ctx2@.len(), cols, n),
        0 <= i < n,
        row[sc.opos as int] == osrc_val(job.okey, TyFam::Int, cols, i),
        forall|q: int| 0 <= q < sc.rops@.len() ==> #[trigger] row[sc.ros@[q] as int] == osrc_val(job.osrc@[q], job.rcols@[q].fam, cols, i),
    ensures
        job_has(job, cols, i) == ix_has(db, sc, row),
{
    let t = sc.t as int;
    let rows = db.tables[t];
    let hi = sc.ctx2@.len();
    let kc = sc.kpos - hi;
    let c2 = svals_view(sc.ctx2@);
    let rv = conj_views(sc.rest@);
    let f = scan_match(db, sc, row);
    lemma_osrc_val(job.okey, TyFam::Int, cols, i, n);
    let x = okey_of(job, cols, i);
    assert(row[sc.opos as int] == Val::Int(x));
    assert(kix_facts(sc.kix, rows, kc, x));
    let (b, e) = kbounds(sc.kix, x);
    // Typed match of a row of the bucket is the scan's match.
    assert forall|rid: int| 0 <= rid < rows.len() && rows[rid][kc] == Val::Int(x) implies
        #[trigger] tmatch(job, cols, i, rid) == f(rows[rid]) by {
        let r = rows[rid];
        assert(chks_hold(job.chks@, rid) == conjs_true(db, c2 + r, rv)) by {
            if chks_hold(job.chks@, rid) {
                assert forall|k: int| 0 <= k < rv.len() implies #[trigger] eval_pred(db, c2 + r, rv[k]) == Ok::<Truth, SqlError>(Truth::True) by {
                    assert(chk_holds(ty.chks@[k], rid));
                }
            }
            if conjs_true(db, c2 + r, rv) {
                assert forall|k: int| 0 <= k < job.chks@.len() implies #[trigger] chk_holds(job.chks@[k], rid) by {
                    assert(eval_pred(db, c2 + r, rv[k]) == Ok::<Truth, SqlError>(Truth::True));
                    assert(eval_pred(db, c2 + r, rv[k]) == Ok::<Truth, SqlError>(truth_of(chk_holds(ty.chks@[k], rid))));
                }
            }
        }
        assert forall|q: int| 0 <= q < sc.rops@.len() implies #[trigger] jres_holds(job, cols, i, rid, q) ==
            (cmp3(sc.rops@[q], r[sc.ris@[q] - row.len()], row[sc.ros@[q] as int], sc.rfl@[q]) == Ok::<Truth, SqlError>(Truth::True)) by {
            let fq = job.rcols@[q].fam;
            assert(osrc_wf(job.osrc@[q], fq, cols, n));
            lemma_osrc_val(job.osrc@[q], fq, cols, i, n);
            assert(tycol_of(db, ty.rcols@[q], t, sc.ris@[q] - hi));
            assert(ty_val(job.rcols@[q], rid) == r[sc.ris@[q] - hi]);
            let iv = ty_raw(job.rcols@[q].data, rid);
            match osrc_key(job.osrc@[q], cols, i) {
                Some(ok) => {
                    lemma_kval_cmp(fq, sc.rops@[q], iv, ok);
                    lemma_kval_cmp(fq, sc.rops@[q], ok, iv);
                },
                None => {
                    assert(row[sc.ros@[q] as int] is Null);
                },
            }
        }
        assert((forall|q: int| 0 <= q < job.rcols@.len() ==> #[trigger] jres_holds(job, cols, i, rid, q))
            == resid_cmps_true(sc.rops@, sc.ris@, sc.ros@, sc.rfl@, row, r)) by {
            if forall|q: int| 0 <= q < job.rcols@.len() ==> #[trigger] jres_holds(job, cols, i, rid, q) {
                assert forall|q: int| 0 <= q < sc.rops@.len() implies #[trigger] cmp3(sc.rops@[q], r[sc.ris@[q] - row.len()],
                    row[sc.ros@[q] as int], sc.rfl@[q]) == Ok::<Truth, SqlError>(Truth::True) by {
                    assert(jres_holds(job, cols, i, rid, q));
                }
            }
            if resid_cmps_true(sc.rops@, sc.ris@, sc.ros@, sc.rfl@, row, r) {
                assert forall|q: int| 0 <= q < job.rcols@.len() implies #[trigger] jres_holds(job, cols, i, rid, q) by {
                    assert(cmp3(sc.rops@[q], r[sc.ris@[q] - row.len()], row[sc.ros@[q] as int], sc.rfl@[q]) == Ok::<Truth, SqlError>(Truth::True));
                }
            }
        }
    }
    if job_has(job, cols, i) {
        let p = choose|p: int| b <= p < e && #[trigger] tmatch(job, cols, i, kix_row(job.kix, p));
        let rid = kix_row(sc.kix, p);
        assert(0 <= rid < rows.len() && rows[rid][kc] == Val::Int(x));
        assert(f(rows[rid]));
        assert(scan_match(db, sc, row)(db.tables[t][rid]));
    }
    if ix_has(db, sc, row) {
        let j = choose|j: int| 0 <= j < rows.len() && #[trigger] scan_match(db, sc, row)(db.tables[t][j]);
        assert(f(rows[j]));
        assert(rows[j][kc] == Val::Int(x));
        let p = choose|p: int| b <= p < e && #[trigger] kix_row(sc.kix, p) == j;
        assert(tmatch(job, cols, i, kix_row(job.kix, p)));
    }
}

/// The semi-join job of a lazy EXISTS scan with a typed form over the tuple list (`None`: an outer value without a
/// typed source), with the copied id columns.
fn semi_job<'a, 'b, 'c>(env: &Env<'a, 'b>, rs: &RowSet, sc: &IxScan<'c>, ty: &TyScan, neg: bool, Ghost(db): Ghost<Database>)
    -> (r: Option<(SemiJob, Vec<Vec<u32>>)>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, rs),
        all_full(db, env.inputs@, rs),
        scan_wf(db, *sc),
        ty_ok(db, *sc, *ty),
    ensures
        r matches Some((job, cols)) ==> {
            &&& job_of(job, *sc, *ty, neg)
            &&& job_wf(db, job, sc.t as int, sc.kpos - sc.ctx2@.len(), cols@, rs.n as nat)
            &&& forall|i: int| 0 <= i < rs.n ==> sc.opos < env_row(db, env, #[trigger] src_tuple(rs, i)).len()
                    && env_row(db, env, src_tuple(rs, i))[sc.opos as int] == osrc_val(job.okey, TyFam::Int, cols@, i)
            &&& forall|i: int, q: int| 0 <= i < rs.n && 0 <= q < sc.rops@.len() ==>
                    sc.ros@[q] < env_row(db, env, #[trigger] src_tuple(rs, i)).len()
                    && #[trigger] env_row(db, env, src_tuple(rs, i))[sc.ros@[q] as int] == osrc_val(job.osrc@[q], job.rcols@[q].fam, cols@, i)
        },
{
    let nr = sc.rops.len();
    let mut need: Vec<usize> = Vec::new();
    match input_of(env, sc.opos, Ghost(db)) {
        Some(k) => { add_need(&mut need, k); },
        None => {},
    }
    let mut q: usize = 0;
    while q < nr
        invariant env_ok(env, db), nr == sc.rops@.len(), sc.ros@.len() == nr, q <= nr,
        decreases nr - q,
    {
        match input_of(env, sc.ros[q], Ghost(db)) {
            Some(k) => { add_need(&mut need, k); },
            None => {},
        }
        q = q + 1;
    }
    let cols = copy_cols(rs, &need)?;
    let okey = osrc_of(env, rs, sc.opos, TyFam::Int, &cols, &need, Ghost(db))?;
    let ok64 = match okey {
        OSrc::Col { slot, col } => match col.data {
            TyData::W128(_) => false,
            _ => true,
        },
        OSrc::Key(k) => i64::MIN as i128 <= k && k <= i64::MAX as i128,
        OSrc::Null => false,
    };
    if !ok64 {
        return None;
    }
    let mut osrc: Vec<OSrc> = Vec::with_capacity(nr);
    let mut rcols: Vec<TyCol> = Vec::with_capacity(nr);
    let mut rops: Vec<CmpOp> = Vec::with_capacity(nr);
    let mut rfl: Vec<bool> = Vec::with_capacity(nr);
    proof {
        assert(ty.rcols@.len() == nr);
    }
    let mut q: usize = 0;
    while q < nr
        invariant
            env_ok(env, db),
            rowset_wf(db, env.inputs@, rs),
            all_full(db, env.inputs@, rs),
            cols_ok(cols@, need@, rs),
            scan_wf(db, *sc),
            ty_ok(db, *sc, *ty),
            nr == sc.rops@.len(),
            ty.rcols@.len() == nr,
            q <= nr,
            osrc@.len() == q,
            rcols@ == ty.rcols@.subrange(0, q as int),
            rops@ == sc.rops@.subrange(0, q as int),
            rfl@ == sc.rfl@.subrange(0, q as int),
            forall|y: int| 0 <= y < q ==> osrc_wf(#[trigger] osrc@[y], ty.rcols@[y].fam, cols@, rs.n as nat),
            forall|i: int, y: int| 0 <= i < rs.n && 0 <= y < q ==>
                sc.ros@[y] < env_row(db, env, #[trigger] src_tuple(rs, i)).len()
                && #[trigger] env_row(db, env, src_tuple(rs, i))[sc.ros@[y] as int] == osrc_val(osrc@[y], ty.rcols@[y].fam, cols@, i),
        decreases nr - q,
    {
        let rc = ty.rcols[q];
        let s = osrc_of(env, rs, sc.ros[q], rc.fam, &cols, &need, Ghost(db))?;
        let ghost o0 = osrc@;
        osrc.push(s);
        rcols.push(rc);
        rops.push(sc.rops[q]);
        rfl.push(sc.rfl[q]);
        proof {
            assert(rcols@ =~= ty.rcols@.subrange(0, q as int + 1));
            assert(rops@ =~= sc.rops@.subrange(0, q as int + 1));
            assert(rfl@ =~= sc.rfl@.subrange(0, q as int + 1));
            assert forall|y: int| 0 <= y < q + 1 implies osrc_wf(#[trigger] osrc@[y], ty.rcols@[y].fam, cols@, rs.n as nat) by {
                if y < q { assert(osrc@[y] == o0[y]); }
            }
            assert forall|i: int, y: int| 0 <= i < rs.n && 0 <= y < q + 1 implies
                sc.ros@[y] < env_row(db, env, #[trigger] src_tuple(rs, i)).len()
                && #[trigger] env_row(db, env, src_tuple(rs, i))[sc.ros@[y] as int] == osrc_val(osrc@[y], ty.rcols@[y].fam, cols@, i) by {
                if y < q { assert(osrc@[y] == o0[y]); }
            }
        }
        q = q + 1;
    }
    let nk = ty.chks.len();
    let mut chks: Vec<TyChk> = Vec::with_capacity(nk);
    let mut k: usize = 0;
    while k < nk
        invariant
            nk == ty.chks@.len(),
            k <= nk,
            chks@ == ty.chks@.subrange(0, k as int),
        decreases nk - k,
    {
        chks.push(ty.chks[k]);
        proof { assert(chks@ =~= ty.chks@.subrange(0, k as int + 1)); }
        k = k + 1;
    }
    let job = SemiJob { kix: sc.kix, okey, osrc, rcols, rops, rfl, chks, ni: ty.n, neg };
    proof {
        assert(job.rcols@ =~= ty.rcols@);
        assert(job.rops@ =~= sc.rops@);
        assert(job.rfl@ =~= sc.rfl@);
        assert(job.chks@ =~= ty.chks@);
        let t = sc.t as int;
        let hi = sc.ctx2@.len();
        assert forall|y: int| 0 <= y < job.rcols@.len() implies tycol_wf(#[trigger] job.rcols@[y]) && job.rcols@[y].n == job.ni
            && osrc_wf(job.osrc@[y], job.rcols@[y].fam, cols@, rs.n as nat) by {
            assert(tycol_of(db, ty.rcols@[y], t, sc.ris@[y] - hi));
        }
        assert(job_wf(db, job, t, sc.kpos - hi, cols@, rs.n as nat));
    }
    Some((job, cols))
}

pub fn run_semi(job: SemiJob, cols: Vec<Vec<u32>>, n: usize, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>,
    Ghost(t): Ghost<int>, Ghost(kc): Ghost<int>) -> (r: Option<Vec<bool>>)
    requires
        job_wf(db, job, t, kc, cols@, n as nat),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(keep) ==> keep@.len() == n && forall|i: int| 0 <= i < n ==>
            #[trigger] keep@[i] == (job_has(job, cols@, i) != job.neg),
{
    let ghost jg = job;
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
    let ja = Arc::new(job);
    let ca = Arc::new(cols);
    let mut tasks: Vec<SemiTask> = Vec::with_capacity(nt);
    let mut i: usize = 0;
    while i < nt
        invariant
            i <= nt,
            1 <= nt <= MAX_WORKERS,
            size * nt <= n,
            *ja == jg,
            (*ca)@ == cg,
            job_wf(db, jg, t, kc, cg, n as nat),
            tasks@.len() == i,
            forall|y: int| 0 <= y < i ==> {
                &&& (#[trigger] tasks@[y]).pre()
                &&& *tasks@[y].job == jg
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
        let task = SemiTask { job: ja.clone(), cols: ca.clone(), lo, hi, n, out, db: Ghost(db), t: Ghost(t), kc: Ghost(kc) };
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
                &&& *tg[z].job == jg
                &&& (*tg[z].cols)@ == cg
                &&& tg[z].lo == z * size
                &&& tg[z].hi == if z + 1 == nt { n as int } else { (z + 1) * size }
            },
            forall|i2: int| 0 <= i2 < keep@.len() ==> #[trigger] keep@[i2] == (job_has(jg, cg, i2) != jg.neg),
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
                *tg[y as int].job == jg,
                (*tg[y as int].cols)@ == cg,
                forall|i2: int| 0 <= i2 < keep@.len() ==> #[trigger] keep@[i2] == (job_has(jg, cg, i2) != jg.neg),
            decreases m - z,
        {
            let b = o[z];
            proof {
                let lo = tg[y as int].lo as int;
                assert(o@[(k0 + z) - lo] == (job_has(jg, cg, k0 + z) != jg.neg));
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

// ------------------------------------------------------------------------------------------- typed jobs

pub open spec fn job_answers<'a, 'b>(db: Database, env: &Env<'a, 'b>, rs: &RowSet, job: SemiJob, cols: Seq<Vec<u32>>, p: Pred) -> bool {
    forall|i: int| 0 <= i < rs.n ==> (#[trigger] job_has(job, cols, i) != job.neg)
        == (eval_pred(db, env_row(db, env, src_tuple(rs, i)), p) == Ok::<Truth, SqlError>(Truth::True))
}

/// The typed semi-join job of conjunct `j` over the tuple list, every tuple full (`None`: the conjunct is not a
/// lazy EXISTS scan with a typed form whose outer values have typed sources), with its copied id columns, the inner
/// table and the inner key column.
pub fn typed_job<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, j: usize, rs: &RowSet,
    Ghost(db): Ghost<Database>) -> (r: Option<(SemiJob, Vec<Vec<u32>>, Ghost<int>, Ghost<int>)>)
    requires
        env_ok(env, db),
        subs_ok(db, env, conjs@, subs),
        j < conjs@.len(),
        rowset_wf(db, env.inputs@, rs),
        all_full(db, env.inputs@, rs),
    ensures
        r matches Some((job, cols, t, kc)) ==> job_wf(db, job, t@, kc@, cols@, rs.n as nat)
            && job_answers(db, env, rs, job, cols@, view_pred(*conjs@[j as int])),
{
    let ghost p = view_pred(*conjs@[j as int]);
    proof {
        assert(sub_entry_ok(db, env, p, subs.entries@[j as int]));
    }
    match &subs.entries[j] {
        SubEntry::IxSemi { sc, neg, .. } => {
            match &sc.ty {
                Some(ty) => {
                    match semi_job(env, rs, sc, ty, *neg, Ghost(db)) {
                        Some((job, cols)) => {
                            let ghost jg = job;
                            let ghost cg = cols@;
                            let hi = sc.ctx2.len();
                            proof {
                                assert forall|i: int| 0 <= i < rs.n implies (#[trigger] job_has(jg, cg, i) != jg.neg)
                                    == (eval_pred(db, env_row(db, env, src_tuple(rs, i)), p) == Ok::<Truth, SqlError>(Truth::True)) by {
                                    let tup = src_tuple(rs, i);
                                    let row = env_row(db, env, tup);
                                    assert(full_tuple(db, env.inputs@, tup));
                                    assert(ixsemi_ok(db, row, p, *sc, *neg));
                                    assert forall|q: int| 0 <= q < sc.rops@.len() implies #[trigger] row[sc.ros@[q] as int]
                                        == osrc_val(jg.osrc@[q], jg.rcols@[q].fam, cg, i) by {
                                        assert(env_row(db, env, src_tuple(rs, i))[sc.ros@[q] as int]
                                            == osrc_val(jg.osrc@[q], jg.rcols@[q].fam, cg, i));
                                    }
                                    lemma_job_has(db, *sc, *ty, jg, cg, rs.n as nat, i, row);
                                }
                            }
                            return Some((job, cols, Ghost(sc.t as int), Ghost(sc.kpos - hi)));
                        },
                        None => {},
                    }
                },
                None => {},
            }
        },
        _ => {},
    }
    None
}

// ------------------------------------------------------------------------------------------- the entry point

/// Conjunct `j` (with its plan in `subs`) on every tuple of the list, every tuple full: `keep[i]` whether it is
/// `True` on tuple `i` (`None`: undecided). A typed lazy EXISTS scan runs on up to `workers` tasks; every other plan
/// is evaluated tuple by tuple.
pub fn sub_mask<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, j: usize, rs: &RowSet,
    workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>) -> (r: Option<Vec<bool>>)
    requires
        env_ok(env, db),
        subs_ok(db, env, conjs@, subs),
        j < conjs@.len(),
        rowset_wf(db, env.inputs@, rs),
        all_full(db, env.inputs@, rs),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(keep) ==> keep@.len() == rs.n && forall|i: int| 0 <= i < rs.n ==>
            #[trigger] keep@[i] == (eval_pred(db, env_row(db, env, src_tuple(rs, i)), view_pred(*conjs@[j as int]))
                == Ok::<Truth, SqlError>(Truth::True)),
{
    let ghost p = view_pred(*conjs@[j as int]);
    proof {
        assert(sub_entry_ok(db, env, p, subs.entries@[j as int]));
    }
    match &subs.entries[j] {
        SubEntry::IxSemi { sc, neg, .. } => {
            match &sc.ty {
                Some(ty) => {
                    match semi_job(env, rs, sc, ty, *neg, Ghost(db)) {
                        Some((job, cols)) => {
                            let ghost jg = job;
                            let ghost cg = cols@;
                            let hi = sc.ctx2.len();
                            let keep = run_semi(job, cols, rs.n, workers, dispatch, Ghost(db), Ghost(sc.t as int),
                                Ghost(sc.kpos - hi))?;
                            proof {
                                assert forall|i: int| 0 <= i < rs.n implies #[trigger] keep@[i] == (eval_pred(db,
                                    env_row(db, env, src_tuple(rs, i)), p) == Ok::<Truth, SqlError>(Truth::True)) by {
                                    let tup = src_tuple(rs, i);
                                    let row = env_row(db, env, tup);
                                    assert(full_tuple(db, env.inputs@, tup));
                                    assert(ixsemi_ok(db, row, p, *sc, *neg));
                                    assert forall|q: int| 0 <= q < sc.rops@.len() implies #[trigger] row[sc.ros@[q] as int]
                                        == osrc_val(jg.osrc@[q], jg.rcols@[q].fam, cg, i) by {
                                        assert(env_row(db, env, src_tuple(rs, i))[sc.ros@[q] as int]
                                            == osrc_val(jg.osrc@[q], jg.rcols@[q].fam, cg, i));
                                    }
                                    lemma_job_has(db, *sc, *ty, jg, cg, rs.n as nat, i, row);
                                }
                            }
                            return Some(keep);
                        },
                        None => {},
                    }
                },
                None => {},
            }
        },
        _ => {},
    }
    let n = rs.n;
    let ni = env.inputs.len();
    let mut tup: Vec<u32> = vec![0u32; ni];
    let mut keep: Vec<bool> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            env_ok(env, db),
            subs_ok(db, env, conjs@, subs),
            j < conjs@.len(),
            p == view_pred(*conjs@[j as int]),
            rowset_wf(db, env.inputs@, rs),
            n == rs.n,
            ni == env.inputs@.len(),
            tup@.len() == ni,
            i <= n,
            keep@.len() == i,
            forall|i2: int| 0 <= i2 < i ==> #[trigger] keep@[i2] == (eval_pred(db, env_row(db, env, src_tuple(rs, i2)), p)
                == Ok::<Truth, SqlError>(Truth::True)),
        decreases n - i,
    {
        let mut k: usize = 0;
        while k < ni
            invariant
                rowset_wf(db, env.inputs@, rs),
                ni == env.inputs@.len(),
                i < rs.n,
                tup@.len() == ni,
                k <= ni,
                forall|y: int| 0 <= y < k ==> #[trigger] tup@[y] == rs.ids@[y]@[i as int],
            decreases ni - k,
        {
            proof { assert(rs.ids@[k as int]@.len() == rs.n); }
            let id = rs.ids[k][i];
            tup.set(k, id);
            k = k + 1;
        }
        proof {
            assert(tup@ =~= src_tuple(rs, i as int));
        }
        let t = match ev_conj(env, conjs, subs, j, &tup, Ghost(db)) {
            Some(t) => t,
            None => { return None; },
        };
        let b = match t {
            Truth::True => true,
            _ => false,
        };
        keep.push(b);
        i = i + 1;
    }
    Some(keep)
}

} // verus!
