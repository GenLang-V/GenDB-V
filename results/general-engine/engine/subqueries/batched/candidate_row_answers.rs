//! Precomputed answers of the lazy subquery plans (`subquery_conjunct_plans::SubEntry::IxSemi` / `IxAgg`) for rows of one base input
//! of the block. When every outer value a lazy plan with a typed form reads is a typed column of one base input `k`
//! (or a context value), the plan's answer on a full tuple is a function of the tuple's row of `k`. `add_pres` takes
//! candidate rows of `k` - the rows passing the block's kernel-supported conjuncts on `k` and its planned IN sets on
//! integer columns of `k` (when a sample estimates at most `PRE_MAX` of them) - and computes the answers for them
//! once: EXISTS / NOT EXISTS on worker tasks (`batched_subquery_conjuncts::run_semi`), aggregates with typed reads (`agg_at`). The
//! answers are stated on every full tuple whose row of `k` is the candidate (`subquery_conjunct_plans::semi_pre_ok`,
//! `subquery_conjunct_plans::agg_pre_ok`); which rows are candidates does not matter for soundness: `ev_conj` answers the other rows
//! lazily.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::scalar::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::exec::ast::*;
use crate::agent::values::sql_values::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::storage_access::base_tables::*;
use crate::agent::storage_access::key_indexes::*;
use crate::agent::subqueries::subquery_plans::{okey, set_contains, bseq, bids, lemma_keep_sub, agg_step, agg_final};
use crate::agent::storage_access::typed_column_reads::*;
use crate::agent::subqueries::batched::batched_subquery_conjuncts::{
    OSrc, osrc_val, SemiJob, job_of, osrc_i64, job_wf, osrc_wf, run_semi, job_has, lemma_job_has, tmatch, jres_holds,
    osrc_get, okey_of, lemma_osrc_val, osrc_key
};
use crate::flat_tables::TABLE_COUNT;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::work::put;
use std::sync::Arc;
use crate::link::join::keep;
use crate::spec::relation::agg_value;
use crate::agent::aggregation::general_group_by::{add_i128, inc_i64, num_add_step};
use crate::agent::planning::subquery_conjunct_plans::{
    AggPre, IntSet, IxAggPlan, IxScan, SemiPre, SubEntry, TyScan, agg_pre_ok, args_of_rows, cmp3, conjs_true,
    entry_total, ix_args, ixagg_ok, ixagg_scalar, ixsemi_ok, mul_scalar, resid_cmps_true, scan_match, scan_row_ok,
    scan_wf, semi_pre_ok, sub_entry_ok, ty_ok
};

verus! {

/// Largest number of candidate rows a precomputation takes.
pub const PRE_MAX: usize = 0x80_0000;

/// One sampled row per this many rows when estimating the number of candidates.
pub const PRE_SAMPLE: usize = 1024;

// ------------------------------------------------------------------------------------------- outer sources by row

pub open spec fn osrc_rval(s: OSrc, f: TyFam, r: int) -> Val {
    match s {
        OSrc::Col { slot, col } => ty_val(col, r),
        OSrc::Key(k) => kval(f, k as int),
        OSrc::Null => Val::Null,
    }
}

/// A column source reads slot 0 (the candidate ids) from a typed column of `n` rows of family `f`.
pub open spec fn rsrc_ok(s: OSrc, f: TyFam, n: nat) -> bool {
    match s {
        OSrc::Col { slot, col } => slot == 0 && tycol_wf(col) && col.fam == f && col.n == n,
        _ => true,
    }
}

/// The source of environment position `o` over the rows of base input `k` (table `t`) in family `f`: a typed
/// column of `k`, or a context value (`None`: neither).
fn row_osrc<'a, 'b>(env: &Env<'a, 'b>, k: usize, t: usize, o: usize, f: TyFam, Ghost(db): Ghost<Database>) -> (r: Option<OSrc>)
    requires
        env_ok(env, db),
        k < env.inputs@.len(),
        env.inputs@[k as int] == Input::<'a>::Base(t),
    ensures
        r matches Some(s) ==> rsrc_ok(s, f, db.tables[t as int].len()) && forall|tup: Seq<u32>|
            #[trigger] full_tuple(db, env.inputs@, tup) ==> o < env_row(db, env, tup).len()
                && env_row(db, env, tup)[o as int] == osrc_rval(s, f, tup[k as int] as int),
{
    let c = env.ctx.len();
    if o < c {
        let v = env.ctx[o];
        let s = match sval_key(v, f) {
            Some(Some(x)) => OSrc::Key(x),
            Some(None) => OSrc::Null,
            None => { return None; },
        };
        proof {
            assert forall|tup: Seq<u32>| #[trigger] full_tuple(db, env.inputs@, tup) implies o < env_row(db, env, tup).len()
                && env_row(db, env, tup)[o as int] == osrc_rval(s, f, tup[k as int] as int) by {
                assert(svals_view(env.ctx@)[o as int] == env.ctx@[o as int]@);
                assert(env_row(db, env, tup)[o as int] == svals_view(env.ctx@)[o as int]);
            }
        }
        return Some(s);
    }
    if o - c >= env.posmap.len() {
        return None;
    }
    proof { assert(posmap_ok(env.posmap@, env.inputs@)); }
    let (kk, col) = env.posmap[o - c];
    if kk != k {
        return None;
    }
    proof {
        assert(inputs_wf(db, env.inputs@));
        assert(input_wf(db, &env.inputs@[k as int]));
        assert(col < input_width(&env.inputs@[k as int]));
    }
    let tc = match ty_col(env.tabs, t, col, Ghost(db)) {
        Some(tc) => tc,
        None => { return None; },
    };
    if !fam_eq(tc.fam, f) {
        return None;
    }
    let s = OSrc::Col { slot: 0, col: tc };
    proof {
        assert forall|tup: Seq<u32>| #[trigger] full_tuple(db, env.inputs@, tup) implies o < env_row(db, env, tup).len()
            && env_row(db, env, tup)[o as int] == osrc_rval(s, f, tup[k as int] as int) by {
            assert(tuple_ok(db, env.inputs@, tup));
            crate::agent::relations::conjunct_reads::lemma_env_col(db, env, tup, o as int);
            assert(tup[k as int] < input_len(db, &env.inputs@[k as int]));
            assert(slot_row(db, &env.inputs@[k as int], tup[k as int]) == db.tables[t as int][tup[k as int] as int]);
            assert(ty_val(tc, tup[k as int] as int) == db.tables[t as int][tup[k as int] as int][col as int]);
        }
    }
    Some(s)
}

proof fn lemma_rsrc(s: OSrc, f: TyFam, cols: Seq<Vec<u32>>, i: int)
    requires
        s matches OSrc::Col { slot, col } ==> slot == 0,
        cols.len() >= 1,
        0 <= i < cols[0]@.len(),
    ensures
        osrc_val(s, f, cols, i) == osrc_rval(s, f, cols[0]@[i] as int),
{
}

// ------------------------------------------------------------------------------------------- the typed job

/// The typed job of a scan over the candidate ids of input `k` (table `t`): outer sources read the candidates' rows.
fn row_job<'a, 'b, 'c>(env: &Env<'a, 'b>, k: usize, t: usize, sc: &IxScan<'c>, ty: &TyScan, neg: bool, Ghost(db): Ghost<Database>)
    -> (r: Option<SemiJob>)
    requires
        env_ok(env, db),
        k < env.inputs@.len(),
        env.inputs@[k as int] == Input::<'a>::Base(t),
        scan_wf(db, *sc),
        ty_ok(db, *sc, *ty),
    ensures
        r matches Some(job) ==> {
            &&& job_of(job, *sc, *ty, neg)
            &&& rsrc_ok(job.okey, TyFam::Int, db.tables[t as int].len())
            &&& osrc_i64(job.okey)
            &&& job.osrc@.len() == job.rcols@.len()
            &&& forall|q: int| 0 <= q < job.osrc@.len() ==> rsrc_ok(#[trigger] job.osrc@[q], job.rcols@[q].fam, db.tables[t as int].len())
            &&& forall|tup: Seq<u32>| #[trigger] full_tuple(db, env.inputs@, tup) ==> sc.opos < env_row(db, env, tup).len()
                    && env_row(db, env, tup)[sc.opos as int] == osrc_rval(job.okey, TyFam::Int, tup[k as int] as int)
            &&& forall|tup: Seq<u32>, q: int| #[trigger] full_tuple(db, env.inputs@, tup) && 0 <= q < sc.rops@.len() ==>
                    sc.ros@[q] < env_row(db, env, tup).len()
                    && #[trigger] env_row(db, env, tup)[sc.ros@[q] as int] == osrc_rval(job.osrc@[q], job.rcols@[q].fam, tup[k as int] as int)
        },
{
    let nr = sc.rops.len();
    let okey = row_osrc(env, k, t, sc.opos, TyFam::Int, Ghost(db))?;
    let ok64 = match okey {
        OSrc::Col { slot, col } => match col.data {
            TyData::W128(_) => false,
            _ => true,
        },
        OSrc::Key(x) => i64::MIN as i128 <= x && x <= i64::MAX as i128,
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
            k < env.inputs@.len(),
            env.inputs@[k as int] == Input::<'a>::Base(t),
            scan_wf(db, *sc),
            ty_ok(db, *sc, *ty),
            nr == sc.rops@.len(),
            ty.rcols@.len() == nr,
            q <= nr,
            osrc@.len() == q,
            rcols@ == ty.rcols@.subrange(0, q as int),
            rops@ == sc.rops@.subrange(0, q as int),
            rfl@ == sc.rfl@.subrange(0, q as int),
            forall|y: int| 0 <= y < q ==> rsrc_ok(#[trigger] osrc@[y], ty.rcols@[y].fam, db.tables[t as int].len()),
            forall|tup: Seq<u32>, y: int| #[trigger] full_tuple(db, env.inputs@, tup) && 0 <= y < q ==>
                sc.ros@[y] < env_row(db, env, tup).len()
                && #[trigger] env_row(db, env, tup)[sc.ros@[y] as int] == osrc_rval(osrc@[y], ty.rcols@[y].fam, tup[k as int] as int),
        decreases nr - q,
    {
        let rc = ty.rcols[q];
        let s = row_osrc(env, k, t, sc.ros[q], rc.fam, Ghost(db))?;
        let ghost o0 = osrc@;
        osrc.push(s);
        rcols.push(rc);
        rops.push(sc.rops[q]);
        rfl.push(sc.rfl[q]);
        proof {
            assert(rcols@ =~= ty.rcols@.subrange(0, q as int + 1));
            assert(rops@ =~= sc.rops@.subrange(0, q as int + 1));
            assert(rfl@ =~= sc.rfl@.subrange(0, q as int + 1));
            assert forall|y: int| 0 <= y < q + 1 implies rsrc_ok(#[trigger] osrc@[y], ty.rcols@[y].fam, db.tables[t as int].len()) by {
                if y < q { assert(osrc@[y] == o0[y]); }
            }
            assert forall|tup: Seq<u32>, y: int| #[trigger] full_tuple(db, env.inputs@, tup) && 0 <= y < q + 1 implies
                sc.ros@[y] < env_row(db, env, tup).len()
                && #[trigger] env_row(db, env, tup)[sc.ros@[y] as int] == osrc_rval(osrc@[y], ty.rcols@[y].fam, tup[k as int] as int) by {
                if y < q { assert(osrc@[y] == o0[y]); }
            }
        }
        q = q + 1;
    }
    let nk = ty.chks.len();
    let mut chks: Vec<TyChk> = Vec::with_capacity(nk);
    let mut j: usize = 0;
    while j < nk
        invariant
            nk == ty.chks@.len(),
            j <= nk,
            chks@ == ty.chks@.subrange(0, j as int),
        decreases nk - j,
    {
        chks.push(ty.chks[j]);
        proof { assert(chks@ =~= ty.chks@.subrange(0, j as int + 1)); }
        j = j + 1;
    }
    let job = SemiJob { kix: sc.kix, okey, osrc, rcols, rops, rfl, chks, ni: ty.n, neg };
    proof {
        assert(job.rcols@ =~= ty.rcols@);
        assert(job.rops@ =~= sc.rops@);
        assert(job.rfl@ =~= sc.rfl@);
        assert(job.chks@ =~= ty.chks@);
        assert forall|tup: Seq<u32>, y: int| #[trigger] full_tuple(db, env.inputs@, tup) && 0 <= y < sc.rops@.len() implies
            sc.ros@[y] < env_row(db, env, tup).len()
            && #[trigger] env_row(db, env, tup)[sc.ros@[y] as int] == osrc_rval(job.osrc@[y], job.rcols@[y].fam, tup[k as int] as int) by {
        }
    }
    Some(job)
}

proof fn lemma_row_job_wf<'c>(db: Database, sc: IxScan<'c>, ty: TyScan, job: SemiJob, t: int, ids: Seq<u32>, cols: Seq<Vec<u32>>)
    requires
        scan_wf(db, sc),
        ty_ok(db, sc, ty),
        job_of(job, sc, ty, job.neg),
        db.tables.len() == TABLE_COUNT,
        0 <= t < db.tables.len(),
        rsrc_ok(job.okey, TyFam::Int, db.tables[t].len()),
        osrc_i64(job.okey),
        job.osrc@.len() == job.rcols@.len(),
        forall|q: int| 0 <= q < job.osrc@.len() ==> rsrc_ok(#[trigger] job.osrc@[q], job.rcols@[q].fam, db.tables[t].len()),
        cols.len() == 1,
        cols[0]@ == ids,
        forall|i: int| 0 <= i < ids.len() ==> (#[trigger] ids[i] as int) < db.tables[t].len(),
    ensures
        job_wf(db, job, sc.t as int, sc.kpos - sc.ctx2@.len(), cols, ids.len()),
{
    let hi = sc.ctx2@.len();
    let st = sc.t as int;
    assert forall|q: int| 0 <= q < job.rcols@.len() implies tycol_wf(#[trigger] job.rcols@[q]) && job.rcols@[q].n == job.ni
        && osrc_wf(job.osrc@[q], job.rcols@[q].fam, cols, ids.len()) by {
        assert(tycol_of(db, ty.rcols@[q], st, sc.ris@[q] - hi));
        assert(rsrc_ok(job.osrc@[q], job.rcols@[q].fam, db.tables[t].len()));
        match job.osrc@[q] {
            OSrc::Col { slot, col } => {
                assert forall|i: int| 0 <= i < ids.len() implies (#[trigger] cols[slot as int]@[i]) < col.n by {
                    assert(cols[0]@[i] == ids[i]);
                }
            },
            _ => {},
        }
    }
    match job.okey {
        OSrc::Col { slot, col } => {
            assert forall|i: int| 0 <= i < ids.len() implies (#[trigger] cols[slot as int]@[i]) < col.n by {
                assert(cols[0]@[i] == ids[i]);
            }
        },
        _ => {},
    }
    assert(osrc_wf(job.okey, TyFam::Int, cols, ids.len()));
    assert(kix_ok(job.kix, db.tables[st], sc.kpos - hi));
    assert(job.ni == db.tables[st].len());
    assert(chks_wf(job.chks@, job.ni as nat));
}

// ------------------------------------------------------------------------------------------- candidates

/// The typed membership tests of the planned IN sets on integer columns of input `k`.
struct SetTest<'s> {
    col: TyCol,
    set: &'s IntSet,
    neg: bool,
    /// The key index of the column (`cidx`), when the storage carries one.
    ix: Option<KIx>,
    cidx: usize,
}

pub open spec fn test_ix_ok(db: Database, t: int, ix: Option<KIx>, cidx: usize) -> bool {
    ix matches Some(kx) ==> kix_ok(kx, db.tables[t], cidx as int)
}

fn set_tests<'a, 'b, 's>(env: &Env<'a, 'b>, entries: &'s Vec<SubEntry<'a>>, j: usize, k: usize, t: usize,
    Ghost(db): Ghost<Database>) -> (r: Vec<SetTest<'s>>)
    requires
        env_ok(env, db),
        k < env.inputs@.len(),
        env.inputs@[k as int] == Input::<'a>::Base(t),
    ensures
        forall|y: int| 0 <= y < r@.len() ==> tycol_wf((#[trigger] r@[y]).col) && r@[y].col.n == db.tables[t as int].len()
            && test_ix_ok(db, t as int, r@[y].ix, r@[y].cidx),
{
    let c = env.ctx.len();
    let mut out: Vec<SetTest<'s>> = Vec::new();
    let n = entries.len();
    let mut x: usize = 0;
    while x < n
        invariant
            env_ok(env, db),
            k < env.inputs@.len(),
            env.inputs@[k as int] == Input::<'a>::Base(t),
            n == entries@.len(),
            c == env.ctx@.len(),
            x <= n,
            forall|y: int| 0 <= y < out@.len() ==> tycol_wf((#[trigger] out@[y]).col) && out@[y].col.n == db.tables[t as int].len()
                && test_ix_ok(db, t as int, out@[y].ix, out@[y].cidx),
        decreases n - x,
    {
        if x != j {
            match &entries[x] {
                SubEntry::InSet { key, set, neg } => {
                    match key {
                        EExpr::Col(i) => {
                            let i = *i;
                            if i >= c && i - c < env.posmap.len() {
                                proof { assert(posmap_ok(env.posmap@, env.inputs@)); }
                                let (kk, col) = env.posmap[i - c];
                                if kk == k {
                                    proof {
                                        assert(inputs_wf(db, env.inputs@));
                                        assert(input_wf(db, &env.inputs@[k as int]));
                                        assert(col < input_width(&env.inputs@[k as int]));
                                    }
                                    match ty_col(env.tabs, t, col, Ghost(db)) {
                                        Some(tc) => {
                                            let isint = match tc.fam {
                                                TyFam::Int => true,
                                                _ => false,
                                            };
                                            if isint {
                                                proof {
                                                    assert(tables_ok(env.tabs, db));
                                                    assert(table_ok(env.tabs, db, t as int));
                                                }
                                                let ix = env.tabs.ix[t][col];
                                                out.push(SetTest { col: tc, set, neg: *neg, ix, cidx: col });
                                            }
                                        },
                                        None => {},
                                    }
                                }
                            }
                        },
                        _ => {},
                    }
                },
                _ => {},
            }
        }
        x = x + 1;
    }
    out
}

/// Row `r` passes the membership tests other than test `skip` (`usize::MAX`: none skipped).
fn tests_pass(tests: &Vec<SetTest>, r: usize, skip: usize, Ghost(n): Ghost<nat>) -> (b: bool)
    requires
        forall|y: int| 0 <= y < tests@.len() ==> tycol_wf((#[trigger] tests@[y]).col) && tests@[y].col.n == n,
        r < n,
{
    let m = tests.len();
    let mut y: usize = 0;
    while y < m
        invariant
            m == tests@.len(),
            forall|y: int| 0 <= y < tests@.len() ==> tycol_wf((#[trigger] tests@[y]).col) && tests@[y].col.n == n,
            r < n,
            y <= m,
        decreases m - y,
    {
        if y != skip {
            let ts = &tests[y];
            proof { assert(tycol_wf(tests@[y as int].col) && tests@[y as int].col.n == n); }
            let v = ty_get(&ts.col, r);
            if v < i64::MIN as i128 || v > i64::MAX as i128 {
                return false;
            }
            let h = set_contains(ts.set, v as i64);
            if h == ts.neg {
                return false;
            }
        }
        y = y + 1;
    }
    true
}

/// A column or a literal.
fn leaf_expr(e: &EExpr) -> bool {
    match e {
        EExpr::Col(_) => true,
        EExpr::Lit(_) => true,
        _ => false,
    }
}

/// A leaf, possibly cast.
fn cast_leaf(e: &EExpr) -> bool {
    match e {
        EExpr::Cast { arg, .. } => leaf_expr(arg),
        _ => leaf_expr(e),
    }
}

/// A cheap operand for a candidate scan: a column or a literal, possibly cast and shifted by an interval.
fn cheap_expr(e: &EExpr) -> bool {
    match e {
        EExpr::AddInterval { arg, .. } => cast_leaf(arg),
        EExpr::Cast { arg, .. } => match &**arg {
            EExpr::AddInterval { arg: a2, .. } => cast_leaf(a2),
            _ => leaf_expr(arg),
        },
        _ => leaf_expr(e),
    }
}

/// A comparison of cheap operands (no function call such as LIKE or SUBSTRING).
fn cheap_pred(p: &EPred) -> bool {
    match p {
        EPred::Cmp { a, b, .. } => cheap_expr(a) && cheap_expr(b),
        _ => false,
    }
}

/// The plain conjuncts other than `j` that are cheap comparisons (all eligible for the kernels).
fn plain_list<'a>(conjs: &Vec<&'a EPred>, entries: &Vec<SubEntry<'a>>, j: usize, nc: usize) -> (r: (Vec<usize>, Vec<bool>))
    requires entries@.len() == nc, conjs@.len() == nc,
    ensures
        r.0@.len() == r.1@.len(),
        forall|y: int| 0 <= y < r.0@.len() ==> (#[trigger] r.0@[y] as int) < nc,
{
    let mut which: Vec<usize> = Vec::new();
    let mut elig: Vec<bool> = Vec::new();
    let mut x: usize = 0;
    while x < nc
        invariant
            entries@.len() == nc,
            conjs@.len() == nc,
            x <= nc,
            which@.len() == elig@.len(),
            forall|y: int| 0 <= y < which@.len() ==> (#[trigger] which@[y] as int) < nc,
        decreases nc - x,
    {
        let plain = match &entries[x] {
            SubEntry::Plain => true,
            _ => false,
        };
        if x != j && plain && cheap_pred(conjs[x]) {
            which.push(x);
            elig.push(true);
        }
        x = x + 1;
    }
    (which, elig)
}

/// The rows (strictly increasing) whose value in the column of an IN-set test with a key index is a member of its
/// set and that pass every test, read through that index (`None`: no such test, more than `PRE_MAX` rows, or the
/// rows do not come in increasing order).
fn by_index(tests: &Vec<SetTest>, n: usize, Ghost(db): Ghost<Database>, Ghost(t): Ghost<int>) -> (r: Option<Vec<u32>>)
    requires
        0 <= t < db.tables.len(),
        n == db.tables[t].len(),
        n < NULL_ID,
        forall|y: int| 0 <= y < tests@.len() ==> tycol_wf((#[trigger] tests@[y]).col) && tests@[y].col.n == n
            && test_ix_ok(db, t, tests@[y].ix, tests@[y].cidx),
    ensures
        r matches Some(ids) ==> ids@.len() <= PRE_MAX
            && forall|i: int| 0 <= i < ids@.len() ==> (#[trigger] ids@[i] as int) < n,
{
    let ghost rows = db.tables[t];
    let nt = tests.len();
    let mut y: usize = 0;
    let mut pick: Option<usize> = None;
    while y < nt
        invariant
            nt == tests@.len(),
            y <= nt,
            pick matches Some(z) ==> z < nt && tests@[z as int].ix is Some && !tests@[z as int].neg,
        decreases nt - y,
    {
        let ts = &tests[y];
        let has = match ts.ix {
            Some(_) => true,
            None => false,
        };
        if has && !ts.neg && pick.is_none() {
            pick = Some(y);
        }
        y = y + 1;
    }
    let z = pick?;
    let ts = &tests[z];
    let kx = match ts.ix {
        Some(kx) => kx,
        None => { return None; },
    };
    proof {
        assert(test_ix_ok(db, t, tests@[z as int].ix, tests@[z as int].cidx));
        assert(kix_ok(kx, rows, ts.cidx as int));
    }
    let set = ts.set;
    let sb: &Vec<bool> = &*set.bits;
    let nb = sb.len();
    let mut out: Vec<u32> = Vec::new();
    let mut last: u32 = 0;
    let mut d: usize = 0;
    while d < nb
        invariant
            nb == (*set.bits)@.len(),
            sb@ == (*set.bits)@,
            d <= nb,
            n == rows.len(),
            rows == db.tables[t],
            n < NULL_ID,
            kix_ok(kx, rows, ts.cidx as int),
            forall|y: int| 0 <= y < tests@.len() ==> tycol_wf((#[trigger] tests@[y]).col) && tests@[y].col.n == n,
            out@.len() <= PRE_MAX,
            forall|i: int| 0 <= i < out@.len() ==> (#[trigger] out@[i] as int) < n,
        decreases nb - d,
    {
        if sb[d] {
            let xv: i128 = set.lo as i128 + d as i128;
            if xv > i64::MAX as i128 {
                return None;
            }
            let (b, e) = kix_range(&kx, xv as i64, Ghost(rows), Ghost(ts.cidx as int));
            let mut p = b;
            while p < e
                invariant
                    b <= p <= e,
                    e <= n,
                    n == rows.len(),
                    n < NULL_ID,
                    kix_facts(kx, rows, ts.cidx as int, xv as int),
                    (b as int, e as int) == kbounds(kx, xv as int),
                    forall|y: int| 0 <= y < tests@.len() ==> tycol_wf((#[trigger] tests@[y]).col) && tests@[y].col.n == n,
                    out@.len() <= PRE_MAX,
                    forall|i: int| 0 <= i < out@.len() ==> (#[trigger] out@[i] as int) < n,
                decreases e - p,
            {
                let r = kix_row_exec(&kx, p);
                proof {
                    assert(0 <= kix_row(kx, p as int) < rows.len());
                }
                // The bucket rows of a member of the picked test's set pass that test: only the others are checked.
                if tests_pass(tests, r, z, Ghost(n as nat)) {
                    if out.len() > 0 && (r as u32) <= last {
                        return None;
                    }
                    if out.len() >= PRE_MAX {
                        return None;
                    }
                    out.push(r as u32);
                    last = r as u32;
                }
                p = p + 1;
            }
        }
        d = d + 1;
    }
    Some(out)
}

/// `by_index` on worker tasks (`index_bucket_rows`), when the IN-set test with a key index is the only test (`None`: not this
/// case, or the tasks decline; the caller then walks the index itself).
fn by_index_par(tests: &Vec<SetTest>, n: usize, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>,
    Ghost(t): Ghost<int>) -> (r: Option<Vec<u32>>)
    requires
        0 <= t < db.tables.len(),
        n == db.tables[t].len(),
        n < NULL_ID,
        forall|y: int| 0 <= y < tests@.len() ==> tycol_wf((#[trigger] tests@[y]).col) && tests@[y].col.n == n
            && test_ix_ok(db, t, tests@[y].ix, tests@[y].cidx),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(ids) ==> ids@.len() <= PRE_MAX
            && forall|i: int| 0 <= i < ids@.len() ==> (#[trigger] ids@[i] as int) < n,
{
    if tests.len() != 1 {
        return None;
    }
    let ts = &tests[0];
    if ts.neg {
        return None;
    }
    let kx = match ts.ix {
        Some(kx) => kx,
        None => { return None; },
    };
    proof {
        assert(test_ix_ok(db, t, tests@[0].ix, tests@[0].cidx));
        assert(kix_ok(kx, db.tables[t], ts.cidx as int));
    }
    crate::agent::subqueries::batched::index_bucket_rows::bix_rows(&*ts.set.bits, ts.set.lo, kx, PRE_MAX, workers, dispatch, Ghost(db.tables[t]),
        Ghost(ts.cidx as int))
}

/// Candidate rows of base input `k` (table `t`) for a precomputation: the rows (strictly increasing) passing the
/// kernel-supported conjuncts on `k` and the planned IN sets on integer columns of `k` (`None`: a sample of every
/// `PRE_SAMPLE`-th row estimates more than `PRE_MAX` of them, or they are more).
fn cands_of<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, entries: &Vec<SubEntry<'a>>, j: usize, k: usize, t: usize,
    workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>) -> (r: Option<Vec<u32>>)
    requires
        env_ok(env, db),
        k < env.inputs@.len(),
        env.inputs@[k as int] == Input::<'a>::Base(t),
        entries@.len() == conjs@.len(),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(ids) ==> ids@.len() <= PRE_MAX
            && forall|i: int| 0 <= i < ids@.len() ==> (#[trigger] ids@[i] as int) < db.tables[t as int].len(),
{
    proof {
        assert(inputs_wf(db, env.inputs@));
        assert(input_wf(db, &env.inputs@[k as int]));
        assert(t < TABLE_COUNT);
        assert(tables_ok(env.tabs, db));
        assert(table_ok(env.tabs, db, t as int));
        assert(db.tables[t as int].len() < NULL_ID);
    }
    let n = env.tabs.rows[t];
    let tests = set_tests(env, entries, j, k, t, Ghost(db));
    let (which, elig) = plain_list(conjs, entries, j, conjs.len());
    let ns = n / PRE_SAMPLE;
    let mut sample: Vec<u32> = Vec::with_capacity(ns + 1);
    let mut r: usize = 0;
    while r < n
        invariant
            t < TABLE_COUNT,
            db.tables.len() == TABLE_COUNT,
            n == db.tables[t as int].len(),
            n < NULL_ID,
            r <= n,
            forall|y: int, z: int| 0 <= y < z < sample@.len() ==> sample@[y] < sample@[z],
            forall|y: int| 0 <= y < sample@.len() ==> (#[trigger] sample@[y] as int) < r && (sample@[y] as int) < n,
        decreases n - r,
    {
        sample.push(r as u32);
        let step = if n - r > PRE_SAMPLE { PRE_SAMPLE } else { n - r };
        r = r + step;
    }
    let skept = if which.len() > 0 {
        match crate::agent::filters::scan_kernels::kernel_filter_all(env, k, conjs, &which, &elig, Some(&sample), workers, dispatch, Ghost(db)) {
            crate::agent::filters::scan_kernels::FilterAll::Done(ids, _) => ids,
            crate::agent::filters::scan_kernels::FilterAll::NoKernel => sample,
            crate::agent::filters::scan_kernels::FilterAll::Failed => { return None; },
        }
    } else {
        sample
    };
    let mut est: usize = 0;
    let mut y: usize = 0;
    while y < skept.len()
        invariant
            forall|z: int| 0 <= z < skept@.len() ==> (#[trigger] skept@[z] as int) < n,
            n == db.tables[t as int].len(),
            forall|z: int| 0 <= z < tests@.len() ==> tycol_wf((#[trigger] tests@[z]).col) && tests@[z].col.n == db.tables[t as int].len(),
            est <= y <= skept@.len(),
        decreases skept@.len() - y,
    {
        if tests_pass(&tests, skept[y] as usize, usize::MAX, Ghost(n as nat)) {
            est = est + 1;
        }
        y = y + 1;
    }
    // Too many candidates, or too unselective a filter (the block then sees about as many tuples).
    if est > PRE_MAX / PRE_SAMPLE || est > ns / 2 {
        return None;
    }
    // Without cheap kernel conjuncts, an IN set on an indexed column gives the candidates through the index.
    if which.len() == 0 {
        match by_index_par(&tests, n, workers, dispatch, Ghost(db), Ghost(t as int)) {
            Some(ids) => { return Some(ids); },
            None => {},
        }
        match by_index(&tests, n, Ghost(db), Ghost(t as int)) {
            Some(ids) => { return Some(ids); },
            None => {},
        }
    }
    let kept: Option<Vec<u32>> = if which.len() > 0 {
        match crate::agent::filters::scan_kernels::kernel_filter_all(env, k, conjs, &which, &elig, None, workers, dispatch, Ghost(db)) {
            crate::agent::filters::scan_kernels::FilterAll::Done(ids, _) => Some(ids),
            crate::agent::filters::scan_kernels::FilterAll::NoKernel => None,
            crate::agent::filters::scan_kernels::FilterAll::Failed => { return None; },
        }
    } else {
        None
    };
    let mut out: Vec<u32> = Vec::new();
    match kept {
        Some(ids) => {
            let m = ids.len();
            let mut y: usize = 0;
            while y < m
                invariant
                    m == ids@.len(),
                    forall|z: int| 0 <= z < ids@.len() ==> (#[trigger] ids@[z] as int) < n,
                    n == db.tables[t as int].len(),
                    forall|z: int| 0 <= z < tests@.len() ==> tycol_wf((#[trigger] tests@[z]).col) && tests@[z].col.n == db.tables[t as int].len(),
                    y <= m,
                    out@.len() <= PRE_MAX,
                    forall|z: int| 0 <= z < out@.len() ==> (#[trigger] out@[z] as int) < n,
                decreases m - y,
            {
                let id = ids[y];
                if tests_pass(&tests, id as usize, usize::MAX, Ghost(n as nat)) {
                    if out.len() >= PRE_MAX {
                        return None;
                    }
                    out.push(id);
                }
                y = y + 1;
            }
        },
        None => {
            let mut r: usize = 0;
            while r < n
                invariant
                    n == db.tables[t as int].len(),
                    n < NULL_ID,
                    forall|z: int| 0 <= z < tests@.len() ==> tycol_wf((#[trigger] tests@[z]).col) && tests@[z].col.n == db.tables[t as int].len(),
                    r <= n,
                    out@.len() <= PRE_MAX,
                    forall|z: int| 0 <= z < out@.len() ==> (#[trigger] out@[z] as int) < n,
                decreases n - r,
            {
                if tests_pass(&tests, r, usize::MAX, Ghost(n as nat)) {
                    if out.len() >= PRE_MAX {
                        return None;
                    }
                    out.push(r as u32);
                }
                r = r + 1;
            }
        },
    }
    Some(out)
}

// ------------------------------------------------------------------------------------------- EXISTS

/// The answers of a lazy EXISTS plan for the candidate rows `ids` of input `k` (table `t`), on worker tasks.
fn semi_pre<'a, 'b>(env: &Env<'a, 'b>, sc: &IxScan<'a>, ty: &TyScan, neg: bool, k: usize, t: usize, ids: &Vec<u32>,
    workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>, Ghost(p): Ghost<Pred>) -> (r: Option<SemiPre>)
    requires
        env_ok(env, db),
        k < env.inputs@.len(),
        env.inputs@[k as int] == Input::<'a>::Base(t),
        scan_wf(db, *sc),
        ty_ok(db, *sc, *ty),
        forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==> #[trigger] ixsemi_ok(db, env_row(db, env, tup), p, *sc, neg),
        forall|i: int| 0 <= i < ids@.len() ==> (#[trigger] ids@[i] as int) < db.tables[t as int].len(),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(pr) ==> pr.k == k && semi_pre_ok(db, env, p, pr),
{
    proof {
        assert(inputs_wf(db, env.inputs@));
        assert(input_wf(db, &env.inputs@[k as int]));
        assert(tables_ok(env.tabs, db));
        assert(table_ok(env.tabs, db, t as int));
    }
    let job = row_job(env, k, t, sc, ty, neg, Ghost(db))?;
    let n = ids.len();
    let mut idc: Vec<u32> = Vec::with_capacity(n);
    idc.extend_from_slice(ids.as_slice());
    proof {
        assert forall|j: int| 0 <= j < ids@.len() implies #[trigger] idc@[j] == ids@[j] by {
            assert(vstd::pervasive::cloned::<u32>(ids@[j], idc@[j]));
        }
        assert(idc@ =~= ids@);
    }
    let mut cols: Vec<Vec<u32>> = Vec::with_capacity(1);
    cols.push(idc);
    let ghost jg = job;
    let ghost cg = cols@;
    proof {
        assert(cg[0]@ == ids@);
        lemma_row_job_wf(db, *sc, *ty, job, t as int, ids@, cg);
    }
    let hi = sc.ctx2.len();
    let keep = run_semi(job, cols, n, workers, dispatch, Ghost(db), Ghost(sc.t as int), Ghost(sc.kpos - hi))?;
    let nt = env.tabs.rows[t];
    let mut st: Vec<u8> = vec![0u8; nt];
    let mut i: usize = 0;
    while i < n
        invariant
            n == ids@.len(),
            keep@.len() == n,
            st@.len() == nt,
            nt == db.tables[t as int].len(),
            forall|y: int| 0 <= y < ids@.len() ==> (#[trigger] ids@[y] as int) < db.tables[t as int].len(),
            forall|y: int| 0 <= y < n ==> #[trigger] keep@[y] == (job_has(jg, cg, y) != jg.neg),
            i <= n,
            forall|r: int| 0 <= r < nt && #[trigger] st@[r] != 0 ==> exists|y: int| 0 <= y < i && ids@[y] as int == r
                && st@[r] == (if keep@[y] { 2u8 } else { 1u8 }),
        decreases n - i,
    {
        let r = ids[i] as usize;
        let code: u8 = if keep[i] { 2 } else { 1 };
        let ghost s0 = st@;
        st.set(r, code);
        proof {
            assert forall|r2: int| 0 <= r2 < nt && #[trigger] st@[r2] != 0 implies exists|y: int| 0 <= y < i + 1 && ids@[y] as int == r2
                && st@[r2] == (if keep@[y] { 2u8 } else { 1u8 }) by {
                if r2 == r as int {
                    assert(ids@[i as int] as int == r2);
                } else {
                    assert(s0[r2] == st@[r2]);
                    let y = choose|y: int| 0 <= y < i && ids@[y] as int == r2 && s0[r2] == (if keep@[y] { 2u8 } else { 1u8 });
                    assert(0 <= y < i + 1 && ids@[y] as int == r2 && st@[r2] == (if keep@[y] { 2u8 } else { 1u8 }));
                }
            }
        }
        i = i + 1;
    }
    let pr = SemiPre { k, st };
    proof {
        let ghost stv = pr.st@;
        assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) && pr.k < tup.len() && (tup[pr.k as int] as int) < stv.len()
            && stv[tup[pr.k as int] as int] != 0 implies
            #[trigger] eval_pred(db, env_row(db, env, tup), p) == Ok::<Truth, SqlError>(truth_of(stv[tup[pr.k as int] as int] == 2)) by {
            let r = tup[k as int] as int;
            let y = choose|y: int| 0 <= y < n && ids@[y] as int == r && stv[r] == (if keep@[y] { 2u8 } else { 1u8 });
            let row = env_row(db, env, tup);
            assert(ixsemi_ok(db, row, p, *sc, neg));
            assert(full_tuple(db, env.inputs@, tup));
            lemma_rsrc(jg.okey, TyFam::Int, cg, y);
            assert(row[sc.opos as int] == osrc_val(jg.okey, TyFam::Int, cg, y));
            assert forall|q: int| 0 <= q < sc.rops@.len() implies #[trigger] row[sc.ros@[q] as int]
                == osrc_val(jg.osrc@[q], jg.rcols@[q].fam, cg, y) by {
                lemma_rsrc(jg.osrc@[q], jg.rcols@[q].fam, cg, y);
                assert(env_row(db, env, tup)[sc.ros@[q] as int] == osrc_rval(jg.osrc@[q], jg.rcols@[q].fam, tup[k as int] as int));
            }
            lemma_job_has(db, *sc, *ty, jg, cg, n as nat, y, row);
        }
    }
    Some(pr)
}

// ------------------------------------------------------------------------------------------- aggregates

/// The argument value of the aggregate on inner row `rid` with argument column `acol` (`None`: no argument).
pub open spec fn aval(acol: Option<TyCol>, rid: int) -> Val {
    match acol {
        Some(c) => ty_val(c, rid),
        None => Val::Null,
    }
}

/// The argument values of the matching rows of tuple `i` among the first `m` positions of its bucket from `b`.
pub open spec fn targs(job: SemiJob, cols: Seq<Vec<u32>>, i: int, acol: Option<TyCol>, b: int, m: int) -> Seq<Val>
    decreases m,
{
    if m <= 0 {
        Seq::empty()
    } else {
        let rid = kix_row(job.kix, b + m - 1);
        if tmatch(job, cols, i, rid) {
            targs(job, cols, i, acol, b, m - 1).push(aval(acol, rid))
        } else {
            targs(job, cols, i, acol, b, m - 1)
        }
    }
}

/// The argument column of aggregate `agg` over table `t` (inner positions from `hi`): `Some(None)` for COUNT(*),
/// `Some(Some(c))` when the argument is an integer-family column `c` of the table.
fn agg_col(agg: &EAgg, tb: &Tables, t: usize, hi: usize, Ghost(db): Ghost<Database>, Ghost(c2): Ghost<Row>) -> (r: Option<Option<TyCol>>)
    requires
        tables_ok(tb, db),
        t < TABLE_COUNT,
        c2.len() == hi,
    ensures
        r matches Some(acol) ==> (acol matches Some(c) ==> tycol_wf(c) && c.n == db.tables[t as int].len())
            && forall|rid: int| 0 <= rid < db.tables[t as int].len() ==>
                #[trigger] agg_arg(db, c2 + db.tables[t as int][rid], view_agg(*agg)) == Ok::<Val, SqlError>(aval(acol, rid)),
{
    let e: &EExpr = match agg {
        EAgg::CountStar => { return Some(None); },
        EAgg::Count(e) => e,
        EAgg::Sum { arg, .. } => arg,
        EAgg::Avg { arg, .. } => arg,
        EAgg::Min(e) => e,
        EAgg::Max(e) => e,
        EAgg::DistinctAgg(_) => { return None; },
    };
    proof {
        assert forall|env: Row| #[trigger] agg_arg(db, env, view_agg(*agg)) == eval_expr(db, env, view_expr(*e)) by {
            match agg {
                EAgg::Count(e1) => { assert(e1 == e); },
                EAgg::Sum { arg, .. } => { assert(arg == e); },
                EAgg::Avg { arg, .. } => { assert(arg == e); },
                EAgg::Min(e1) => { assert(e1 == e); },
                EAgg::Max(e1) => { assert(e1 == e); },
                _ => {},
            }
        }
    }
    let i = match e {
        EExpr::Col(i) => *i,
        _ => { return None; },
    };
    proof {
        assert(table_ok(tb, db, t as int));
    }
    if i < hi || i - hi >= tb.ncols[t] {
        return None;
    }
    let c = ty_col(tb, t, i - hi, Ghost(db))?;
    proof {
        assert forall|rid: int| 0 <= rid < db.tables[t as int].len() implies
            #[trigger] agg_arg(db, c2 + db.tables[t as int][rid], view_agg(*agg)) == Ok::<Val, SqlError>(aval(Some(c), rid)) by {
            lemma_table_row(db, t as int, rid);
            let r = db.tables[t as int][rid];
            assert(agg_arg(db, c2 + r, view_agg(*agg)) == eval_expr(db, c2 + r, view_expr(*e)));
            assert(view_expr(*e) == Expr::Col(i as nat));
            assert((c2 + r)[i as int] == r[i - hi]);
            assert(ty_val(c, rid) == r[i - hi]);
        }
    }
    Some(Some(c))
}

fn aval_exec(acol: &Option<TyCol>, rid: usize, Ghost(n): Ghost<nat>) -> (r: Option<SVal<'static>>)
    requires
        *acol matches Some(c) ==> tycol_wf(c) && c.n == n,
        rid < n,
    ensures
        r matches Some(v) ==> v@ == aval(*acol, rid as int) && sval_ok(v),
{
    match acol {
        None => Some(SVal::Null),
        Some(c) => {
            let x = ty_get(c, rid);
            match c.fam {
                TyFam::Int => {
                    if x < i64::MIN as i128 || x > i64::MAX as i128 {
                        None
                    } else {
                        Some(SVal::Int(x as i64))
                    }
                },
                TyFam::Date => {
                    if x < i32::MIN as i128 || x > i32::MAX as i128 {
                        return None;
                    }
                    let d = x - 10957;
                    if d < i32::MIN as i128 || d > i32::MAX as i128 {
                        None
                    } else {
                        Some(SVal::Date(d as i32))
                    }
                },
                TyFam::Num(s) => Some(SVal::Num(x, s)),
            }
        },
    }
}

fn tmatch_at(job: &SemiJob, cols: &Vec<Vec<u32>>, i: usize, rid: usize, Ghost(db): Ghost<Database>, Ghost(t): Ghost<int>,
    Ghost(kc): Ghost<int>, Ghost(n): Ghost<nat>) -> (r: bool)
    requires
        job_wf(db, *job, t, kc, cols@, n),
        i < n,
        rid < job.ni,
    ensures
        r == tmatch(*job, cols@, i as int, rid as int),
    no_unwind
{
    // The residuals first (usually the more selective), then the rest.
    let nr = job.rcols.len();
    let mut q: usize = 0;
    while q < nr
        invariant
            job_wf(db, *job, t, kc, cols@, n),
            i < n,
            rid < job.ni,
            nr == job.rcols@.len(),
            q <= nr,
            forall|y: int| 0 <= y < q ==> #[trigger] jres_holds(*job, cols@, i as int, rid as int, y),
        decreases nr - q,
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
            return false;
        }
        q = q + 1;
    }
    chks_eval(&job.chks, rid, Ghost(job.ni as nat))
}

/// Inner row `rid` passes the residual comparisons with tuple `i` (the checks are not evaluated).
fn tres_at(job: &SemiJob, cols: &Vec<Vec<u32>>, i: usize, rid: usize, Ghost(db): Ghost<Database>, Ghost(t): Ghost<int>,
    Ghost(kc): Ghost<int>, Ghost(n): Ghost<nat>) -> (r: bool)
    requires
        job_wf(db, *job, t, kc, cols@, n),
        i < n,
        rid < job.ni,
    ensures
        r == forall|q: int| 0 <= q < job.rcols@.len() ==> #[trigger] jres_holds(*job, cols@, i as int, rid as int, q),
    no_unwind
{
    let nr = job.rcols.len();
    let mut q: usize = 0;
    while q < nr
        invariant
            job_wf(db, *job, t, kc, cols@, n),
            i < n,
            rid < job.ni,
            nr == job.rcols@.len(),
            q <= nr,
            forall|y: int| 0 <= y < q ==> #[trigger] jres_holds(*job, cols@, i as int, rid as int, y),
        decreases nr - q,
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
            return false;
        }
        q = q + 1;
    }
    true
}

/// Largest bucket whose per-position check results a task keeps for the candidates sharing it.
pub const FLAG_MAX: usize = 4096;

/// `fl[0 .. e - b]` holds, per position of the bucket `[b, e)`, whether its inner row passes the job's checks.
pub open spec fn flags_ok(job: SemiJob, fl: Seq<u8>, b: int, e: int) -> bool {
    &&& 0 <= b <= e
    &&& e - b <= fl.len()
    &&& forall|q: int| 0 <= q < e - b ==> (#[trigger] fl[q] != 0) == chks_hold(job.chks@, kix_row(job.kix, b + q))
}

/// The bucket `[b, e)` of tuple `i`'s outer key (`None`: the key is NULL).
fn bucket_of(job: &SemiJob, cols: &Vec<Vec<u32>>, i: usize, Ghost(db): Ghost<Database>, Ghost(t): Ghost<int>,
    Ghost(kc): Ghost<int>, Ghost(n): Ghost<nat>) -> (r: Option<(usize, usize)>)
    requires
        job_wf(db, *job, t, kc, cols@, n),
        i < n,
    ensures
        r matches Some((b, e)) ==> (b as int, e as int) == kbounds(job.kix, okey_of(*job, cols@, i as int))
            && kix_facts(job.kix, db.tables[t], kc, okey_of(*job, cols@, i as int)) && b <= e,
    no_unwind
{
    let xk = match osrc_get(&job.okey, cols, i, Ghost(TyFam::Int), Ghost(n)) {
        Some(x) => x,
        None => { return None; },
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
    let (b, e) = kix_range(&job.kix, xk as i64, Ghost(db.tables[t]), Ghost(kc));
    Some((b, e))
}

fn fill_flags(job: &SemiJob, fl: &mut Vec<u8>, b: usize, e: usize, Ghost(db): Ghost<Database>, Ghost(t): Ghost<int>,
    Ghost(kc): Ghost<int>, Ghost(x): Ghost<int>)
    requires
        0 <= t < db.tables.len(),
        job.ni == db.tables[t].len(),
        chks_wf(job.chks@, job.ni as nat),
        (b as int, e as int) == kbounds(job.kix, x),
        kix_facts(job.kix, db.tables[t], kc, x),
        b <= e,
        e - b <= old(fl)@.len(),
    ensures
        final(fl)@.len() == old(fl)@.len(),
        flags_ok(*job, final(fl)@, b as int, e as int),
    no_unwind
{
    let ghost rows = db.tables[t];
    let mut p = b;
    while p < e
        invariant
            0 <= t < db.tables.len(),
            rows == db.tables[t],
            job.ni == rows.len(),
            chks_wf(job.chks@, job.ni as nat),
            (b as int, e as int) == kbounds(job.kix, x),
            kix_facts(job.kix, rows, kc, x),
            b <= p <= e,
            e - b <= fl@.len(),
            fl@.len() == old(fl)@.len(),
            forall|q: int| 0 <= q < p - b ==> (#[trigger] fl@[q] != 0) == chks_hold(job.chks@, kix_row(job.kix, b + q)),
        decreases e - p,
    {
        let rid = kix_row_exec(&job.kix, p);
        proof {
            assert(0 <= kix_row(job.kix, p as int) < rows.len());
        }
        let c = chks_eval(&job.chks, rid, Ghost(job.ni as nat));
        let ghost before = fl@;
        put(fl, p - b, if c { 1u8 } else { 0u8 });
        proof {
            assert forall|q: int| 0 <= q < p + 1 - b implies (#[trigger] fl@[q] != 0) == chks_hold(job.chks@, kix_row(job.kix, b + q)) by {
                if q < p - b {
                    assert(fl@[q] == before[q]);
                } else {
                    assert(b + q == p);
                }
            }
        }
        p = p + 1;
    }
}

proof fn lemma_tmatch_rows<'c>(db: Database, sc: IxScan<'c>, ty: TyScan, job: SemiJob, cols: Seq<Vec<u32>>, n: nat, i: int,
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
        row[sc.opos as int] == Val::Int(okey_of(job, cols, i)),
        forall|rid: int| 0 <= rid < db.tables[sc.t as int].len() && db.tables[sc.t as int][rid][sc.kpos - sc.ctx2@.len()]
            == Val::Int(okey_of(job, cols, i)) ==>
            #[trigger] tmatch(job, cols, i, rid) == scan_match(db, sc, row)(db.tables[sc.t as int][rid]),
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
}

proof fn lemma_targs<'c>(db: Database, sc: IxScan<'c>, ty: TyScan, job: SemiJob, cols: Seq<Vec<u32>>, n: nat, i: int,
    row: Row, ag: Agg, acol: Option<TyCol>)
    requires
        scan_wf(db, sc),
        ty_ok(db, sc, ty),
        scan_row_ok(sc, row),
        job_of(job, sc, ty, job.neg),
        job_wf(db, job, sc.t as int, sc.kpos - sc.ctx2@.len(), cols, n),
        0 <= i < n,
        row[sc.opos as int] == osrc_val(job.okey, TyFam::Int, cols, i),
        forall|q: int| 0 <= q < sc.rops@.len() ==> #[trigger] row[sc.ros@[q] as int] == osrc_val(job.osrc@[q], job.rcols@[q].fam, cols, i),
        forall|rid: int| 0 <= rid < db.tables[sc.t as int].len() ==>
            #[trigger] agg_arg(db, svals_view(sc.ctx2@) + db.tables[sc.t as int][rid], ag) == Ok::<Val, SqlError>(aval(acol, rid)),
    ensures ({
        let (b, e) = kbounds(job.kix, okey_of(job, cols, i));
        targs(job, cols, i, acol, b, e - b) == ix_args(db, sc, ag, row)
    }),
{
    let t = sc.t as int;
    let rows = db.tables[t];
    let hi = sc.ctx2@.len();
    let kc = sc.kpos - hi;
    let c2 = svals_view(sc.ctx2@);
    let f = scan_match(db, sc, row);
    lemma_tmatch_rows(db, sc, ty, job, cols, n, i, row);
    let x = okey_of(job, cols, i);
    assert(kix_facts(sc.kix, rows, kc, x));
    let (b, e) = kbounds(job.kix, x);
    assert forall|m: int| 0 <= m <= e - b implies
        #[trigger] targs(job, cols, i, acol, b, m) == args_of_rows(db, c2, ag, keep(bseq(rows, sc.kix, b, m), f)) by {
        lemma_targs_prefix(db, sc, job, cols, i, row, ag, acol, b, e, m);
    }
    let idx = bids(sc.kix, b, e - b);
    assert forall|m: int| 0 <= m < idx.len() implies 0 <= #[trigger] idx[m] < rows.len() by {
        assert(0 <= kix_row(sc.kix, b + m) < rows.len());
    }
    assert forall|m1: int, m2: int| 0 <= m1 < m2 < idx.len() implies #[trigger] idx[m1] < #[trigger] idx[m2] by {
        assert(kix_row(sc.kix, b + m1) < kix_row(sc.kix, b + m2));
    }
    assert forall|r: int| 0 <= r < rows.len() && f(#[trigger] rows[r]) implies exists|m: int| 0 <= m < idx.len() && #[trigger] idx[m] == r by {
        assert(rows[r][kc] == Val::Int(x));
        let p2 = choose|p2: int| b <= p2 < e && #[trigger] kix_row(sc.kix, p2) == r;
        assert(idx[p2 - b] == r);
    }
    lemma_keep_sub(rows, idx, f);
    assert(idx.map_values(|r: int| rows[r]) =~= bseq(rows, sc.kix, b, e - b));
}

proof fn lemma_targs_prefix<'c>(db: Database, sc: IxScan<'c>, job: SemiJob, cols: Seq<Vec<u32>>, i: int, row: Row, ag: Agg,
    acol: Option<TyCol>, b: int, e: int, m: int)
    requires
        job.kix == sc.kix,
        sc.t < TABLE_COUNT,
        (b, e) == kbounds(job.kix, okey_of(job, cols, i)),
        kix_facts(sc.kix, db.tables[sc.t as int], sc.kpos - sc.ctx2@.len(), okey_of(job, cols, i)),
        0 <= m <= e - b,
        forall|rid: int| 0 <= rid < db.tables[sc.t as int].len() && db.tables[sc.t as int][rid][sc.kpos - sc.ctx2@.len()]
            == Val::Int(okey_of(job, cols, i)) ==>
            #[trigger] tmatch(job, cols, i, rid) == scan_match(db, sc, row)(db.tables[sc.t as int][rid]),
        forall|rid: int| 0 <= rid < db.tables[sc.t as int].len() ==>
            #[trigger] agg_arg(db, svals_view(sc.ctx2@) + db.tables[sc.t as int][rid], ag) == Ok::<Val, SqlError>(aval(acol, rid)),
    ensures
        targs(job, cols, i, acol, b, m) == args_of_rows(db, svals_view(sc.ctx2@), ag,
            keep(bseq(db.tables[sc.t as int], sc.kix, b, m), scan_match(db, sc, row))),
    decreases m,
{
    let rows = db.tables[sc.t as int];
    let c2 = svals_view(sc.ctx2@);
    let f = scan_match(db, sc, row);
    if m == 0 {
        assert(keep(bseq(rows, sc.kix, b, 0), f) =~= Seq::<Row>::empty());
        assert(args_of_rows(db, c2, ag, Seq::<Row>::empty()) =~= Seq::<Val>::empty());
    } else {
        lemma_targs_prefix(db, sc, job, cols, i, row, ag, acol, b, e, m - 1);
        let rid = kix_row(sc.kix, b + m - 1);
        assert(0 <= rid < rows.len() && rows[rid][sc.kpos - sc.ctx2@.len()] == Val::Int(okey_of(job, cols, i)));
        assert(bseq(rows, sc.kix, b, m) =~= bseq(rows, sc.kix, b, m - 1).push(rows[rid]));
        crate::link::join::lemma_keep_push(bseq(rows, sc.kix, b, m - 1), rows[rid], f);
        let k0 = keep(bseq(rows, sc.kix, b, m - 1), f);
        assert(tmatch(job, cols, i, rid) == f(rows[rid]));
        if f(rows[rid]) {
            assert(agg_arg(db, c2 + rows[rid], ag) == Ok::<Val, SqlError>(aval(acol, rid)));
            assert(args_of_rows(db, c2, ag, k0.push(rows[rid])) =~= args_of_rows(db, c2, ag, k0).push(aval(acol, rid)));
        }
    }
}

/// The aggregate and its scalar for candidate `i` (typed walk of its bucket; `None`: not computed).
fn agg_at<'c>(job: &SemiJob, cols: &Vec<Vec<u32>>, i: usize, agg: &EAgg, acol: &Option<TyCol>, mul: Option<(i128, u32, bool)>,
    Ghost(db): Ghost<Database>, Ghost(t): Ghost<int>, Ghost(kc): Ghost<int>, Ghost(n): Ghost<nat>) -> (r: Option<SVal<'static>>)
    requires
        job_wf(db, *job, t, kc, cols@, n),
        i < n,
        *acol matches Some(c) ==> tycol_wf(c) && c.n == job.ni,
    ensures
        r matches Some(sv) ==> ({
            let (b, e) = kbounds(job.kix, okey_of(*job, cols@, i as int));
            match agg_value(view_agg(*agg), targs(*job, cols@, i as int, *acol, b, e - b)) {
                Ok(v) => mul_scalar(mul, v) == Ok::<Val, SqlError>(sv@),
                Err(_) => false,
            }
        }),
{
    let ghost rows = db.tables[t];
    let xk = match osrc_get(&job.okey, cols, i, Ghost(TyFam::Int), Ghost(n)) {
        Some(x) => x,
        None => { return None; },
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
    let mut c: i64 = 0;
    let mut s: i128 = 0;
    let mut scl: u32 = 0;
    let mut ext: SVal<'static> = SVal::Null;
    let ghost ag = view_agg(*agg);
    let ghost mut vs: Seq<Val> = Seq::empty();
    proof {
        assert(crate::spec::relation::num_sum(Seq::<Val>::empty()) == (0int, 0nat));
        assert(targs(*job, cols@, i as int, *acol, b as int, 0) == Seq::<Val>::empty());
    }
    let mut p = b;
    while p < e
        invariant
            job_wf(db, *job, t, kc, cols@, n),
            rows == db.tables[t],
            i < n,
            *acol matches Some(c) ==> tycol_wf(c) && c.n == job.ni,
            x as int == okey_of(*job, cols@, i as int),
            kix_facts(job.kix, rows, kc, x as int),
            (b as int, e as int) == kbounds(job.kix, x as int),
            b <= p <= e,
            ag == view_agg(*agg),
            vs == targs(*job, cols@, i as int, *acol, b as int, p - b),
            crate::agent::aggregation::general_group_by::cell_rel(ag, c as int, s as int, ext@, scl as int, vs),
            c >= 0,
            sval_ok(ext),
        decreases e - p,
    {
        let rid = kix_row_exec(&job.kix, p);
        proof {
            assert(0 <= kix_row(job.kix, p as int) < rows.len());
            assert(rid == kix_row(job.kix, b + (p + 1 - b) - 1));
        }
        if tmatch_at(job, cols, i, rid, Ghost(db), Ghost(t), Ghost(kc), Ghost(n)) {
            let v = aval_exec(acol, rid, Ghost(job.ni as nat))?;
            let (c2n, s2, sc2, x2) = agg_step(agg, c, s, scl, ext, v, Ghost(vs))?;
            proof {
                vs = vs.push(v@);
                assert(vs == targs(*job, cols@, i as int, *acol, b as int, p + 1 - b));
            }
            c = c2n;
            s = s2;
            scl = sc2;
            ext = x2;
        } else {
            proof {
                assert(vs == targs(*job, cols@, i as int, *acol, b as int, p + 1 - b));
            }
        }
        p = p + 1;
    }
    let v = agg_final(agg, c, s, scl, ext, Ghost(vs))?;
    match mul {
        None => Some(v),
        Some((c0, s0, left)) => {
            // A numeric (or NULL) scalar: the product of the coefficients at the sum of the scales, without the
            // general evaluator.
            match v {
                SVal::Null => { return Some(SVal::Null); },
                SVal::Num(c, sc) => {
                    if sc <= u32::MAX - s0 {
                        match c0.checked_mul(c) {
                            Some(pc) => {
                                proof {
                                    crate::spec::numeric::lemma_num_in_range_small(pc as int, (s0 + sc) as nat);
                                    assert(c0 as int * c as int == c as int * c0 as int) by (nonlinear_arith);
                                }
                                return Some(SVal::Num(pc, s0 + sc));
                            },
                            None => {},
                        }
                    }
                },
                _ => {},
            }
            let kv = SVal::Num(c0, s0);
            if left { arith_sval(ArithOp::Mul, NumKind::Numeric, kv, v) } else { arith_sval(ArithOp::Mul, NumKind::Numeric, v, kv) }
        },
    }
}

// ------------------------------------------------------------------------------------------- parallel typed aggregates

/// The accumulator of an aggregate a worker task computes with typed reads: COUNT(*), COUNT(column), or the
/// count and exact sum of SUM / AVG of `kind`.
#[derive(Clone, Copy)]
pub enum TAgg {
    CountStar,
    Count,
    Sum(NumKind),
}

pub open spec fn tagg_ok(ta: TAgg, ag: Agg) -> bool {
    match ta {
        TAgg::CountStar => ag is CountStar,
        TAgg::Count => ag is Count,
        TAgg::Sum(k) => match ag {
            Agg::Sum { kind, .. } => kind == k,
            Agg::Avg { kind, .. } => kind == k,
            _ => false,
        },
    }
}

/// The typed accumulator of `agg` (`None`: MIN, MAX, DISTINCT).
fn tagg_of(agg: &EAgg) -> (r: Option<TAgg>)
    ensures r matches Some(ta) ==> tagg_ok(ta, view_agg(*agg)),
{
    match agg {
        EAgg::CountStar => Some(TAgg::CountStar),
        EAgg::Count(_) => Some(TAgg::Count),
        EAgg::Sum { kind, .. } => Some(TAgg::Sum(*kind)),
        EAgg::Avg { kind, .. } => Some(TAgg::Sum(*kind)),
        _ => None,
    }
}

pub open spec fn tacol_ok(ta: TAgg, acol: Option<TyCol>) -> bool {
    (ta is CountStar) == (acol is None)
}

fn tagg_step(ta: TAgg, acol: &Option<TyCol>, rid: usize, c: i64, s: i128, sc: u32, Ghost(ag): Ghost<Agg>,
    Ghost(vs): Ghost<Seq<Val>>, Ghost(n): Ghost<nat>) -> (r: Option<(i64, i128, u32)>)
    requires
        tagg_ok(ta, ag),
        tacol_ok(ta, *acol),
        crate::agent::aggregation::general_group_by::cell_rel(ag, c as int, s as int, Val::Null, sc as int, vs),
        c >= 0,
        *acol matches Some(col) ==> tycol_wf(col) && col.n == n,
        rid < n,
    ensures
        r matches Some((c2, s2, sc2)) ==> c2 >= 0
            && crate::agent::aggregation::general_group_by::cell_rel(ag, c2 as int, s2 as int, Val::Null, sc2 as int, vs.push(aval(*acol, rid as int))),
    no_unwind
{
    let ghost v = aval(*acol, rid as int);
    proof {
        assert(vs.push(v).drop_last() =~= vs);
        assert(vs.push(v).last() == v);
    }
    match ta {
        TAgg::CountStar => {
            let c2 = match inc_i64(c) {
                Some(x) => x,
                None => { return None; },
            };
            Some((c2, s, sc))
        },
        TAgg::Count => {
            let c2 = match inc_i64(c) {
                Some(x) => x,
                None => { return None; },
            };
            proof {
                assert(!(v is Null));
            }
            Some((c2, s, sc))
        },
        TAgg::Sum(kind) => match acol {
            Some(col) => {
                let k = ty_get(col, rid);
                match col.fam {
                    TyFam::Num(s0) => match kind {
                        NumKind::Numeric => {
                            let (s2, sc2) = match num_add_step(s, sc, k, s0) {
                                Some(x) => x,
                                None => { return None; },
                            };
                            let c2 = match inc_i64(c) {
                                Some(x) => x,
                                None => { return None; },
                            };
                            proof {
                                crate::agent::aggregation::general_group_by::lemma_sum_step(kind, c as int, s as int, sc as int, vs, v, c2 as int, s2 as int, sc2 as int);
                            }
                            Some((c2, s2, sc2))
                        },
                        _ => None,
                    },
                    TyFam::Int => match kind {
                        NumKind::Numeric => None,
                        _ => {
                            let s2 = match add_i128(s, k) {
                                Some(x) => x,
                                None => { return None; },
                            };
                            let c2 = match inc_i64(c) {
                                Some(x) => x,
                                None => { return None; },
                            };
                            proof {
                                crate::agent::aggregation::general_group_by::lemma_sum_step(kind, c as int, s as int, sc as int, vs, v, c2 as int, s2 as int, sc as int);
                            }
                            Some((c2, s2, sc))
                        },
                    },
                    TyFam::Date => None,
                }
            },
            None => None,
        },
    }
}

/// The typed accumulator of candidate `i` over its bucket: `(true, c, s, sc)` related to its argument values.
/// With `use_fl`, `fl` holds the check results of the bucket's positions (`flags_ok`): only the residuals are
/// evaluated, on the positions passing the checks.
fn tagg_at(job: &SemiJob, cols: &Vec<Vec<u32>>, i: usize, ta: TAgg, acol: &Option<TyCol>, fl: &Vec<u8>, use_fl: bool,
    Ghost(db): Ghost<Database>,
    Ghost(t): Ghost<int>, Ghost(kc): Ghost<int>, Ghost(n): Ghost<nat>, Ghost(ag): Ghost<Agg>) -> (r: (bool, i64, i128, u32))
    requires
        job_wf(db, *job, t, kc, cols@, n),
        i < n,
        tagg_ok(ta, ag),
        tacol_ok(ta, *acol),
        *acol matches Some(c) ==> tycol_wf(c) && c.n == job.ni,
        use_fl ==> ({
            let (b, e) = kbounds(job.kix, okey_of(*job, cols@, i as int));
            flags_ok(*job, fl@, b, e)
        }),
    ensures
        r.0 ==> r.1 >= 0 && ({
            let (b, e) = kbounds(job.kix, okey_of(*job, cols@, i as int));
            crate::agent::aggregation::general_group_by::cell_rel(ag, r.1 as int, r.2 as int, Val::Null, r.3 as int, targs(*job, cols@, i as int, *acol, b, e - b))
        }),
    no_unwind
{
    let ghost rows = db.tables[t];
    let xk = match osrc_get(&job.okey, cols, i, Ghost(TyFam::Int), Ghost(n)) {
        Some(x) => x,
        None => { return (false, 0, 0, 0); },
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
    let mut c: i64 = 0;
    let mut s: i128 = 0;
    let mut scl: u32 = 0;
    let ghost mut vs: Seq<Val> = Seq::empty();
    proof {
        assert(crate::spec::relation::num_sum(Seq::<Val>::empty()) == (0int, 0nat));
        assert(targs(*job, cols@, i as int, *acol, b as int, 0) == Seq::<Val>::empty());
    }
    let mut p = b;
    while p < e
        invariant
            job_wf(db, *job, t, kc, cols@, n),
            rows == db.tables[t],
            i < n,
            tagg_ok(ta, ag),
            tacol_ok(ta, *acol),
            *acol matches Some(c) ==> tycol_wf(c) && c.n == job.ni,
            x as int == okey_of(*job, cols@, i as int),
            kix_facts(job.kix, rows, kc, x as int),
            (b as int, e as int) == kbounds(job.kix, x as int),
            b <= p <= e,
            vs == targs(*job, cols@, i as int, *acol, b as int, p - b),
            crate::agent::aggregation::general_group_by::cell_rel(ag, c as int, s as int, Val::Null, scl as int, vs),
            c >= 0,
            use_fl ==> flags_ok(*job, fl@, b as int, e as int),
        decreases e - p,
    {
        if use_fl && fl[p - b] == 0 {
            // The row fails the checks: no match.
            proof {
                assert(fl@[p - b] != 0 == chks_hold(job.chks@, kix_row(job.kix, b + (p - b))));
                assert(kix_row(job.kix, b + (p + 1 - b) - 1) == kix_row(job.kix, p as int));
                assert(vs == targs(*job, cols@, i as int, *acol, b as int, p + 1 - b));
            }
            p = p + 1;
            continue;
        }
        let rid = kix_row_exec(&job.kix, p);
        proof {
            assert(0 <= kix_row(job.kix, p as int) < rows.len());
            assert(rid == kix_row(job.kix, b + (p + 1 - b) - 1));
        }
        let hit = if use_fl {
            proof {
                assert(fl@[p - b] != 0 == chks_hold(job.chks@, kix_row(job.kix, b + (p - b))));
            }
            tres_at(job, cols, i, rid, Ghost(db), Ghost(t), Ghost(kc), Ghost(n))
        } else {
            tmatch_at(job, cols, i, rid, Ghost(db), Ghost(t), Ghost(kc), Ghost(n))
        };
        proof {
            assert(hit == tmatch(*job, cols@, i as int, rid as int));
        }
        if hit {
            match tagg_step(ta, acol, rid, c, s, scl, Ghost(ag), Ghost(vs), Ghost(job.ni as nat)) {
                Some((c2n, s2, sc2)) => {
                    proof {
                        vs = vs.push(aval(*acol, rid as int));
                        assert(vs == targs(*job, cols@, i as int, *acol, b as int, p + 1 - b));
                    }
                    c = c2n;
                    s = s2;
                    scl = sc2;
                },
                None => { return (false, 0, 0, 0); },
            }
        } else {
            proof {
                assert(vs == targs(*job, cols@, i as int, *acol, b as int, p + 1 - b));
            }
        }
        p = p + 1;
    }
    (true, c, s, scl)
}

/// The typed accumulators of candidates `lo .. hi`.
pub struct AggTask {
    pub job: Arc<SemiJob>,
    pub cols: Arc<Vec<Vec<u32>>>,
    pub lo: usize,
    pub hi: usize,
    pub n: usize,
    pub ta: TAgg,
    pub acol: Option<TyCol>,
    pub out: Vec<(bool, i64, i128, u32)>,
    /// Scratch: the check results of the bucket shared by consecutive candidates (`fln` entries).
    pub fl: Vec<u8>,
    pub fln: usize,
    pub db: Ghost<Database>,
    pub t: Ghost<int>,
    pub kc: Ghost<int>,
    pub ag: Ghost<Agg>,
}

pub open spec fn acc_ok(job: SemiJob, cols: Seq<Vec<u32>>, i: int, acol: Option<TyCol>, ag: Agg, o: (bool, i64, i128, u32)) -> bool {
    o.0 ==> o.1 >= 0 && ({
        let (b, e) = kbounds(job.kix, okey_of(job, cols, i));
        crate::agent::aggregation::general_group_by::cell_rel(ag, o.1 as int, o.2 as int, Val::Null, o.3 as int, targs(job, cols, i, acol, b, e - b))
    })
}

impl WorkerTask for AggTask {
    type Output = Vec<(bool, i64, i128, u32)>;

    open spec fn pre(&self) -> bool {
        &&& job_wf(self.db@, *self.job, self.t@, self.kc@, (*self.cols)@, self.n as nat)
        &&& self.lo <= self.hi <= self.n
        &&& self.out@.len() == self.hi - self.lo
        &&& self.fl@.len() == self.fln
        &&& tagg_ok(self.ta, self.ag@)
        &&& tacol_ok(self.ta, self.acol)
        &&& (self.acol matches Some(c) ==> tycol_wf(c) && c.n == self.job.ni)
    }

    open spec fn post(&self, o: Vec<(bool, i64, i128, u32)>) -> bool {
        &&& o@.len() == self.hi - self.lo
        &&& forall|i: int| self.lo <= i < self.hi ==> #[trigger] acc_ok(*self.job, (*self.cols)@, i, self.acol, self.ag@, o@[i - self.lo])
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (o: Vec<(bool, i64, i128, u32)>) {
        let AggTask { job, cols, lo, hi, n, ta, acol, out, fl, fln, db, t, kc, ag } = self;
        let mut out = out;
        let mut fl = fl;
        let jr: &SemiJob = &*job;
        let cr: &Vec<Vec<u32>> = &*cols;
        // The bucket `[fb, fe)` whose check results `fl` holds (when `fv`).
        let mut fv = false;
        let mut fb: usize = 0;
        let mut fe: usize = 0;
        let mut i = lo;
        while i < hi
            invariant
                job_wf(db@, *jr, t@, kc@, cr@, n as nat),
                lo <= i <= hi <= n,
                out@.len() == hi - lo,
                fl@.len() == fln,
                fv ==> flags_ok(*jr, fl@, fb as int, fe as int),
                tagg_ok(ta, ag@),
                tacol_ok(ta, acol),
                acol matches Some(c) ==> tycol_wf(c) && c.n == jr.ni,
                forall|y: int| lo <= y < i ==> #[trigger] acc_ok(*jr, cr@, y, acol, ag@, out@[y - lo]),
            decreases hi - i,
        {
            // Consecutive candidates of one outer key share its bucket: its checks are evaluated once.
            let use_fl = match bucket_of(jr, cr, i, db, t, kc, Ghost(n as nat)) {
                Some((b, e)) => {
                    if fv && b == fb && e == fe {
                        true
                    } else if e - b >= 2 && e - b <= fln && i + 1 < hi {
                        match bucket_of(jr, cr, i + 1, db, t, kc, Ghost(n as nat)) {
                            Some((b2, e2)) => {
                                if b2 == b && e2 == e {
                                    fill_flags(jr, &mut fl, b, e, db, t, kc, Ghost(okey_of(*jr, cr@, i as int)));
                                    fv = true;
                                    fb = b;
                                    fe = e;
                                    true
                                } else {
                                    false
                                }
                            },
                            None => false,
                        }
                    } else {
                        false
                    }
                },
                None => false,
            };
            let r = tagg_at(jr, cr, i, ta, &acol, &fl, use_fl, db, t, kc, Ghost(n as nat), ag);
            let ghost before = out@;
            put(&mut out, i - lo, r);
            proof {
                assert forall|y: int| lo <= y < i + 1 implies #[trigger] acc_ok(*jr, cr@, y, acol, ag@, out@[y - lo]) by {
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

fn run_agg(job: SemiJob, cols: Vec<Vec<u32>>, n: usize, ta: TAgg, acol: Option<TyCol>, workers: usize, dispatch: &mut Dispatch,
    Ghost(db): Ghost<Database>, Ghost(t): Ghost<int>, Ghost(kc): Ghost<int>, Ghost(ag): Ghost<Agg>)
    -> (r: Option<(Vec<Vec<(bool, i64, i128, u32)>>, Vec<usize>)>)
    requires
        job_wf(db, job, t, kc, cols@, n as nat),
        1 <= workers <= MAX_WORKERS,
        tagg_ok(ta, ag),
        tacol_ok(ta, acol),
        acol matches Some(c) ==> tycol_wf(c) && c.n == job.ni,
    ensures
        // The accumulators per task: `outs[y][z]` of candidate `los[y] + z` (no concatenation on the calling thread).
        r matches Some((outs, los)) ==> outs@.len() == los@.len()
            && (forall|y: int| 0 <= y < outs@.len() ==> los@[y] + (#[trigger] outs@[y])@.len() <= n)
            && forall|y: int, z: int| #![trigger outs@[y]@[z]] 0 <= y < outs@.len() && 0 <= z < outs@[y]@.len() ==>
                acc_ok(job, cols@, los@[y] + z, acol, ag, outs@[y]@[z]),
{
    let ghost jg = job;
    let ghost cg = cols@;
    let chunk: usize = 4096;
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
    let mut tasks: Vec<AggTask> = Vec::with_capacity(nt);
    let mut i: usize = 0;
    while i < nt
        invariant
            i <= nt,
            1 <= nt <= MAX_WORKERS,
            size * nt <= n,
            *ja == jg,
            (*ca)@ == cg,
            job_wf(db, jg, t, kc, cg, n as nat),
            tagg_ok(ta, ag),
            tacol_ok(ta, acol),
            acol matches Some(c) ==> tycol_wf(c) && c.n == jg.ni,
            tasks@.len() == i,
            forall|y: int| 0 <= y < i ==> {
                &&& (#[trigger] tasks@[y]).pre()
                &&& *tasks@[y].job == jg
                &&& (*tasks@[y].cols)@ == cg
                &&& tasks@[y].acol == acol
                &&& tasks@[y].ag@ == ag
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
        let out: Vec<(bool, i64, i128, u32)> = crate::gendb_entry::work::filled(hi - lo, (false, 0i64, 0i128, 0u32));
        let fl: Vec<u8> = crate::gendb_entry::work::filled(FLAG_MAX, 0u8);
        let task = AggTask { job: ja.clone(), cols: ca.clone(), lo, hi, n, ta, acol, out, fl, fln: FLAG_MAX, db: Ghost(db), t: Ghost(t),
            kc: Ghost(kc), ag: Ghost(ag) };
        proof {
            assert(task.pre());
        }
        tasks.push(task);
        i = i + 1;
    }
    let ghost tg = tasks@;
    let outs: Vec<Vec<(bool, i64, i128, u32)>> = if nt == 1 {
        let mut tasks = tasks;
        let task = tasks.pop().unwrap();
        proof { assert(task == tg[0]); }
        let o = task.run();
        let mut v: Vec<Vec<(bool, i64, i128, u32)>> = Vec::with_capacity(1);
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
    let mut los: Vec<usize> = Vec::with_capacity(nt);
    let mut y: usize = 0;
    while y < nt
        invariant
            1 <= nt <= MAX_WORKERS,
            size * nt <= n,
            outs@.len() == nt,
            tg.len() == nt,
            y <= nt,
            los@.len() == y,
            forall|z: int| 0 <= z < nt ==> {
                &&& #[trigger] tg[z].post(outs@[z])
                &&& *tg[z].job == jg
                &&& (*tg[z].cols)@ == cg
                &&& tg[z].acol == acol
                &&& tg[z].ag@ == ag
                &&& tg[z].lo == z * size
                &&& tg[z].hi == if z + 1 == nt { n as int } else { (z + 1) * size }
            },
            forall|z: int| 0 <= z < y ==> #[trigger] los@[z] == tg[z].lo,
        decreases nt - y,
    {
        proof {
            assert(y * size <= n) by (nonlinear_arith) requires y < nt, size * nt <= n, size >= 0;
        }
        let lo = y * size;
        let ghost l0 = los@;
        los.push(lo);
        proof {
            assert(tg[y as int].post(outs@[y as int]));
            assert(tg[y as int].lo == y * size);
            assert forall|z: int| 0 <= z < y + 1 implies #[trigger] los@[z] == tg[z].lo by {
                if z < y { assert(los@[z] == l0[z]); }
            }
        }
        y = y + 1;
    }
    proof {
        assert forall|y2: int| 0 <= y2 < outs@.len() implies los@[y2] + (#[trigger] outs@[y2])@.len() <= n by {
            assert(tg[y2].post(outs@[y2]));
            assert(los@[y2] == tg[y2].lo);
            if y2 + 1 < nt {
                assert((y2 + 1) * size <= n) by (nonlinear_arith) requires y2 + 1 < nt, size * nt <= n, size >= 0;
                assert((y2 + 1) * size == y2 * size + size) by (nonlinear_arith);
            }
        }
        assert forall|y2: int, z: int| #![trigger outs@[y2]@[z]] 0 <= y2 < outs@.len() && 0 <= z < outs@[y2]@.len() implies
            acc_ok(jg, cg, los@[y2] + z, acol, ag, outs@[y2]@[z]) by {
            assert(tg[y2].post(outs@[y2]));
            assert(los@[y2] == tg[y2].lo);
            let lo = tg[y2].lo as int;
            assert(acc_ok(jg, cg, lo + z, acol, ag, outs@[y2]@[(lo + z) - lo]));
        }
    }
    Some((outs, los))
}

/// `v` times the plan's literal factor (`mul`), or `v` itself.
fn mul_by<'v>(mul: Option<(i128, u32, bool)>, v: SVal<'v>) -> (r: Option<SVal<'v>>)
    ensures r matches Some(sv) ==> mul_scalar(mul, v@) == Ok::<Val, SqlError>(sv@),
{
    match mul {
        None => Some(v),
        Some((c0, s0, left)) => {
            // A numeric (or NULL) scalar: the product of the coefficients at the sum of the scales, without the
            // general evaluator.
            match v {
                SVal::Null => { return Some(SVal::Null); },
                SVal::Num(c, sc) => {
                    if sc <= u32::MAX - s0 {
                        match c0.checked_mul(c) {
                            Some(pc) => {
                                proof {
                                    crate::spec::numeric::lemma_num_in_range_small(pc as int, (s0 + sc) as nat);
                                    assert(c0 as int * c as int == c as int * c0 as int) by (nonlinear_arith);
                                }
                                return Some(SVal::Num(pc, s0 + sc));
                            },
                            None => {},
                        }
                    }
                },
                _ => {},
            }
            let kv = SVal::Num(c0, s0);
            if left { arith_sval(ArithOp::Mul, NumKind::Numeric, kv, v) } else { arith_sval(ArithOp::Mul, NumKind::Numeric, v, kv) }
        },
    }
}

// ------------------------------------------------------------------------------------------- aggregate answers

/// The facts the answers of one aggregate precomputation rely on.
pub open spec fn cand_facts<'a, 'b>(db: Database, env: &Env<'a, 'b>, la: IxAggPlan<'a>, ty: TyScan, job: SemiJob,
    cols: Seq<Vec<u32>>, ids: Seq<u32>, k: int, acol: Option<TyCol>) -> bool {
    let sc = la.sc;
    let c2 = svals_view(sc.ctx2@);
    let ag = view_agg(*la.agg);
    &&& env_ok(env, db)
    &&& 0 <= k < env.inputs@.len()
    &&& cols.len() == 1
    &&& cols[0]@ == ids
    &&& scan_wf(db, sc)
    &&& ty_ok(db, sc, ty)
    &&& job_of(job, sc, ty, false)
    &&& job_wf(db, job, sc.t as int, sc.kpos - sc.ctx2@.len(), cols, ids.len())
    &&& (acol matches Some(c) ==> tycol_wf(c) && c.n == job.ni)
    &&& forall|rid: int| 0 <= rid < db.tables[sc.t as int].len() ==>
            #[trigger] agg_arg(db, c2 + db.tables[sc.t as int][rid], ag) == Ok::<Val, SqlError>(aval(acol, rid))
    &&& forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==> #[trigger] scan_row_ok(sc, env_row(db, env, tup))
    &&& forall|tup: Seq<u32>| #[trigger] full_tuple(db, env.inputs@, tup) ==> sc.opos < env_row(db, env, tup).len()
            && env_row(db, env, tup)[sc.opos as int] == osrc_rval(job.okey, TyFam::Int, tup[k] as int)
    &&& forall|tup: Seq<u32>, q: int| #[trigger] full_tuple(db, env.inputs@, tup) && 0 <= q < sc.rops@.len() ==>
            sc.ros@[q] < env_row(db, env, tup).len()
            && #[trigger] env_row(db, env, tup)[sc.ros@[q] as int] == osrc_rval(job.osrc@[q], job.rcols@[q].fam, tup[k] as int)
    &&& (job.okey matches OSrc::Col { slot, col } ==> slot == 0)
    &&& forall|q: int| 0 <= q < job.osrc@.len() ==> (#[trigger] job.osrc@[q] matches OSrc::Col { slot, col } ==> slot == 0)
}

proof fn lemma_cand_scalar<'a, 'b>(db: Database, env: &Env<'a, 'b>, la: IxAggPlan<'a>, ty: TyScan, job: SemiJob,
    cols: Seq<Vec<u32>>, ids: Seq<u32>, k: int, acol: Option<TyCol>, i: int, sv: Val)
    requires
        cand_facts(db, env, la, ty, job, cols, ids, k, acol),
        0 <= i < ids.len(),
        ({
            let (b, e) = kbounds(job.kix, okey_of(job, cols, i));
            match agg_value(view_agg(*la.agg), targs(job, cols, i, acol, b, e - b)) {
                Ok(v) => mul_scalar(la.mul, v) == Ok::<Val, SqlError>(sv),
                Err(_) => false,
            }
        }),
    ensures
        forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) && k < tup.len() && tup[k] == ids[i] ==>
            #[trigger] ixagg_scalar(db, la, env_row(db, env, tup)) == Ok::<Val, SqlError>(sv),
{
    let sc = la.sc;
    let ag = view_agg(*la.agg);
    assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) && k < tup.len() && tup[k] == ids[i] implies
        #[trigger] ixagg_scalar(db, la, env_row(db, env, tup)) == Ok::<Val, SqlError>(sv) by {
        let row = env_row(db, env, tup);
        assert(scan_row_ok(sc, row));
        lemma_rsrc(job.okey, TyFam::Int, cols, i);
        assert(row[sc.opos as int] == osrc_val(job.okey, TyFam::Int, cols, i));
        assert forall|q: int| 0 <= q < sc.rops@.len() implies #[trigger] row[sc.ros@[q] as int]
            == osrc_val(job.osrc@[q], job.rcols@[q].fam, cols, i) by {
            lemma_rsrc(job.osrc@[q], job.rcols@[q].fam, cols, i);
            assert(env_row(db, env, tup)[sc.ros@[q] as int] == osrc_rval(job.osrc@[q], job.rcols@[q].fam, tup[k] as int));
        }
        lemma_targs(db, sc, ty, job, cols, ids.len(), i, row, ag, acol);
    }
}

/// The answers so far: `vals[x]` is the plan's scalar on every full tuple whose row of input `k` is `oids[x]`.
pub open spec fn answers_ok<'a, 'b>(db: Database, env: &Env<'a, 'b>, la: IxAggPlan<'a>, k: int, oids: Seq<u32>,
    vals: Seq<SVal<'a>>) -> bool {
    &&& oids.len() == vals.len()
    &&& forall|tup: Seq<u32>, x: int|
            #![trigger ixagg_scalar(db, la, env_row(db, env, tup)), vals[x]]
            full_tuple(db, env.inputs@, tup) && 0 <= x < oids.len() && k < tup.len() && tup[k] == oids[x] ==>
            ixagg_scalar(db, la, env_row(db, env, tup)) == Ok::<Val, SqlError>(vals[x]@)
}

proof fn lemma_answers_push<'a, 'b>(db: Database, env: &Env<'a, 'b>, la: IxAggPlan<'a>, k: int, oids: Seq<u32>,
    vals: Seq<SVal<'a>>, id: u32, sv: SVal<'a>)
    requires
        answers_ok(db, env, la, k, oids, vals),
        forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) && k < tup.len() && tup[k] == id ==>
            #[trigger] ixagg_scalar(db, la, env_row(db, env, tup)) == Ok::<Val, SqlError>(sv@),
    ensures
        answers_ok(db, env, la, k, oids.push(id), vals.push(sv)),
{
    let o2 = oids.push(id);
    let v2 = vals.push(sv);
    assert forall|tup: Seq<u32>, x: int|
        #![trigger ixagg_scalar(db, la, env_row(db, env, tup)), v2[x]]
        full_tuple(db, env.inputs@, tup) && 0 <= x < o2.len() && k < tup.len() && tup[k] == o2[x] implies
        ixagg_scalar(db, la, env_row(db, env, tup)) == Ok::<Val, SqlError>(v2[x]@) by {
        if x < oids.len() {
            assert(o2[x] == oids[x] && v2[x] == vals[x]);
            assert(ixagg_scalar(db, la, env_row(db, env, tup)) == Ok::<Val, SqlError>(vals[x]@));
        } else {
            assert(o2[x] == id && v2[x] == sv);
        }
    }
}

/// The scalars of a lazy aggregate plan for the candidate rows `ids` of input `k` (table `t`): typed accumulators
/// on worker tasks for COUNT / SUM / AVG, a typed walk on the calling thread otherwise.
fn agg_pre<'a, 'b>(env: &Env<'a, 'b>, la: &IxAggPlan<'a>, ty: &TyScan, k: usize, t: usize, ids: &Vec<u32>,
    workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>) -> (r: Option<AggPre<'a>>)
    requires
        env_ok(env, db),
        k < env.inputs@.len(),
        env.inputs@[k as int] == Input::<'a>::Base(t),
        scan_wf(db, la.sc),
        ty_ok(db, la.sc, *ty),
        forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==> #[trigger] scan_row_ok(la.sc, env_row(db, env, tup)),
        forall|i: int| 0 <= i < ids@.len() ==> (#[trigger] ids@[i] as int) < db.tables[t as int].len(),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(pr) ==> pr.k == k && agg_pre_ok(db, env, *la, pr),
{
    let sc = &la.sc;
    proof {
        assert(inputs_wf(db, env.inputs@));
        assert(input_wf(db, &env.inputs@[k as int]));
        assert(tables_ok(env.tabs, db));
    }
    let ghost c2 = svals_view(sc.ctx2@);
    let hi = sc.ctx2.len();
    let acol = agg_col(la.agg, env.tabs, sc.t, hi, Ghost(db), Ghost(c2))?;
    let job = row_job(env, k, t, sc, ty, false, Ghost(db))?;
    let n = ids.len();
    let mut idc: Vec<u32> = Vec::with_capacity(n);
    idc.extend_from_slice(ids.as_slice());
    proof {
        assert forall|j: int| 0 <= j < ids@.len() implies #[trigger] idc@[j] == ids@[j] by {
            assert(vstd::pervasive::cloned::<u32>(ids@[j], idc@[j]));
        }
        assert(idc@ =~= ids@);
    }
    let mut cols: Vec<Vec<u32>> = Vec::with_capacity(1);
    cols.push(idc);
    proof {
        assert(cols@[0]@ == ids@);
        lemma_row_job_wf(db, *sc, *ty, job, t as int, ids@, cols@);
        assert(ty.n == db.tables[sc.t as int].len());
    }
    let ghost kc = sc.kpos - hi;
    let ghost ag = view_agg(*la.agg);
    let ghost jg = job;
    let ghost cg = cols@;
    proof {
        assert(cand_facts(db, env, *la, *ty, jg, cg, ids@, k as int, acol));
    }
    let mut oids: Vec<u32> = Vec::with_capacity(n);
    let mut vals: Vec<SVal<'a>> = Vec::with_capacity(n);
    let tpar = match tagg_of(la.agg) {
        Some(ta) => {
            let okc = match (ta, acol) {
                (TAgg::CountStar, None) => true,
                (TAgg::Count, Some(_)) => true,
                (TAgg::Sum(_), Some(_)) => true,
                _ => false,
            };
            if okc { Some(ta) } else { None }
        },
        None => None,
    };
    match tpar {
        Some(ta) => {
            let (outs, los) = run_agg(job, cols, n, ta, acol, workers, dispatch, Ghost(db), Ghost(sc.t as int), Ghost(kc), Ghost(ag))?;
            let nt = outs.len();
            let mut y: usize = 0;
            while y < nt
                invariant
                    n == ids@.len(),
                    nt == outs@.len(),
                    outs@.len() == los@.len(),
                    forall|y2: int| 0 <= y2 < outs@.len() ==> los@[y2] + (#[trigger] outs@[y2])@.len() <= n,
                    forall|y2: int, z: int| #![trigger outs@[y2]@[z]] 0 <= y2 < outs@.len() && 0 <= z < outs@[y2]@.len() ==>
                        acc_ok(jg, cg, los@[y2] + z, acol, ag, outs@[y2]@[z]),
                    cand_facts(db, env, *la, *ty, jg, cg, ids@, k as int, acol),
                    ag == view_agg(*la.agg),
                    y <= nt,
                    answers_ok(db, env, *la, k as int, oids@, vals@),
                decreases nt - y,
            {
                let o = &outs[y];
                let lo = los[y];
                let m = o.len();
                proof {
                    assert(los@[y as int] + outs@[y as int]@.len() <= n);
                }
                let mut z: usize = 0;
                while z < m
                    invariant
                        n == ids@.len(),
                        m == o@.len(),
                        *o == outs@[y as int],
                        lo == los@[y as int],
                        lo + m <= n,
                        y < outs@.len(),
                        forall|z2: int| #![trigger outs@[y as int]@[z2]] 0 <= z2 < outs@[y as int]@.len() ==>
                            acc_ok(jg, cg, los@[y as int] + z2, acol, ag, outs@[y as int]@[z2]),
                        cand_facts(db, env, *la, *ty, jg, cg, ids@, k as int, acol),
                        ag == view_agg(*la.agg),
                        z <= m,
                        answers_ok(db, env, *la, k as int, oids@, vals@),
                    decreases m - z,
                {
                    let i = lo + z;
                    let (ok, c, s, scl) = o[z];
                    proof { assert(acc_ok(jg, cg, i as int, acol, ag, outs@[y as int]@[z as int])); }
                    if ok {
                        let ghost (b, e) = kbounds(jg.kix, okey_of(jg, cg, i as int));
                        let ghost vs = targs(jg, cg, i as int, acol, b, e - b);
                        match agg_final(la.agg, c, s, scl, SVal::Null, Ghost(vs)) {
                            Some(v) => match mul_by(la.mul, v) {
                                Some(sv) => {
                                    proof {
                                        lemma_cand_scalar(db, env, *la, *ty, jg, cg, ids@, k as int, acol, i as int, sv@);
                                        lemma_answers_push(db, env, *la, k as int, oids@, vals@, ids@[i as int], sv);
                                    }
                                    oids.push(ids[i]);
                                    vals.push(sv);
                                },
                                None => {},
                            },
                            None => {},
                        }
                    }
                    z = z + 1;
                }
                y = y + 1;
            }
        },
        None => {
            let mut i: usize = 0;
            while i < n
                invariant
                    n == ids@.len(),
                    cand_facts(db, env, *la, *ty, jg, cg, ids@, k as int, acol),
                    job == jg,
                    cols@ == cg,
                    kc == la.sc.kpos - la.sc.ctx2@.len(),
                    *sc == la.sc,
                    i <= n,
                    answers_ok(db, env, *la, k as int, oids@, vals@),
                decreases n - i,
            {
                match agg_at(&job, &cols, i, la.agg, &acol, la.mul, Ghost(db), Ghost(sc.t as int), Ghost(kc), Ghost(n as nat)) {
                    Some(sv) => {
                        proof {
                            lemma_cand_scalar(db, env, *la, *ty, jg, cg, ids@, k as int, acol, i as int, sv@);
                            lemma_answers_push(db, env, *la, k as int, oids@, vals@, ids@[i as int], sv);
                        }
                        oids.push(ids[i]);
                        vals.push(sv);
                    },
                    None => {},
                }
                i = i + 1;
            }
        },
    }
    Some(AggPre { k, ids: oids, vals })
}

// ------------------------------------------------------------------------------------------- the entry point

fn base_input_of<'a, 'b>(env: &Env<'a, 'b>, o: usize, Ghost(db): Ghost<Database>) -> (r: Option<(usize, usize)>)
    requires env_ok(env, db),
    ensures r matches Some((k, t)) ==> k < env.inputs@.len() && env.inputs@[k as int] == Input::<'a>::Base(t),
{
    let c = env.ctx.len();
    if o < c || o - c >= env.posmap.len() {
        return None;
    }
    proof { assert(posmap_ok(env.posmap@, env.inputs@)); }
    let k = env.posmap[o - c].0;
    match &env.inputs[k] {
        Input::Base(t) => Some((k, *t)),
        Input::Mat(_) => None,
    }
}

/// The plans with their answers precomputed where `candidate_row_answers` applies (every other plan unchanged).
pub fn add_pres<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, entries: Vec<SubEntry<'a>>, workers: usize,
    dispatch: &mut Dispatch, Ghost(db): Ghost<Database>) -> (r: Vec<SubEntry<'a>>)
    requires
        env_ok(env, db),
        1 <= workers <= MAX_WORKERS,
        entries@.len() == conjs@.len(),
        forall|x: int| 0 <= x < conjs@.len() ==> sub_entry_ok(db, env, view_pred(*conjs@[x]), #[trigger] entries@[x]),
        forall|x: int| 0 <= x < conjs@.len() ==> entry_total(db, env, view_pred(*conjs@[x]), #[trigger] entries@[x]),
    ensures
        r@.len() == conjs@.len(),
        forall|x: int| 0 <= x < conjs@.len() ==> sub_entry_ok(db, env, view_pred(*conjs@[x]), #[trigger] r@[x]),
        forall|x: int| 0 <= x < conjs@.len() ==> entry_total(db, env, view_pred(*conjs@[x]), #[trigger] r@[x]),
{
    let mut entries = entries;
    let n = entries.len();
    let mut j: usize = 0;
    while j < n
        invariant
            env_ok(env, db),
            1 <= workers <= MAX_WORKERS,
            n == conjs@.len(),
            entries@.len() == n,
            j <= n,
            forall|x: int| 0 <= x < n ==> sub_entry_ok(db, env, view_pred(*conjs@[x]), #[trigger] entries@[x]),
            forall|x: int| 0 <= x < n ==> entry_total(db, env, view_pred(*conjs@[x]), #[trigger] entries@[x]),
        decreases n - j,
    {
        let ghost p = view_pred(*conjs@[j as int]);
        // The input and its candidate rows, when the plan is a lazy one with a typed form.
        // An EXISTS plan with a typed form is cheap per tuple: its precomputation pays off only on several workers
        // (it repeats the candidate filter the block runs anyway), and not in a one-input block, whose filter
        // answers it for the candidates in batch (`batched_scan_subqueries::batch_phase`).
        let one = env.inputs.len() == 1;
        let target: Option<(usize, usize)> = match &entries[j] {
            SubEntry::IxSemi { sc, pre: None, .. } => match &sc.ty {
                Some(_) => if workers > 1 && !one { base_input_of(env, sc.opos, Ghost(db)) } else { None },
                None => None,
            },
            SubEntry::IxAgg { la, pre: None, .. } => match &la.sc.ty {
                Some(_) => base_input_of(env, la.sc.opos, Ghost(db)),
                None => None,
            },
            _ => None,
        };
        let cands = match target {
            Some((k, t)) => match cands_of(env, conjs, &entries, j, k, t, workers, dispatch, Ghost(db)) {
                Some(ids) => Some((k, t, ids)),
                None => None,
            },
            None => None,
        };
        match cands {
            Some((k, t, ids)) => {
                proof {
                    assert(sub_entry_ok(db, env, p, entries@[j as int]));
                    assert(entry_total(db, env, p, entries@[j as int]));
                }
                let ghost e0 = entries@;
                let mut e = SubEntry::Plain;
                entries.set_and_swap(j, &mut e);
                proof {
                    assert(e == e0[j as int]);
                }
                let mut ne: SubEntry<'a> = match e {
                    SubEntry::IxSemi { sc, neg, pre } => {
                        let np = match &sc.ty {
                            Some(ty) => semi_pre(env, &sc, ty, neg, k, t, &ids, workers, dispatch, Ghost(db), Ghost(p)),
                            None => None,
                        };
                        match np {
                            Some(pr) => SubEntry::IxSemi { sc, neg, pre: Some(pr) },
                            None => SubEntry::IxSemi { sc, neg, pre },
                        }
                    },
                    SubEntry::IxAgg { op, e, flip, la, pre } => {
                        proof {
                            assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) implies
                                #[trigger] scan_row_ok(la.sc, env_row(db, env, tup)) by {
                                assert(ixagg_ok(db, env_row(db, env, tup), p, op, *e, flip, la));
                            }
                        }
                        let np = match &la.sc.ty {
                            Some(ty) => agg_pre(env, &la, ty, k, t, &ids, workers, dispatch, Ghost(db)),
                            None => None,
                        };
                        match np {
                            Some(pr) => SubEntry::IxAgg { op, e, flip, la, pre: Some(pr) },
                            None => SubEntry::IxAgg { op, e, flip, la, pre },
                        }
                    },
                    other => other,
                };
                proof {
                    assert(sub_entry_ok(db, env, p, ne));
                    assert(entry_total(db, env, p, ne));
                }
                let ghost e1 = entries@;
                entries.set_and_swap(j, &mut ne);
                proof {
                    assert forall|x: int| 0 <= x < n implies sub_entry_ok(db, env, view_pred(*conjs@[x]), #[trigger] entries@[x])
                        && entry_total(db, env, view_pred(*conjs@[x]), entries@[x]) by {
                        if x != j as int {
                            assert(entries@[x] == e0[x]);
                        }
                    }
                }
            },
            None => {},
        }
        j = j + 1;
    }
    entries
}

} // verus!
