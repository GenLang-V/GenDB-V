//! TPC-H Q6 (forecasting revenue change) over the flat `lineitem` storage:
//! `SUM(l_extendedprice * l_discount)` over the rows shipped in the year from `$1`, with discount within `$2 +/-
//! 0.01` and quantity below `$3`.
//!
//! Plan of a call (`query`):
//! 1. read the four columns as whole stored parts (`source`); compute the WHERE bounds from the parameters
//!    (`bounds`; a failing `$1 + INTERVAL '1' YEAR` is that SQL error);
//! 2. scan the rows in stretches of equal length, `TASKS_PER_WORKER` `fork_join` tasks per worker (the whole table
//!    on the calling thread with one worker): the pool hands a stretch to the next free thread, so rows that pass
//!    the shipdate test in one part of the table, or threads of unequal speed, do not leave threads idle. Each
//!    stretch is scanned in blocks (`kernel`); each block takes a sparse selection-vector kernel or a dense one by
//!    its density of rows in the shipdate range and of rows passing the second test (the discount and quantity
//!    tests in the order that passes fewer rows first), and sums its exact products in `i128`; the block sums enter
//!    an accumulator with saturating absolute mass (`accum`);
//! 3. merge the stretch accumulators in order; `Capacity` when the absolute mass leaves `i128`, else the one row
//!    (NULL without qualifying rows).
//!
//! Proof: the column view `crows(c)` is the projection of every bound database's `lineitem` table (`source`); the
//! accumulators are the normal form's `gsum`/`gabs`/`gcount` (`link::query`, instantiated in `normal`; kernel
//! bridge `kernel::lemma_range_gsum`); `body` relates the normal form to the SQL denotation (row, capacity, error)
//! and `outcome` states the fixed claim for each outcome over every bound database.
use vstd::prelude::*;

pub mod common;
pub mod columns;
pub mod normal;
pub mod source;
pub mod accum;
pub mod kernel;
pub mod body;
pub mod outcome;
pub mod bounds;

use crate::spec::value::*;
use crate::spec::ast::*;
use crate::gendb_entry::{Answer, answer_meets, stores_ready, bound_db};
use crate::gendb_entry::stores::Stores;
use crate::gendb_entry::parallel::{Dispatch, fork_join, MAX_WORKERS, WorkerTask};
use crate::gendb_entry::runtime::{QueryError, WorkerFailure};
use crate::gendb_entry::work::filled;
use crate::gendb_params::Params;
use crate::query::param_domain;
use crate::exec::value::{EVal, view_row};
use crate::link::query::*;
use crate::link::outcome::lemma_view_rows;
use crate::stores::flat_lineitem::declaration::stored_relations;
use crate::agent::columns::*;
use crate::agent::normal::*;
use crate::agent::source::*;
use crate::agent::accum::*;
use crate::agent::kernel::*;
use crate::agent::body::*;
use crate::agent::outcome::*;
use crate::agent::bounds::*;

verus! {

/// Rows of one task at least: below it the dispatch costs more than the balance gains.
pub const MIN_TASK_ROWS: usize = 65536;

/// Tasks per worker: many small tasks let the pool balance uneven work (rows that pass the shipdate test may lie
/// anywhere in the table, also all in one stretch of it) and threads of unequal speed.
pub const TASKS_PER_WORKER: usize = 8;

/// The rows of each task: `n` split into stretches of `morsel` rows (the last one shorter), in row order.
pub open spec fn tasks_cover(tv: Seq<ScanTask>, c: Cols, b: Bounds, upto: int) -> bool {
    &&& forall|u: int| 0 <= u < tv.len() ==> (#[trigger] tv[u]).pre() && tv[u].c == c && tv[u].b == b
    &&& forall|u: int| 0 < u < tv.len() ==> (#[trigger] tv[u]).lo == tv[u - 1].hi
    &&& tv.len() > 0 ==> tv[0].lo == 0
    &&& upto == if tv.len() == 0 { 0 } else { tv[tv.len() - 1].hi as int }
}

/// One scan task per stretch of `morsel` rows.
fn make_tasks(c: Cols, b: Bounds, morsel: usize, strided: bool) -> (tasks: Vec<ScanTask>)
    requires cols_wf(c), bounds_wf(b), morsel >= 1,
    ensures tasks_cover(tasks@, c, b, c.n as int),
{
    let n = c.n;
    let mut tasks: Vec<ScanTask> = Vec::new();
    let mut lo: usize = 0;
    while lo < n
        invariant
            cols_wf(c),
            bounds_wf(b),
            n == c.n,
            morsel >= 1,
            lo <= n,
            tasks_cover(tasks@, c, b, lo as int),
        decreases n - lo,
    {
        let hi = if n - lo > morsel { lo + morsel } else { n };
        let ghost old_tasks = tasks@;
        tasks.push(ScanTask { c, b, lo, hi, strided });
        proof {
            assert(tasks@.len() == old_tasks.len() + 1);
            assert forall|u: int| 0 <= u < tasks@.len() implies (#[trigger] tasks@[u]).pre() && tasks@[u].c == c && tasks@[u].b == b by {
                if u < old_tasks.len() { assert(tasks@[u] == old_tasks[u]); }
            }
            assert forall|u: int| 0 < u < tasks@.len() implies (#[trigger] tasks@[u]).lo == tasks@[u - 1].hi by {
                if u < old_tasks.len() { assert(tasks@[u] == old_tasks[u]); assert(tasks@[u - 1] == old_tasks[u - 1]); }
            }
            if old_tasks.len() > 0 { assert(tasks@[0] == old_tasks[0]); }
        }
        lo = hi;
    }
    tasks
}

/// The SUM over all rows: stretches of rows as `fork_join` tasks (several per worker), or the whole table on the
/// calling thread.
fn scan_all(c: Cols, b: Bounds, workers: usize, dispatch: &mut Dispatch) -> (r: Result<Acc, WorkerFailure>)
    requires cols_wf(c), bounds_wf(b), 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(a) ==> range_acc(c, b, 0, c.n as int, a),
{
    let n = c.n;
    if workers == 1 || n / MIN_TASK_ROWS < 2 {
        let mut sel = vec![0u32; STRIDED_BLOCK_ROWS];
        let mut sel2 = vec![0u32; STRIDED_BLOCK_ROWS];
        return Ok(scan_range(&c, &b, 0, n, false, &mut sel, &mut sel2));
    }
    let mut morsel = n / (workers * TASKS_PER_WORKER);
    if morsel < MIN_TASK_ROWS {
        morsel = MIN_TASK_ROWS;
    }
    let tasks = make_tasks(c, b, morsel, true);
    let ghost tv = tasks@;
    let ntasks = tasks.len();
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => return Err(e),
    };
    // Merge the stretch accumulators in row order.
    let ghost g = g_of(b);
    let ghost e = Seq::<Val>::empty();
    let mut total = acc_new();
    let ghost mut done: int = 0;
    let mut t: usize = 0;
    proof {
        lemma_empty(g, crows(c), 0, e, 0);
    }
    while t < ntasks
        invariant
            cols_wf(c),
            n == c.n,
            t <= ntasks,
            outs@.len() == ntasks,
            tv.len() == ntasks,
            g == g_of(b),
            e == Seq::<Val>::empty(),
            tasks_cover(tv, c, b, n as int),
            forall|u: int| 0 <= u < ntasks ==> tv[u].post(#[trigger] outs@[u]),
            done == if t == 0 { 0 } else { tv[t - 1].hi as int },
            range_acc(c, b, 0, done, total),
        decreases ntasks - t,
    {
        proof {
            assert(tv[t as int].post(outs@[t as int]));
            assert(tv[t as int].pre());
        }
        let part = outs[t];
        let ghost hi = tv[t as int].hi as int;
        total = acc_merge(total, part,
            Ghost(gs(c, b, 0, done)), Ghost(ga(c, b, 0, done)), Ghost(gc(c, b, 0, done)),
            Ghost(gs(c, b, done, hi)), Ghost(ga(c, b, done, hi)), Ghost(gc(c, b, done, hi)));
        proof {
            lemma_split(g, crows(c), 0, done, hi, e, 0);
            done = hi;
        }
        t = t + 1;
    }
    proof {
        if ntasks == 0 {
            assert(n == 0);
        }
    }
    Ok(total)
}

pub fn query(stores: &mut Stores, params: &Params, workers: usize, dispatch: &mut Dispatch) -> (r: Result<Answer, QueryError>)
    requires
        stores_ready(old(stores)@),
        param_domain(params@),
        1 <= workers <= MAX_WORKERS,
    ensures
        answer_meets(old(stores)@, params@, r),
{
    let ghost sv = stores@;
    let ghost ps = params@;
    let ghost db0 = choose|db: Database| #[trigger] bound_db(sv, db);
    let ghost rels = stored_relations(db0);
    let c = read_cols(&mut stores.flat_lineitem, Ghost(rels));
    proof {
        lemma_db_rows(c, db0);
        assert(read_facts(sv, c, rels, ps));
    }
    let (b, t1) = match param_bounds(params) {
        ParamBounds::Bounds { b, t1 } => (b, t1),
        ParamBounds::Error(e) => {
            if c.n == 0 {
                proof {
                    lemma_empty_all(sv, c, rels, ps);
                }
                return Ok(Answer::Rows(single_row(EVal::Null)));
            }
            proof {
                lemma_error_all(sv, c, rels, ps, param_day(ps), e);
            }
            return Ok(Answer::SqlError(e));
        },
    };
    let ghost qb = qb_of(b);
    let ghost g = q6_spec(qb);
    let ghost e = Seq::<Val>::empty();
    let total = match scan_all(c, b, workers, dispatch) {
        Ok(a) => a,
        Err(f) => return Err(QueryError::WorkerFailed(f)),
    };
    proof {
        assert(crows(c).subrange(0, c.n as int) =~= crows(c));
    }
    if total.mass == MASS_CAP {
        proof {
            lemma_capacity_all(sv, c, rels, ps, qb, t1 as int);
        }
        return Ok(Answer::Capacity);
    }
    let v = if total.any { EVal::Num { coeff: total.sum, scale: 4 } } else { EVal::Null };
    proof {
        assert(v@ == agg_out(AggKind::Sum { scale: 4 }, gcount(g, crows(c), e), gsum(g, crows(c), e, 0)));
        lemma_rows_all(sv, c, rels, ps, qb, t1 as int);
    }
    Ok(Answer::Rows(single_row(v)))
}

/// The answer of one row with one value.
fn single_row(v: EVal) -> (rows: Vec<Vec<EVal>>)
    ensures view_rows(rows@) == seq![seq![v@]],
{
    let mut row: Vec<EVal> = Vec::new();
    row.push(v);
    let mut rows: Vec<Vec<EVal>> = Vec::new();
    rows.push(row);
    proof {
        lemma_view_rows(rows@);
        assert(view_row(rows@[0]@) =~= seq![v@]);
        assert(view_rows(rows@) =~= seq![seq![v@]]);
    }
    rows
}

} // verus!
