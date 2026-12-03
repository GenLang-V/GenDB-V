//! TPC-H Q1 over the flat `lineitem` storage.
//!
//! Plan: read the seven columns Q1 needs as whole stored parts (`source`); choose range-partition splitter keys from
//! a strided sample of the qualifying rows (`sample`: none when the sampled keys all repeat); split the rows into
//! contiguous ranges, one `fork_join` task per range (`task`), each scanning its range into a cache-sized group table
//! keyed by (returnflag, linestatus) with exact per-group counts, sums and absolute masses (`scan`, `table`,
//! `accum`); a full table is split by partition into runs and emptied (`flow::flush`). One partition: merge the runs
//! on the calling thread (`flow::merge_runs`). Several: one task per partition merges its runs of every range, sorts
//! and finishes them (`flow::RunTask`, `chunk::finish_part`). The calling thread decides the outcome from the partitions' chunks and appends their
//! rows in key order (`chunk::combine_chunks`): the SQL error of a COUNT beyond int8, `Capacity` when a group's SUM/AVG
//! leaves the machine domain, otherwise one row per group as answer columns. No step's cost grows faster than
//! rows + groups x log(groups), and the per-group work runs in parallel.
//!
//! Proof: the column view `crows(c)` is the projection of every bound database's `lineitem` table (`source`); the
//! accumulators are the normal form's `gcount`/`gsum`/`gabs` (`link::query`, instantiated in `normal`); `body`
//! relates the normal form to the SQL denotation (rows, capacity, and the COUNT error); `outcome` states the
//! fixed claim for each outcome over every bound database.
use vstd::prelude::*;

pub mod normal;
pub mod body;
pub mod columns;
pub mod accum;
pub mod scan;
pub mod table;
pub mod hash;
pub mod sort;
pub mod part;
pub mod merge;
pub mod task;
pub mod source;
pub mod output;
pub mod chunk;
pub mod outcome;
pub mod flow;
pub mod sample;

use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::datetime::*;
use crate::gendb_entry::{Answer, answer_meets, stores_ready, bound_db};
use crate::gendb_entry::stores::Stores;
use crate::gendb_entry::parallel::{Dispatch, fork_join, MAX_WORKERS, WorkerTask};
use crate::gendb_entry::runtime::QueryError;
use crate::gendb_params::Params;
use crate::query::param_domain;
use crate::exec::datetime::date_from_civil_exec;
use crate::link::query::view_rows;
use crate::stores::flat_lineitem::declaration::stored_relations;
use crate::agent::columns::*;
use crate::agent::accum::*;
use crate::agent::scan::*;
use crate::agent::table::*;
use crate::agent::part::*;
use crate::agent::merge::*;
use crate::agent::task::*;
use crate::agent::source::*;
use crate::agent::output::*;
use crate::agent::chunk::*;
use crate::agent::outcome::*;
use crate::agent::flow::*;
use crate::agent::sample::*;
use crate::gendb_entry::results::columns_view;

verus! {

/// Rows per task below which fewer tasks are used.
pub const MIN_TASK_ROWS: usize = 65536;

/// Builds one scan task per row range, each with its copy of the splitters.
fn make_tasks(c: Cols, ntasks: usize, limit: i32, Ghost(pd): Ghost<int>, small: bool, cap: usize, spl: &Groups,
    Ghost(pf): Ghost<Seq<usize>>, np: u64) -> (tasks: Vec<ScanTask>)
    requires
        cols_wf(c),
        1 <= ntasks <= MAX_WORKERS,
        limit as int == pd + 10957,
        spl_ok(c, pf, *spl), np == pnum(pf),
    ensures
        tasks@.len() == ntasks,
        forall|t: int| 0 <= t < ntasks ==> (#[trigger] tasks@[t]).pre(),
        forall|t: int| 0 <= t < ntasks ==> (#[trigger] tasks@[t]).c == c && tasks@[t].limit == limit && tasks@[t].pd@ == pd
            && tasks@[t].small == small && tasks@[t].pf@ == pf && tasks@[t].np == np
            && tasks@[t].lo as int == task_lo(t, (c.n / ntasks) as int)
            && tasks@[t].hi as int == task_hi(t, (c.n / ntasks) as int, ntasks as int, c.n as int),
{
    let n = c.n;
    let chunk = n / ntasks;
    let mut tasks: Vec<ScanTask> = Vec::new();
    let mut t: usize = 0;
    while t < ntasks
        invariant
            cols_wf(c),
            n == c.n,
            1 <= ntasks <= MAX_WORKERS,
            chunk == n / ntasks,
            limit as int == pd + 10957,
            spl_ok(c, pf, *spl), np == pnum(pf),
            t <= ntasks,
            tasks@.len() == t,
            forall|u: int| 0 <= u < t ==> (#[trigger] tasks@[u]).pre(),
            forall|u: int| 0 <= u < t ==> (#[trigger] tasks@[u]).c == c && tasks@[u].limit == limit && tasks@[u].pd@ == pd
                && tasks@[u].small == small && tasks@[u].pf@ == pf && tasks@[u].np == np
                && tasks@[u].lo as int == task_lo(u, chunk as int)
                && tasks@[u].hi as int == task_hi(u, chunk as int, ntasks as int, n as int),
        decreases ntasks - t,
    {
        proof {
            lemma_task_range(t as int, chunk as int, ntasks as int, n as int);
        }
        let lo = t * chunk;
        let hi = if t + 1 == ntasks { n } else { (t + 1) * chunk };
        let sp = copy_groups(&c, spl);
        proof {
            assert(spl_ok(c, pf, sp));
        }
        tasks.push(ScanTask { c, lo, hi, limit, pd: Ghost(pd), small, cap, pf: Ghost(pf), spl: sp, np });
        t = t + 1;
    }
    tasks
}

/// How the scan of all rows ends.
pub enum ScanEnd {
    /// The chunk of every range partition of the splitter rows.
    Chunks(Vec<Chunk>, Ghost<Seq<usize>>),
    /// A qualifying row whose charge overflows `i128`.
    RowOverflow(usize),
    /// A product outside 64 bits in small mode.
    NeedExact,
}

/// Slots of the scan tables of all tasks together: each task's table starts with a cap of its share, between
/// `CAP_MIN` and `CAP_MAX` slots (about 0.4 MB to 7 MB). A full table whose keys repeat doubles its cap, as long as
/// the cap is at most `task::CAP_GROW_MAX`, and can then outgrow the caches; any other full table is flushed.
pub const SCAN_SLOTS: usize = 65536;
pub const CAP_MIN: usize = 2048;
pub const CAP_MAX: usize = 32768;

/// The runs that the tasks still hold: of partitions `[p, np)`, in partition order, over task `u`'s segments `bv[u]`.
pub open spec fn held_ok(pd: int, c: Cols, ntasks: int, bv: Seq<Vec<usize>>, pv: Seq<Vec<Vec<Groups>>>, pf: Seq<usize>, p: int, np: int, small: bool) -> bool {
    &&& bv.len() == ntasks
    &&& pv.len() == ntasks
    &&& forall|u: int| 0 <= u < ntasks ==> (#[trigger] pv[u])@.len() == np - p
    &&& forall|u: int, j: int| 0 <= u < ntasks && 0 <= j < np - p ==> seg_ok(pd, c, task_lo(u, c.n as int / ntasks),
            task_hi(u, c.n as int / ntasks, ntasks, c.n as int), bv[u]@, (#[trigger] pv[u]@[j])@, pf, (p + j) as u64, small)
}

/// A copy of a vector of positions.
fn copy_pos(v: &Vec<usize>) -> (w: Vec<usize>)
    ensures w@ == v@,
{
    let mut w: Vec<usize> = Vec::with_capacity(v.len());
    let mut i: usize = 0;
    while i < v.len()
        invariant i <= v@.len(), w@ == v@.subrange(0, i as int),
        decreases v@.len() - i,
    {
        w.push(v[i]);
        i = i + 1;
        proof {
            assert(w@ =~= v@.subrange(0, i as int));
        }
    }
    proof {
        assert(w@ =~= v@);
    }
    w
}

/// Takes partition `p`'s runs (the first held ones) from every task, with a copy of each task's segments.
fn take_part(c: &Cols, ntasks: usize, Ghost(pd): Ghost<int>, Ghost(small): Ghost<bool>, Ghost(pf): Ghost<Seq<usize>>, p: u64, np: u64,
    bv: &Vec<Vec<usize>>, pv: &mut Vec<Vec<Vec<Groups>>>) -> (r: (Vec<Vec<usize>>, Vec<Vec<Groups>>))
    requires
        1 <= ntasks <= MAX_WORKERS, p < np,
        held_ok(pd, *c, ntasks as int, bv@, old(pv)@, pf, p as int, np as int, small),
    ensures
        held_ok(pd, *c, ntasks as int, bv@, final(pv)@, pf, p + 1, np as int, small),
        runs_ok(pd, *c, ntasks as int, r.0@, r.1@, pf, p, small),
{
    let ghost pv0 = pv@;
    let mut bnds: Vec<Vec<usize>> = Vec::new();
    let mut runs: Vec<Vec<Groups>> = Vec::new();
    let mut u: usize = 0;
    while u < ntasks
        invariant
            1 <= ntasks <= MAX_WORKERS, p < np, u <= ntasks,
            held_ok(pd, *c, ntasks as int, bv@, pv0, pf, p as int, np as int, small),
            pv@.len() == ntasks,
            forall|w: int| 0 <= w < u ==> (#[trigger] pv@[w])@ == pv0[w]@.subrange(1, np - p),
            forall|w: int| u <= w < ntasks ==> #[trigger] pv@[w] == pv0[w],
            bnds@.len() == u, runs@.len() == u,
            forall|w: int| 0 <= w < u ==> (#[trigger] bnds@[w])@ == bv@[w]@ && runs@[w] == pv0[w]@[0],
        decreases ntasks - u,
    {
        let ghost pv1 = pv@;
        proof {
            assert(pv@[u as int]@.len() == np - p);
        }
        let g = pv[u].remove(0);
        proof {
            assert(pv@[u as int]@ =~= pv0[u as int]@.subrange(1, np - p));
            assert forall|w: int| 0 <= w < ntasks && w != u implies #[trigger] pv@[w] == pv1[w] by {}
        }
        bnds.push(copy_pos(&bv[u]));
        runs.push(g);
        u = u + 1;
    }
    proof {
        assert forall|w: int| 0 <= w < ntasks implies seg_ok(pd, *c, task_lo(w, c.n as int / ntasks as int),
            task_hi(w, c.n as int / ntasks as int, ntasks as int, c.n as int), (#[trigger] bnds@[w])@, runs@[w]@, pf, p, small) by {
            assert(seg_ok(pd, *c, task_lo(w, c.n as int / ntasks as int),
                task_hi(w, c.n as int / ntasks as int, ntasks as int, c.n as int), bv@[w]@, pv0[w]@[0]@, pf, (p + 0) as u64, small));
        }
        assert forall|w: int, j: int| 0 <= w < ntasks && 0 <= j < np - (p + 1) implies seg_ok(pd, *c, task_lo(w, c.n as int / ntasks as int),
            task_hi(w, c.n as int / ntasks as int, ntasks as int, c.n as int), bv@[w]@, (#[trigger] pv@[w]@[j])@, pf, (p + 1 + j) as u64, small) by {
            assert(pv@[w]@[j] == pv0[w]@[j + 1]);
            assert(seg_ok(pd, *c, task_lo(w, c.n as int / ntasks as int),
                task_hi(w, c.n as int / ntasks as int, ntasks as int, c.n as int), bv@[w]@, pv0[w]@[j + 1]@, pf, (p + (j + 1)) as u64, small));
        }
    }
    (bnds, runs)
}

/// Splitter rows sampled in parallel: each range task samples its rows (`sample::SampleTask`).
fn sample_all(c: Cols, ntasks: usize, limit: i32, dispatch: &mut Dispatch)
    -> (r: Result<(Groups, Ghost<Seq<usize>>), crate::gendb_entry::runtime::WorkerFailure>)
    requires cols_wf(c), 1 <= ntasks <= MAX_WORKERS,
    ensures r matches Ok(v) ==> spl_ok(c, v.1@, v.0) && v.1@.len() < MAX_PARTS,
{
    let n = c.n;
    let chunk = n / ntasks;
    // Sample every range in parallel, then choose the splitters.
    let mut stasks: Vec<SampleTask> = Vec::new();
    let m0 = PROBES / ntasks;
    let m = if m0 < 64 { 64 } else if m0 > PROBES { PROBES } else { m0 };
    let mmax = m * 16;
    let want = SAMPLE_MIN / ntasks + 1;
    let mut t: usize = 0;
    while t < ntasks
        invariant
            cols_wf(c), n == c.n, 1 <= ntasks <= MAX_WORKERS, chunk == n / ntasks, 1 <= m <= mmax,
            t <= ntasks, stasks@.len() == t,
            forall|u: int| 0 <= u < t ==> (#[trigger] stasks@[u]).pre() && stasks@[u].c == c,
        decreases ntasks - t,
    {
        proof {
            lemma_task_range(t as int, chunk as int, ntasks as int, n as int);
        }
        let lo = t * chunk;
        let hi = if t + 1 == ntasks { n } else { (t + 1) * chunk };
        stasks.push(SampleTask { c, lo, hi, limit, m, mmax, want });
        t = t + 1;
    }
    let ghost sv = stasks@;
    let samples = match fork_join(dispatch, stasks) {
        Ok(o) => o,
        Err(e) => return Err(e),
    };
    proof {
        assert forall|t: int, k: int| 0 <= t < samples@.len() && 0 <= k < samples@[t]@.len() implies #[trigger] samples@[t]@[k] < c.n by {
            assert(sv[t].post(samples@[t]));
        }
    }
    Ok(sample_splitters(&c, &samples))
}

/// Scans all rows in `ntasks` parallel ranges into cache-sized tables flushed as runs by range partition of
/// splitters sampled before the scan, then merges and finishes each partition.
#[verifier::spinoff_prover]
fn scan_all(c: Cols, ntasks: usize, limit: i32, Ghost(pd): Ghost<int>, small: bool, dispatch: &mut Dispatch)
    -> (r: Result<ScanEnd, crate::gendb_entry::runtime::WorkerFailure>)
    requires
        cols_wf(c),
        1 <= ntasks <= MAX_WORKERS,
        limit as int == pd + 10957,
    ensures
        r matches Ok(ScanEnd::Chunks(chs, pf)) ==> pf_ok(c, pf@) && chs@.len() == pnum(pf@)
            && forall|q: int| 0 <= q < chs@.len() ==> chunk_ok(pd, c, pf@, q as u64, #[trigger] chs@[q]),
        r matches Ok(ScanEnd::RowOverflow(m)) ==> m < c.n && crate::agent::normal::q1_qual(pd, crow(c, m as int))
            && !crate::link::expr::fits_i128(crate::agent::normal::charge(crow(c, m as int))),
        r matches Ok(ScanEnd::NeedExact) ==> small,
{
    let n = c.n;
    let chunk = n / ntasks;
    let (spl, pf) = match sample_all(c, ntasks, limit, dispatch) {
        Ok(r) => r,
        Err(e) => return Err(e),
    };
    let np = spl.slots.len() as u64 + 1;
    let cap0 = SCAN_SLOTS / ntasks;
    let cap = if cap0 < CAP_MIN { CAP_MIN } else if cap0 > CAP_MAX { CAP_MAX } else { cap0 };
    let tasks = make_tasks(c, ntasks, limit, Ghost(pd), small, cap, &spl, pf, np);
    let ghost tv = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => return Err(e),
    };
    // A range that stopped decides the outcome; otherwise every task holds its runs of every partition.
    let mut outs = outs;
    let ghost ov = outs@;
    let mut bv: Vec<Vec<usize>> = Vec::new();
    let mut pv: Vec<Vec<Vec<Groups>>> = Vec::new();
    let mut t: usize = 0;
    while t < ntasks
        invariant
            cols_wf(c), n == c.n, 1 <= ntasks <= MAX_WORKERS, chunk == n / ntasks,
            np == pnum(pf@), pf_ok(c, pf@),
            t <= ntasks,
            ov.len() == ntasks, tv.len() == ntasks,
            outs@ == ov.subrange(t as int, ntasks as int),
            forall|u: int| 0 <= u < ntasks ==> (#[trigger] tv[u]).c == c && tv[u].limit == limit && tv[u].pd@ == pd
                && tv[u].small == small && tv[u].pf@ == pf@ && tv[u].np == np
                && tv[u].lo as int == task_lo(u, chunk as int) && tv[u].hi as int == task_hi(u, chunk as int, ntasks as int, n as int),
            forall|u: int| 0 <= u < ntasks ==> tv[u].post(#[trigger] ov[u]),
            bv@.len() == t, pv@.len() == t,
            forall|u: int| 0 <= u < t ==> (#[trigger] bv@[u]) == ov[u].bnd && pv@[u] == ov[u].parts,
            forall|u: int| 0 <= u < t ==> (#[trigger] ov[u]).stop == Stop::Done,
        decreases ntasks - t,
    {
        proof {
            lemma_task_range(t as int, chunk as int, ntasks as int, n as int);
            assert(outs@[0] == ov[t as int]);
            assert(tv[t as int].post(ov[t as int]));
        }
        let o = outs.remove(0);
        proof {
            assert(outs@ =~= ov.subrange(t + 1, ntasks as int));
        }
        match o.stop {
            Stop::RowOverflow => return Ok(ScanEnd::RowOverflow(o.at)),
            Stop::NeedExact => return Ok(ScanEnd::NeedExact),
            Stop::Full => {
                proof {
                    assert(false);
                }
                return Ok(ScanEnd::NeedExact);
            },
            Stop::Done => {},
        }
        let ghost bv0 = bv@;
        let ghost pv0 = pv@;
        proof {
            assert(o == ov[t as int]);
            assert(o.stop == Stop::Done);
        }
        bv.push(o.bnd);
        pv.push(o.parts);
        proof {
            assert(ov[t as int].stop == Stop::Done);
            assert forall|u: int| 0 <= u < t + 1 implies (#[trigger] bv@[u]) == ov[u].bnd && pv@[u] == ov[u].parts by {
                if u < t {
                    assert(bv@[u] == bv0[u] && pv@[u] == pv0[u]);
                } else {
                    assert(u == t);
                    assert(bv@[u] == o.bnd);
                    assert(pv@[u] == o.parts);
                }
            }
        }
        t = t + 1;
    }
    proof {
        assert forall|u: int, j: int| 0 <= u < ntasks && 0 <= j < np - 0 implies seg_ok(pd, c, task_lo(u, c.n as int / ntasks as int),
            task_hi(u, c.n as int / ntasks as int, ntasks as int, c.n as int), bv@[u]@, (#[trigger] pv@[u]@[j])@, pf@, (0 + j) as u64, small) by {
            assert(tv[u].post(ov[u]));
            assert(bv@[u] == ov[u].bnd);
            assert(ov[u].stop == Stop::Done);
            assert(seg_ok(pd, c, tv[u].lo as int, tv[u].hi as int, ov[u].bnd@, ov[u].parts@[j]@, pf@, j as u64, small));
        }
        assert forall|u: int| 0 <= u < ntasks implies (#[trigger] pv@[u])@.len() == np - 0 by {
            assert(tv[u].post(ov[u]));
            assert(bv@[u] == ov[u].bnd);
            assert(ov[u].stop == Stop::Done);
        }
        assert(held_ok(pd, c, ntasks as int, bv@, pv@, pf@, 0, np as int, small));
    }
    if np == 1 {
        // One partition, merged and finished on the calling thread.
        let (bnds, runs) = take_part(&c, ntasks, Ghost(pd), Ghost(small), pf, 0, np, &bv, &mut pv);
        let g = merge_runs(&c, ntasks, Ghost(pd), Ghost(small), pf, 0, &bnds, &runs);
        let ch = finish_part(&c, Ghost(pd), pf, 0, &g);
        let mut chs: Vec<Chunk> = Vec::new();
        chs.push(ch);
        proof {
            assert(chs@[0] == ch);
        }
        return Ok(ScanEnd::Chunks(chs, pf));
    }
    // One task per partition merges and finishes it.
    let mut merges: Vec<RunTask> = Vec::new();
    let mut p: u64 = 0;
    while p < np
        invariant
            cols_wf(c), 1 <= ntasks <= MAX_WORKERS, np == pnum(pf@), pf_ok(c, pf@),
            p <= np,
            held_ok(pd, c, ntasks as int, bv@, pv@, pf@, p as int, np as int, small),
            merges@.len() == p,
            forall|q: int| 0 <= q < p ==> (#[trigger] merges@[q]).pre() && merges@[q].p == q && merges@[q].pf@ == pf@
                && merges@[q].c == c && merges@[q].pd@ == pd,
        decreases np - p,
    {
        let (bnds, runs) = take_part(&c, ntasks, Ghost(pd), Ghost(small), pf, p, np, &bv, &mut pv);
        let task = RunTask { c, ntasks, pd: Ghost(pd), small: Ghost(small), pf, p, bnds, runs };
        proof {
            assert(task.pre());
        }
        merges.push(task);
        p = p + 1;
    }
    let ghost mv = merges@;
    let chs = match fork_join(dispatch, merges) {
        Ok(o) => o,
        Err(e) => return Err(e),
    };
    proof {
        assert forall|q: int| 0 <= q < chs@.len() implies chunk_ok(pd, c, pf@, q as u64, #[trigger] chs@[q]) by {
            assert(mv[q].post(chs@[q]));
        }
    }
    Ok(ScanEnd::Chunks(chs, pf))
}

pub fn query(stores: &mut Stores, params: &Params, workers: usize, dispatch: &mut Dispatch) -> (r: Result<Answer, QueryError>)
    requires
        stores_ready(old(stores)@),
        param_domain(params@),
        1 <= workers <= MAX_WORKERS,
    ensures
        answer_meets(old(stores)@, params@, r),
{
    hide(read_facts);
    hide(cols_wf);
    let ghost sv = stores@;
    let ghost ps = params@;
    let ghost db0 = choose|db: Database| #[trigger] bound_db(sv, db);
    let ghost rels = stored_relations(db0);
    let c = read_cols(&mut stores.flat_lineitem, Ghost(rels));
    proof {
        lemma_rel_rows_ok(c, db0);
        assert(cols_wf(c)) by { reveal(cols_wf); }
        lemma_param(ps);
    }
    // The parameter as days since 2000-01-01, and the limit on stored dates (days since 1970-01-01).
    let pd = date_from_civil_exec(params.p0.y as i64, params.p0.m as i64, params.p0.d as i64);
    let ghost gpd = pd as int;
    let limit = (pd + 10957) as i32;
    proof {
        assert(read_facts(sv, c, rels, ps, gpd)) by { reveal(read_facts); }
    }
    let n = c.n;
    let mut ntasks = workers;
    if n / MIN_TASK_ROWS < ntasks {
        ntasks = n / MIN_TASK_ROWS;
    }
    if ntasks == 0 {
        ntasks = 1;
    }
    // Fast (small) mode first; a product outside 64 bits reruns the scan with exact masses.
    let mut end = match scan_all(c, ntasks, limit, Ghost(gpd), true, dispatch) {
        Err(e) => return Err(QueryError::WorkerFailed(e)),
        Ok(end) => end,
    };
    if let ScanEnd::NeedExact = end {
        end = match scan_all(c, ntasks, limit, Ghost(gpd), false, dispatch) {
            Err(e) => return Err(QueryError::WorkerFailed(e)),
            Ok(end) => end,
        };
    }
    let (chs, pf) = match end {
        ScanEnd::Chunks(chs, pf) => (chs, pf),
        ScanEnd::RowOverflow(m) => {
            proof {
                lemma_capacity_row_all(sv, c, rels, ps, gpd, m as int);
            }
            return Ok(Answer::Capacity);
        },
        ScanEnd::NeedExact => {
            // The exact mode never asks for the exact mode.
            proof {
                assert(false);
            }
            return Ok(Answer::Capacity);
        },
    };
    match combine_chunks(&c, Ghost(gpd), pf, chs) {
        Outcome::Cols(rc) => {
            proof {
                lemma_rows_all(sv, c, rels, ps, gpd, columns_view(rc));
            }
            Ok(Answer::Columns(rc))
        },
        Outcome::CountError => {
            proof {
                lemma_count_error_all(sv, c, rels, ps, gpd);
            }
            Ok(Answer::SqlError(SqlError::NumericValueOutOfRange))
        },
        Outcome::GroupCapacity => {
            proof {
                lemma_group_capacity_all(sv, c, rels, ps, gpd);
            }
            Ok(Answer::Capacity)
        },
    }
}

} // verus!
