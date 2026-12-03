//! TPC-H Q11 (important stock) over the flat storages: per part, the value `SUM(ps_supplycost * ps_availqty)` of
//! its suppliers in the nation `$1`, kept when above `$2` times the nation's total, ordered by value descending.
//!
//! Plan of a call (`query`), with no assumption on key values, key density or row order:
//! 1. the keys of the nations named `$1`, as a sorted set (`supp::nations_named`, `kset::sort_unique`);
//! 2. the supplier probe (`build_probe`): the supplier row bitmap (`supp::supplier_bits`, parallel), which is the
//!    key bitmap when the keys are dense; otherwise an exact bitmap over the key range when it is at most
//!    `probe::RANGE_PER_SUPPLIER` keys per supplier, otherwise a hashed filter with the qualifying keys in hash
//!    buckets behind it (`probe::hashed_filter`; a premixed filter hash or a bisection when the hash does not spread
//!    the keys);
//! 3. the partsupp scan (`scan::ScanTask`, one task per fixed row range): qualifying rows, runs of equal part keys
//!    in row order with a flag whether their keys only increased, the range's total and absolute mass;
//! 4. the combination (`combine`): every range done and the absolute mass within `i128`, else the capacity
//!    answer; the HAVING threshold `total * $2 / 10^10` rounded down;
//! 5. grouping: chained run lists (each range ascending, ranges in order) are fixed at the range boundaries and
//!    filtered in place (`chain`); otherwise the runs are hash-partitioned and grouped per partition by hash
//!    aggregation (`part`, `hagg`); the passing groups sorted by value, then merged (`pmerge::parallel_merge` from
//!    `SERIAL_MERGE` rows on).
//!
//! Proof: `sem`/`normal`/`body`/`capacity` give the statement's meaning over the stored arrays (`normal::rsum`);
//! `scan`/`groups`/`runs`/`chain`/`part`/`hagg` relate the groups to those sums; `output::lemma_answer_rows` turns a
//! sorted permutation of the passing groups into an allowed output.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::query::param_domain;
use crate::gendb_entry::{Answer, answer_meets, stores_ready, bound_db};
use crate::gendb_entry::stores::{Stores, StoresView};
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS, WorkerTask, fork_join};
use crate::gendb_entry::runtime::{QueryError, WorkerFailure};
use crate::gendb_params::Params;
use crate::stores::flat_partsupp::interface as psi;
use crate::stores::flat_supplier::interface as si;
use crate::agent::model::*;
use crate::agent::sem::params_of;
use crate::agent::normal::*;
use crate::agent::groups::*;
use crate::agent::runs::*;
use crate::agent::output::*;
use crate::agent::scan::*;
use crate::agent::supp::*;
use crate::agent::probe::*;
use crate::agent::kmerge::{all_strict, cat_views, lemma_cat_views_prefix};
use crate::agent::chain::{is_chained, fix_boundaries, filter_lists};
use crate::agent::part::group_parts;
use crate::agent::filter::{Sorted, ms_all, lemma_n_all, n_all};
use crate::agent::common::msort::{pairs, lemma_pairs_frame};
use crate::agent::answer::*;
use crate::agent::pmerge::parallel_merge;
use crate::agent::common::msort::desc;
use crate::agent::common::kset::{has_key, incr, sort_unique};

pub mod common;
pub mod model;
pub mod sem;
pub mod normal;
pub mod body;
pub mod capacity;
pub mod groups;
pub mod runs;
pub mod scan;
pub mod supp;
pub mod probe;
pub mod output;
pub mod filter;
pub mod answer;
pub mod kmerge;
pub mod chain;
pub mod part;
pub mod pmerge;
pub mod hagg;

verus! {

// ------------------------------------------------------------------------------------------ the supplier probe

/// The supplier probe for the nations `want` (strictly increasing keys): the row bitmap when the supplier keys are
/// dense, an exact key bitmap when their range is small enough, a hashed filter otherwise.
fn build_probe(skeys: &'static [i64], snk: &'static [i64], ns: usize, want: Vec<i64>, workers: usize,
    dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>, Ghost(p): Ghost<Seq<u8>>) -> (r: Result<Probe, WorkerFailure>)
    requires
        stores_wf(sv), keys_ok(sv), skeys@ == s_keys(sv), snk@ == s_nks(sv), ns == supp_n(sv),
        want_ok(sv, p, want@), incr(want@), 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(pr) ==> probe_ok(pr, sv, p),
{
    let none: Arc<Vec<i64>> = Arc::new(Vec::new());
    let noidx: Arc<Vec<usize>> = Arc::new(Vec::new());
    if ns == 0 {
        let words: Vec<u64> = vec![0u64; 1];
        return Ok(Probe { hashed: false, bsearch: false, fmix: false, words: Arc::new(words), base: 0, nbits: 0, shift: 0, qkeys: none,
            qoffs: noidx, qlg: 1 });
    }
    let base: i64 = skeys[0];
    let stasks = if workers > 8 { 8 } else { workers };
    let (bits, dense) = match supplier_bits(skeys, snk, ns, base, want.clone(), stasks, dispatch, Ghost(sv), Ghost(p)) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    if dense && (ns as u64) <= 0x4000_0000_0000_0000u64 {
        proof {
            lemma_dense_kbits(bits@, sv, p, base as int);
        }
        return Ok(Probe { hashed: false, bsearch: false, fmix: false, words: Arc::new(bits), base, nbits: ns, shift: 0, qkeys: none,
            qoffs: noidx, qlg: 1 });
    }
    let (kmin, kmax) = key_range(skeys, ns, Ghost(sv));
    let range: i128 = kmax as i128 - kmin as i128 + 1;
    let ns128: i128 = (ns as u64) as i128;
    proof {
        assert(ns128 * 32 <= 0xFFFF_FFFF_FFFF_FFFFi128 * 32) by (nonlinear_arith) requires 0 <= ns128 <= 0xFFFF_FFFF_FFFF_FFFFi128;
    }
    if range <= ns128 * (RANGE_PER_SUPPLIER as i128) + 4096 && range <= 0x4000_0000_0000_0000
        && range <= usize::MAX as i128 {
        let nbits = range as usize;
        let words = offset_bits(skeys, ns, kmin, nbits, &bits, Ghost(sv), Ghost(p));
        return Ok(Probe { hashed: false, bsearch: false, fmix: false, words: Arc::new(words), base: kmin, nbits, shift: 0, qkeys: none,
            qoffs: noidx, qlg: 1 });
    }
    let (words, shift, fmix, qk, qoffs, qlg, bsearch) = hashed_filter(skeys, ns, &bits, Ghost(sv), Ghost(p));
    Ok(Probe { hashed: true, bsearch, fmix, words: Arc::new(words), base: 0, nbits: 0, shift, qkeys: Arc::new(qk),
        qoffs: Arc::new(qoffs), qlg })
}

// ------------------------------------------------------------------------------------------ the scan phase

/// Row ranges `[rg[t].0, rg[t].1)` that cover `[0, n)` in order.
#[verifier::opaque]
pub open spec fn ranges_ok(rg: Seq<(int, int)>, n: int) -> bool {
    &&& rg.len() >= 1
    &&& rg[0].0 == 0 && rg[rg.len() - 1].1 == n
    &&& forall|t: int| 0 <= t < rg.len() ==> (#[trigger] rg[t]).0 <= rg[t].1
    &&& forall|t: int| 0 < t < rg.len() ==> (#[trigger] rg[t]).0 == rg[t - 1].1
}

/// Scan the partsupp rows in `nt` ranges of about equal row counts.
fn scan_all(pk: &'static [i64], sk: &'static [i64], aq: &'static [i64], cost: &'static [i128], n: usize,
    probe: &Probe, nt: usize, dispatch: &mut Dispatch,
    Ghost(sv): Ghost<StoresView>, Ghost(p): Ghost<Seq<u8>>) -> (r: Result<(Vec<ScanOut>, Ghost<Seq<(int, int)>>), WorkerFailure>)
    requires
        stores_wf(sv), bounds_ok(sv),
        pk@ == ps_pkeys(sv), sk@ == ps_skeys(sv), aq@ == ps_aqs(sv), cost@ == ps_costs(sv), n == ps_n(sv),
        probe_ok(*probe, sv, p),
        1 <= nt <= MAX_WORKERS,
    ensures
        r matches Ok((outs, rg)) ==> outs@.len() == rg@.len() && rg@.len() == nt && ranges_ok(rg@, n as int)
            && forall|t: int| 0 <= t < nt ==> scan_post(sv, p, (#[trigger] rg@[t]).0, rg@[t].1, outs@[t]),
{
    let q = n / nt;
    let per = if q < usize::MAX { q + 1 } else { q };
    let mut tasks: Vec<ScanTask> = Vec::new();
    let ghost mut rg: Seq<(int, int)> = Seq::empty();
    let mut lo: usize = 0;
    let mut t: usize = 0;
    while t < nt
        invariant
            stores_wf(sv), bounds_ok(sv),
            pk@ == ps_pkeys(sv), sk@ == ps_skeys(sv), aq@ == ps_aqs(sv), cost@ == ps_costs(sv), n == ps_n(sv),
            probe_ok(*probe, sv, p),
            1 <= nt <= MAX_WORKERS, t <= nt, lo <= n,
            tasks@.len() == t, rg.len() == t,
            forall|i: int| 0 <= i < t ==> (#[trigger] tasks@[i]).pre() && tasks@[i].lo == rg[i].0 && tasks@[i].hi == rg[i].1
                && tasks@[i].sv@ == sv && tasks@[i].p@ == p,
            forall|i: int| 0 <= i < t ==> (#[trigger] rg[i]).0 <= rg[i].1,
            forall|i: int| 0 < i < t ==> (#[trigger] rg[i]).0 == rg[i - 1].1,
            t == 0 ==> lo == 0,
            t > 0 ==> rg[0].0 == 0 && rg[t - 1].1 == lo,
            t == nt ==> lo == n,
        decreases nt - t,
    {
        let hi = if t + 1 == nt { n } else if n - lo > per { lo + per } else { n };
        let pr = Probe { hashed: probe.hashed, bsearch: probe.bsearch, fmix: probe.fmix, words: probe.words.clone(), base: probe.base, nbits: probe.nbits,
            shift: probe.shift, qkeys: probe.qkeys.clone(), qoffs: probe.qoffs.clone(), qlg: probe.qlg };
        assert(pr.words == probe.words && pr.qkeys == probe.qkeys && pr.qoffs == probe.qoffs);
        let task = ScanTask { pk, sk, aq, cost, lo, hi, probe: pr, sv: Ghost(sv), p: Ghost(p) };
        let ghost tasks0 = tasks@;
        let ghost rg0 = rg;
        tasks.push(task);
        proof {
            rg = rg.push((lo as int, hi as int));
            assert forall|i: int| 0 <= i < t + 1 implies (#[trigger] tasks@[i]).pre() && tasks@[i].lo == rg[i].0 && tasks@[i].hi == rg[i].1
                && tasks@[i].sv@ == sv && tasks@[i].p@ == p by {
                if i < t { assert(tasks@[i] == tasks0[i] && rg[i] == rg0[i]); }
            }
            assert forall|i: int| 0 <= i < t + 1 implies (#[trigger] rg[i]).0 <= rg[i].1 by {
                if i < t { assert(rg[i] == rg0[i]); }
            }
            assert forall|i: int| 0 < i < t + 1 implies (#[trigger] rg[i]).0 == rg[i - 1].1 by {
                if i < t { assert(rg[i] == rg0[i] && rg[i - 1] == rg0[i - 1]); }
            }
        }
        lo = hi;
        t = t + 1;
    }
    let ghost tg = tasks@;
    let outs = if nt == 1 {
        let mut tasks = tasks;
        let only = tasks.pop().unwrap();
        assert(only == tg[0]);
        let o = only.run();
        let mut v: Vec<ScanOut> = Vec::new();
        v.push(o);
        v
    } else {
        match fork_join(dispatch, tasks) {
            Ok(o) => o,
            Err(e) => return Err(e),
        }
    };
    proof {
        reveal(ranges_ok);
        assert forall|i: int| 0 <= i < nt implies scan_post(sv, p, (#[trigger] rg[i]).0, rg[i].1, outs@[i]) by {
            assert(tg[i].post(outs@[i]));
        }
    }
    Ok((outs, Ghost(rg)))
}

// ------------------------------------------------------------------------------------------ the combination

/// Combination verdicts: every range done within the capacity; the absolute mass leaves `i128`.
pub const RUNS: u8 = 0;
pub const MASS: u8 = 1;

/// The ranges' run lists, total and absolute mass.
pub struct Combined {
    pub verdict: u8,
    pub lists: Vec<Sorted>,
    pub sorted: Vec<bool>,
    pub runs: usize,
    pub total: i128,
    pub mass: i128,
}

/// What the combination establishes.
pub open spec fn combined_ok(sv: StoresView, p: Seq<u8>, n: int, nt: int, c: Combined) -> bool {
    &&& c.verdict == RUNS || c.verdict == MASS
    &&& c.verdict == MASS ==> rsum(sv, p, t_absv(sv), 0, n) > imax()
    &&& c.verdict == RUNS ==> {
        &&& c.lists@.len() == nt && c.sorted@.len() == nt
        &&& forall|t: int| 0 <= t < nt ==> (#[trigger] c.lists@[t]).wf() && (c.sorted@[t] ==> strict(c.lists@[t].view()))
        &&& c.runs == cat_views(c.lists@, nt).len()
        &&& runs_ok(sv, p, 0, n, cat_views(c.lists@, nt))
        &&& rs_abs(cat_views(c.lists@, nt)) <= c.mass
        &&& cat_views(c.lists@, nt).len() <= n
        &&& c.total == rsum(sv, p, t_val(sv), 0, n)
        &&& c.mass == rsum(sv, p, t_absv(sv), 0, n)
    }
}

/// Facts of range `t` of `rg`.
proof fn lemma_range_at(rg: Seq<(int, int)>, n: int, t: int)
    requires ranges_ok(rg, n), 0 <= t < rg.len(),
    ensures
        rg[t].0 == (if t == 0 { 0 } else { rg[t - 1].1 }),
        0 <= rg[t].0 <= rg[t].1 <= n,
        t == rg.len() - 1 ==> rg[t].1 == n,
{
    reveal(ranges_ok);
    lemma_range_bounds(rg, n, t);
}

proof fn lemma_range_bounds(rg: Seq<(int, int)>, n: int, t: int)
    requires ranges_ok(rg, n), 0 <= t < rg.len(),
    ensures 0 <= rg[t].0 <= rg[t].1 <= n,
    decreases rg.len() - t,
{
    reveal(ranges_ok);
    lemma_range_lo(rg, t);
    if t < rg.len() - 1 {
        lemma_range_bounds(rg, n, t + 1);
        assert(rg[t + 1].0 == rg[t].1);
    }
}

proof fn lemma_range_lo(rg: Seq<(int, int)>, t: int)
    requires
        0 <= t < rg.len(), rg[0].0 == 0,
        forall|i: int| 0 <= i < rg.len() ==> (#[trigger] rg[i]).0 <= rg[i].1,
        forall|i: int| 0 < i < rg.len() ==> (#[trigger] rg[i]).0 == rg[i - 1].1,
    ensures 0 <= rg[t].0,
    decreases t,
{
    if t > 0 {
        lemma_range_lo(rg, t - 1);
    }
}

/// Check the ranges' outcomes and combine their run lists, totals and masses.
fn combine(outs: Vec<ScanOut>, Ghost(rg): Ghost<Seq<(int, int)>>, n: usize,
    Ghost(sv): Ghost<StoresView>, Ghost(p): Ghost<Seq<u8>>) -> (c: Combined)
    requires
        stores_wf(sv), n == ps_n(sv),
        outs@.len() == rg.len(), ranges_ok(rg, n as int),
        forall|t: int| 0 <= t < rg.len() ==> scan_post(sv, p, (#[trigger] rg[t]).0, rg[t].1, outs@[t]),
    ensures combined_ok(sv, p, n as int, rg.len() as int, c),
{
    let nt = outs.len();
    let ghost o0 = outs@;
    let mut outs = outs;
    let mut lists: Vec<Sorted> = Vec::new();
    let mut sorted: Vec<bool> = Vec::new();
    let mut runs: usize = 0;
    let mut total: i128 = 0;
    let mut mass: i128 = 0;
    let mut t: usize = 0;
    proof {
        lemma_runs_empty(sv, p, 0);
        assert(cat_views(lists@, 0) =~= Seq::<(int, int)>::empty());
    }
    while t < nt
        invariant
            stores_wf(sv), n == ps_n(sv),
            nt == o0.len(), nt == rg.len(), ranges_ok(rg, n as int), t <= nt,
            outs@.len() == nt - t,
            forall|i: int| 0 <= i < nt - t ==> #[trigger] outs@[i] == o0[i + t],
            forall|i: int| 0 <= i < rg.len() ==> scan_post(sv, p, (#[trigger] rg[i]).0, rg[i].1, o0[i]),
            lists@.len() == t, sorted@.len() == t,
            forall|i: int| 0 <= i < t ==> (#[trigger] lists@[i]).wf() && (sorted@[i] ==> strict(lists@[i].view())),
            runs == cat_views(lists@, t as int).len(),
            runs_ok(sv, p, 0, if t == 0 { 0 } else { rg[t - 1].1 }, cat_views(lists@, t as int)),
            rs_abs(cat_views(lists@, t as int)) <= mass,
            cat_views(lists@, t as int).len() <= if t == 0 { 0 } else { rg[t - 1].1 },
            total == rsum(sv, p, t_val(sv), 0, if t == 0 { 0 } else { rg[t - 1].1 }),
            mass == rsum(sv, p, t_absv(sv), 0, if t == 0 { 0 } else { rg[t - 1].1 }),
        decreases nt - t,
    {
        let ghost ob = outs@;
        let o = outs.remove(0);
        let ghost (lo, hi) = rg[t as int];
        proof {
            assert(o == o0[t as int]) by { assert(ob[0] == o0[0 + t]); }
            assert forall|i: int| 0 <= i < nt - (t + 1) implies #[trigger] outs@[i] == o0[i + (t + 1)] by {
                assert(outs@[i] == ob[i + 1]);
                assert(ob[i + 1] == o0[(i + 1) + t]);
            }
            assert(scan_post(sv, p, lo, hi, o));
            lemma_scan_post(sv, p, lo, hi, o);
            lemma_range_at(rg, n as int, t as int);
            lemma_rsum_nonneg(sv, p, t_absv(sv), 0, lo);
        }
        if o.status == OVER {
            proof {
                lemma_mass_sub(sv, p, 0, lo, hi, n as int);
            }
            return Combined { verdict: MASS, lists, sorted, runs, total, mass };
        }
        if o.mass > i128::MAX - mass {
            proof {
                lemma_rsum_split(sv, p, t_absv(sv), 0, lo, hi);
                lemma_mass_sub(sv, p, 0, 0, hi, n as int);
            }
            return Combined { verdict: MASS, lists, sorted, runs, total, mass };
        }
        proof {
            lemma_rsum_split(sv, p, t_absv(sv), 0, lo, hi);
            lemma_rsum_split(sv, p, t_val(sv), 0, lo, hi);
            lemma_rsum_bounds(sv, p, 0, 0, hi);
            lemma_runs_concat(sv, p, 0, lo, hi, cat_views(lists@, t as int), o.list.view());
            lemma_abs_concat(cat_views(lists@, t as int), o.list.view());
        }
        mass = mass + o.mass;
        total = total + o.total;
        proof {
            assert(cat_views(lists@, t as int).len() + o.list.view().len() <= hi);
        }
        runs = runs + o.list.n;
        let ghost l0 = lists@;
        let ghost s0 = sorted@;
        let ScanOut { list, status: _, sorted: so, first_key: _, last_key: _, total: _, mass: _ } = o;
        lists.push(list);
        sorted.push(so);
        proof {
            assert(lists@.drop_last() =~= l0);
            assert(cat_views(lists@, t as int) == cat_views(l0, t as int)) by {
                lemma_cat_views_prefix(lists@, l0, t as int);
            }
            assert forall|i: int| 0 <= i < t + 1 implies (#[trigger] lists@[i]).wf() && (sorted@[i] ==> strict(lists@[i].view())) by {
                if i < t { assert(lists@[i] == l0[i] && sorted@[i] == s0[i]); }
            }
        }
        t = t + 1;
    }
    proof {
        if nt > 0 {
            lemma_range_at(rg, n as int, nt - 1);
        }
        reveal(ranges_ok);
    }
    Combined { verdict: RUNS, lists, sorted, runs, total, mass }
}

// ------------------------------------------------------------------------------------------ the entry

/// Output rows below which the sorted lists are merged on the calling thread, and output rows per merge task.
pub const SERIAL_MERGE: usize = 16_384;

/// Merge sorted lists on this thread: their pairs copied together and sorted by sum, descending.
fn merge_serial(fs: Vec<Sorted>, total: usize) -> (r: Sorted)
    requires
        forall|i: int| 0 <= i < fs@.len() ==> (#[trigger] fs@[i]).wf(),
        total == ms_all(fs@).len(),
    ensures r.wf() && desc(r.view()) && r.view().to_multiset() == ms_all(fs@),
{
    broadcast use vstd::multiset::group_multiset_axioms, vstd::seq_lib::group_to_multiset_ensures;
    proof {
        lemma_n_all(fs@);
        assert(fs@.take(0) =~= Seq::<Sorted>::empty());
    }
    let mut rv: Vec<i128> = vec![0i128; total];
    let mut rk: Vec<i64> = vec![0i64; total];
    let mut off: usize = 0;
    let mut t: usize = 0;
    proof {
        assert(pairs(rv@, rk@, 0, 0) =~= Seq::<(int, int)>::empty());
        assert(ms_all(fs@.take(0)) =~= vstd::multiset::Multiset::<(int, int)>::empty());
    }
    while t < fs.len()
        invariant
            t <= fs@.len(), rv@.len() == total, rk@.len() == total,
            forall|i: int| 0 <= i < fs@.len() ==> (#[trigger] fs@[i]).wf(),
            n_all(fs@) == total, off == n_all(fs@.take(t as int)),
            pairs(rv@, rk@, 0, off as int).to_multiset() == ms_all(fs@.take(t as int)),
        decreases fs@.len() - t,
    {
        let l = &fs[t];
        proof {
            crate::agent::filter::lemma_n_all_take(fs@, t + 1);
            crate::agent::filter::lemma_n_all_mono(fs@, t + 1);
            assert(l.wf());
        }
        let ghost rv0 = rv@;
        let ghost rk0 = rk@;
        crate::agent::filter::copy_to(&l.v, &l.k, l.n, &mut rv, &mut rk, off);
        proof {
            lemma_pairs_frame(rv0, rk0, rv@, rk@, 0, off as int);
            crate::agent::filter::lemma_pairs_ms_split(rv@, rk@, 0, off as int, off + l.n);
            assert(fs@.take(t + 1).drop_last() =~= fs@.take(t as int));
            assert(fs@.take(t + 1).last() == *l);
        }
        off = off + l.n;
        t = t + 1;
    }
    proof {
        assert(fs@.take(fs@.len() as int) =~= fs@);
    }
    let mut bv: Vec<i128> = vec![0i128; total];
    let mut bk: Vec<i64> = vec![0i64; total];
    crate::agent::common::msort::sort_range(&mut rv, &mut rk, &mut bv, &mut bk, 0, off);
    Sorted { v: rv, k: rk, n: off }
}

/// TPC-H Q11 over the flat storages (see the module comment).
pub fn query(stores: &mut Stores, params: &Params, workers: usize, dispatch: &mut Dispatch) -> (r: Result<Answer, QueryError>)
    requires
        stores_ready(old(stores)@),
        param_domain(params@),
        1 <= workers <= MAX_WORKERS,
    ensures
        answer_meets(old(stores)@, params@, r),
{
    broadcast use vstd::multiset::group_multiset_axioms, vstd::seq_lib::group_to_multiset_ensures;
    let ghost sv = stores@;
    proof {
        let db0 = choose|db: Database| #[trigger] bound_db(sv, db);
        lemma_tables(sv, db0);
        lemma_keys(sv, db0);
        lemma_bounds(sv, db0);
    }
    let p = params.p0;
    let c2 = params.p1;
    let ghost pp = p@;
    proof {
        assert(params@ =~= params_of(pp, c2 as int));
    }
    let named = nations_named(stores, p, Ghost(sv));
    let want = sort_unique(&named);
    proof {
        assert forall|j: int| 0 <= j < want@.len() implies key_named(sv, pp, #[trigger] want@[j] as int) by {
            assert(has_key(want@, want@[j] as int));
            assert(has_key(named@, want@[j] as int));
            let i = choose|i: int| 0 <= i < named@.len() && #[trigger] named@[i] as int == want@[j] as int;
            assert(key_named(sv, pp, named@[i] as int));
        }
        assert forall|d: int| 0 <= d < nat_n(sv) && #[trigger] nat_ok(sv, pp, d) implies in_want(want@, n_keys(sv)[d] as int) by {
            assert(in_want(named@, n_keys(sv)[d] as int));
            assert(has_key(named@, n_keys(sv)[d] as int));
        }
    }
    // the columns, as whole stored parts
    let ns = stores.flat_supplier.part_len(si::S_SUPPKEY);
    let skeys = stores.flat_supplier.extent_i64(si::S_SUPPKEY, 0, ns);
    let snk = stores.flat_supplier.extent_i64(si::S_NATIONKEY, 0, ns);
    let n = stores.flat_partsupp.part_len(psi::PS_PARTKEY);
    let pk = stores.flat_partsupp.extent_i64(psi::PS_PARTKEY, 0, n);
    let sk = stores.flat_partsupp.extent_i64(psi::PS_SUPPKEY, 0, n);
    let aq = stores.flat_partsupp.extent_i64(psi::PS_AVAILQTY, 0, n);
    let cost = stores.flat_partsupp.extent_i128(psi::PS_SUPPLYCOST, 0, n);
    proof {
        assert(skeys@ =~= s_keys(sv));
        assert(snk@ =~= s_nks(sv));
        assert(pk@ =~= ps_pkeys(sv));
        assert(sk@ =~= ps_skeys(sv));
        assert(aq@ =~= ps_aqs(sv));
        assert(cost@ =~= ps_costs(sv));
    }
    let probe = match build_probe(skeys, snk, ns, want, workers, dispatch, Ghost(sv), Ghost(pp)) {
        Ok(x) => x,
        Err(e) => return Err(QueryError::WorkerFailed(e)),
    };
    let (outs, Ghost(rg)) = match scan_all(pk, sk, aq, cost, n, &probe, workers, dispatch, Ghost(sv), Ghost(pp)) {
        Ok(x) => x,
        Err(e) => return Err(QueryError::WorkerFailed(e)),
    };
    let comb = combine(outs, Ghost(rg), n, Ghost(sv), Ghost(pp));
    if comb.verdict == MASS {
        proof {
            lemma_some_row(sv, pp, 0, n as int);
            lemma_answer_capacity(sv, pp, c2 as int);
        }
        return Ok(Answer::Capacity);
    }
    let thr = match threshold(comb.total, c2) {
        Some(t) => t,
        None => {
            proof {
                assert(comb.total as int * c2 as int != 0);
                assert(comb.total != 0) by (nonlinear_arith) requires comb.total as int * c2 as int != 0;
                lemma_some_row(sv, pp, 0, n as int);
                lemma_answer_capacity(sv, pp, c2 as int);
            }
            return Ok(Answer::Capacity);
        },
    };
    let Combined { verdict: _, lists, sorted, runs, total: _, mass } = comb;
    let ghost ls = lists@;
    let ghost all = cat_views(ls, workers as int);
    proof {
        lemma_abs_nonneg(all);
    }
    // the groups: in place when the ranges' runs are already in key order, else by hash partitions; the passing
    // ones sorted by value
    let (fs, Ghost(g)) = if is_chained(&lists, &sorted) {
        let fixed = fix_boundaries(lists);
        let ghost gf = cat_views(fixed@, fixed@.len() as int);
        proof {
            assert forall|t: int| 0 <= t < fixed@.len() implies (#[trigger] fixed@[t]).wf() by {}
            lemma_strict_distinct(gf);
        }
        match filter_lists(fixed, thr, runs, dispatch) {
            Ok(x) => (x, Ghost(gf)),
            Err(e) => return Err(QueryError::WorkerFailed(e)),
        }
    } else {
        match group_parts(lists, runs, thr, workers, dispatch) {
            Ok(x) => x,
            Err(e) => return Err(QueryError::WorkerFailed(e)),
        }
    };
    proof {
        // the groups: distinct keys, the sums and keys of all runs, so at most as many as runs (rows)
        assert(distinct(g));
        assert forall|k: int| #[trigger] rs_sum(g, k) == rs_sum(all, k) by {}
        assert forall|k: int| #[trigger] rs_has(g, k) == rs_has(all, k) by {}
        lemma_distinct_len(g, all);
    }
    // ORDER BY: the buckets merged by value
    let ghost fsv = fs@;
    proof {
        lemma_n_all(fsv);
        crate::agent::groups::lemma_above_len(g, thr as int);
        assert(above(g, thr as int).to_multiset().len() == above(g, thr as int).len());
    }
    let nout = crate::agent::pmerge::n_all_exec(&fs);
    let f = if fs.len() >= 2 && nout >= SERIAL_MERGE && workers >= 2 {
        // about SERIAL_MERGE rows per merge task
        let nbm = if nout / SERIAL_MERGE >= workers { workers } else if nout / SERIAL_MERGE < 2 { 2 } else { nout / SERIAL_MERGE };
        match parallel_merge(fs, nbm, dispatch) {
            Ok(x) => x,
            Err(e) => return Err(QueryError::WorkerFailed(e)),
        }
    } else if fs.len() >= 2 {
        merge_serial(fs, nout)
    } else {
        let mut fs = fs;
        let only = fs.pop().unwrap();
        proof {
            assert(fsv.len() == 1);
            assert(fsv.drop_last() =~= Seq::<Sorted>::empty());
            assert(fsv.last() == only);
            assert(ms_all(fsv.drop_last()) == vstd::multiset::Multiset::<(int, int)>::empty());
            assert(ms_all(fsv) == ms_all(fsv.drop_last()).add(only.view().to_multiset()));
            assert(ms_all(fsv) =~= only.view().to_multiset());
        }
        only
    };
    assert(f.wf() && desc(f.view()) && f.view().to_multiset() == ms_all(fsv));
    let ghost fv = f.view();
    let c = columns_of(f);
    proof {
        // the groups are whole and distinct
        assert forall|k: int| #[trigger] rs_sum(g, k) == rsum(sv, pp, t_sum(sv, k), 0, n as int) by {
            assert(rs_sum(g, k) == rs_sum(all, k));
        }
        assert forall|k: int| #[trigger] rs_has(g, k) <==> rsum(sv, pp, t_cnt(sv, k), 0, n as int) > 0 by {
            assert(rs_has(g, k) == rs_has(all, k));
        }
        assert(runs_ok(sv, pp, 0, n as int, g));
        assert forall|i: int| 0 <= i < g.len() implies grp_ok(sv, pp, #[trigger] g[i]) by {
            lemma_distinct_entry(sv, pp, 0, n as int, g, i);
        }
        assert forall|k: int| rsum(sv, pp, t_cnt(sv, k), 0, ps_n(sv) as int) > 0
            implies exists|i: int| 0 <= i < g.len() && #[trigger] g[i].1 == k by {
            assert(rs_has(g, k));
        }
        lemma_list_from_table(sv, pp, thr as int, g);
        lemma_answer_rows(sv, pp, c2 as int, thr as int, above(g, thr as int), fv);
    }
    Ok(Answer::Columns(c))
}

} // verus!
