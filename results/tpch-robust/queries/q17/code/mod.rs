//! TPC-H Q17 (small-quantity-order revenue) over the flat `lineitem` and `part` storages:
//! `SUM(l_extendedprice) / 7.0` over the lineitems of the parts of brand `$1` and container `$2` whose quantity is
//! below `0.2 * AVG(l_quantity)` of their part.
//!
//! Plan of a call (`query`); `workers` is a maximum, and each phase picks its own task count:
//! 1. read the columns as whole stored parts (`cols`);
//! 2. the part pass (`parts`, parallel over guided row ranges, `common::ranges`): the keys of the part
//!    rows with brand = `$1` and container = `$2`, in row order; a parameter whose bytes occur nowhere in its
//!    column selects no part without a pass over the rows (`common::find`); without a selected part the answer
//!    is NULL at once;
//! 3. the key set (`common::keyset`): when the selected keys are dense in their range, a bitmap and a slot table
//!    over that range (`common::dense`); else two bit filters (for at most `FILTER_MAX_KEYS` keys) and a hash
//!    table for the exact slot lookup, in sub-tables built in parallel when there are many keys;
//! 4. the lineitem scan (`scan`, parallel over guided row ranges: large first, small last, so that faster threads
//!    take more and the pass ends evenly):
//!    per chunk of rows the bitmap or filter test (with more than `FILTER_MAX_KEYS` keys there is none and every
//!    row is looked up), then the slot lookup of the candidates; each hit (slot, quantity, price) goes to the
//!    bucket of its slot (`2^bsh` slots per bucket, `plan_buckets`);
//! 5. per bucket, in parallel (`agg`): the quantity sum and row count of each slot, then the test of each hit
//!    against its slot's subquery value (`5 * q * cnt < sum` when the slot is small, else the exact comparison
//!    with its AVG) and the price sum and count of the qualifying hits; the bucket totals are summed in order;
//! 6. the outcome: NULL without a qualifying row, else PostgreSQL's numeric division `sum / 7.0`, its SQL error,
//!    or `Capacity` outside its executable domain (or a slot's AVG outside its domain).
//!
//! Proof: the tables are the stored arrays (`tables`); the subquery's value is computed for every outer row
//! (`sub`); the WHERE keeps the joined rows that join a selected part with a quantity below that value
//! (`joined`); its sums are per-lineitem range sums since the part key is a primary key (`common::sum_pick`); the
//! aggregate and the division are stated from these totals (`body`); `outcome` (and `capacity`) state the fixed
//! claim for each outcome over every bound database.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::gendb_entry::{Answer, answer_meets, stores_ready, bound_db};
use crate::gendb_entry::stores::Stores;
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS};
use crate::gendb_entry::runtime::QueryError;
use crate::gendb_params::Params;
use crate::query::param_domain;
use crate::exec::value::EVal;
use crate::exec::fns::div::num_div_exec;
use crate::spec::fns::div::num_div_fits;
use crate::spec::ast::Literal;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::runtime::WorkerFailure;

pub mod common;
pub mod tables;
pub mod ast;
pub mod sub;
pub mod joined;
pub mod body;
pub mod avgcmp;
pub mod capacity;
pub mod outcome;
pub mod cols;
pub mod parts;
pub mod keys;
pub mod scan;
pub mod qualify;
pub mod agg;

use tables::*;
use sub::{sizes_ok, ksum, kcnt};
use joined::{pb, pc};
use body::*;
use cols::*;
use parts::*;
use keys::*;
use scan::*;
use qualify::*;
use agg::*;
use outcome::*;
use common::keyset::*;
use common::selection::*;
use common::words::lit_word;
use common::ranges::*;

verus! {

/// The smallest range of a part task (rows; `common::ranges::plan_ranges`).
pub const MIN_PART_ROWS: usize = 65536;
/// The smallest range of a scan task (rows: 2 MiB of part keys).
pub const MIN_SCAN_ROWS: usize = 262144;
/// Slots per bucket: at least `2^MIN_BUCKET_BITS`, at most `2^MAX_BUCKET_BITS`.
pub const MIN_BUCKET_BITS: u64 = 10;
pub const MAX_BUCKET_BITS: u64 = 30;

/// A condition false on every row selects no row.
proof fn lemma_no_rows(lo: int, hi: int, p: spec_fn(int) -> bool)
    requires forall|l: int| lo <= l < hi ==> !#[trigger] p(l),
    ensures range_filter(lo, hi, p) == Seq::<int>::empty(),
    decreases hi - lo,
{
    if hi > lo {
        lemma_no_rows(lo, hi - 1, p);
    }
}

/// The buckets of `n >= 1` distinct keys: every slot's bucket is below `nb = ((n - 1) >> bsh) + 1`.
proof fn lemma_slots(keys: Seq<i64>, n: usize, bsh: u64, nb: usize)
    requires
        n >= 1, keys.len() == n, bsh < 64, nb as int == (((n - 1) as usize) >> bsh) + 1,
        forall|s: int, t: int| 0 <= s < keys.len() && 0 <= t < keys.len() && #[trigger] keys[s] == #[trigger] keys[t] ==> s == t,
    ensures slots_ok(keys, nb as int, bsh),
{
    assert forall|s: int| 0 <= s < keys.len() implies #[trigger] bkt(s as usize, bsh) < nb by {
        let x = s as usize;
        let m = (n - 1) as usize;
        assert(x <= m);
        assert((x as u64) <= (m as u64));
        assert((x as u64) <= (m as u64) ==> (x as u64) >> bsh <= (m as u64) >> bsh) by (bit_vector);
        assert((m as u64) >> bsh == ((m >> bsh) as u64)) by (bit_vector);
    }
}

/// No selected part: the totals are 0.
proof fn lemma_none_selected(sv: StoresView, ps: Seq<Literal>, keys: Seq<i64>, srows: Seq<int>)
    requires keys_ok(keys, srows, sv, ps), keys_unique(p_key(sv)), keys.len() == 0, domains_ok(sv), sizes_ok(sv),
    ensures tot(sv, ps).cnt == 0, tot(sv, ps).sum == 0,
{
    lemma_final_tot(keys, srows, sv, ps);
    assert forall|l: int| 0 <= l < n_l(sv) implies !#[trigger] inrow(keys, sv)(l) by {}
    lemma_no_rows(0, n_l(sv) as int, inrow(keys, sv));
    lemma_tot_bounds(sv, ps);
}

/// A bucket's local arrays (about 70 bytes per slot over the aggregation's arrays) fit in a core's L2 cache up to
/// `2^LOCAL_BITS` slots.
pub const LOCAL_BITS: u64 = 13;
/// Buckets at most (each scan task keeps one list per bucket), unless `2^MAX_BUCKET_BITS` slots per bucket are needed.
pub const MAX_BUCKETS: usize = 1024;
/// Record lists (scan tasks x buckets) at most for more buckets than workers: the lists are regrouped by bucket on the
/// calling thread.
pub const MAX_LISTS: usize = 16384;

/// The bucket shift for `n >= 1` slots and `nt >= 1` scan tasks: `2^bsh` slots per bucket; one bucket per worker,
/// or more buckets of at most `2^LOCAL_BITS` slots (cache-sized local arrays) while the lists stay few (at most
/// `MAX_LISTS / nt` and `MAX_BUCKETS` buckets: in effect with few workers, whose buckets would be large).
fn plan_buckets(n: usize, workers: usize, nt: usize) -> (r: (u64, usize))
    requires n >= 1, workers >= 1, nt >= 1,
    ensures MIN_BUCKET_BITS <= r.0 <= MAX_BUCKET_BITS, r.1 as int == (((n - 1) as usize) >> r.0) + 1,
{
    let room = MAX_LISTS / nt;
    let cap0 = if room > workers { room } else { workers };
    let cap = if cap0 > MAX_BUCKETS { MAX_BUCKETS } else { cap0 };
    let mut bsh: u64 = MIN_BUCKET_BITS;
    while bsh < MAX_BUCKET_BITS && (((n - 1) >> bsh) >= cap || (bsh < LOCAL_BITS && ((n - 1) >> bsh) >= workers))
        invariant MIN_BUCKET_BITS <= bsh <= MAX_BUCKET_BITS, n >= 1,
        decreases MAX_BUCKET_BITS - bsh,
    {
        bsh = bsh + 1;
    }
    proof { assert(((n - 1) as usize) >> bsh <= (n - 1) as usize) by (bit_vector); }
    (bsh, ((n - 1) >> bsh) + 1)
}

/// The totals of the qualifying listed rows: the scan into buckets, then the per-bucket aggregation.
fn hit_totals(lc: LineCols, ks: KeySet, workers: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>)
    -> (r: Result<Result<(i128, i128), usize>, WorkerFailure>)
    requires
        line_cols_ok(lc, sv), keyset_wf(&ks), domains_ok(sv), sizes_ok(sv), 1 <= workers <= MAX_WORKERS, ks.n >= 1,
        forall|s: int, t: int| 0 <= s < ks.keys@.len() && 0 <= t < ks.keys@.len() && #[trigger] ks.keys@[s] == #[trigger] ks.keys@[t] ==> s == t,
    ensures
        r matches Ok(Ok(x)) ==> x.0 as int == seq_sum(range_filter(0, n_l(sv) as int, inrow(ks.keys@, sv)), fprice(sv))
            && x.1 as int == seq_sum(range_filter(0, n_l(sv) as int, inrow(ks.keys@, sv)), fcnt(sv)),
        r matches Ok(Err(s)) ==> s < ks.keys@.len() && kcnt(sv, ks.keys@[s as int] as int) > 0
            && !num_div_fits(ksum(sv, ks.keys@[s as int] as int), 2, kcnt(sv, ks.keys@[s as int] as int), 0),
{
    let ghost keys = ks.keys@;
    let n = ks.n;
    let bnd = plan_ranges(lc.nl, workers, MIN_SCAN_ROWS);
    let nt = bnd.len() - 1;
    let (bsh, nb) = plan_buckets(n, workers, nt);
    proof { lemma_slots(keys, n, bsh, nb); }
    let ks = Arc::new(ks);
    let outs = match scan_pass(lc, ks.clone(), &bnd, nb, bsh, dispatch, Ghost(sv)) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    let res = match agg_pass(outs, nt, nb, bsh, workers, dispatch, Ghost(keys), Ghost(bnd@), Ghost(sv)) {
        Ok(r) => r,
        Err(e) => { return Err(e); },
    };
    Ok(merge_buckets(&res, nb, bsh, Ghost(keys), Ghost(sv)))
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
    let ghost db0 = choose|db: Database| bound_db(sv, db);
    proof {
        lemma_model(sv, db0);
        lemma_params_text(ps);
    }
    let c = read_cols(stores, Ghost(sv));
    let pbwm = lit_word(params.p0);
    let pcwm = lit_word(params.p1);
    let pc_ = PartCols {
        p_key: c.p_key, b_offs: c.b_offs, b_bytes: c.b_bytes, c_offs: c.c_offs, c_bytes: c.c_bytes, np: c.np,
        b_nb: c.b_nb, c_nb: c.c_nb,
        pb: params.p0, pbn: params.p0.len(), pbw: pbwm.0, pbm: pbwm.1,
        pc: params.p1, pcn: params.p1.len(), pcw: pcwm.0, pcm: pcwm.1,
    };
    proof {
        assert(params.p0@ == pb(ps));
        assert(params.p1@ == pc(ps));
    }
    // the part pass: the selected keys
    let pbnd = plan_ranges(c.np, workers, MIN_PART_ROWS);
    let (kv, Ghost(srows)) = match part_pass(pc_, &pbnd, workers, dispatch, Ghost(sv), Ghost(ps)) {
        Ok(x) => x,
        Err(e) => { return Err(QueryError::WorkerFailed(e)); },
    };
    let ghost keys = kv@;
    proof { lemma_keys_distinct(keys, srows, sv, ps); }
    if kv.len() == 0 {
        // no part is selected: no row qualifies
        proof { lemma_none_selected(sv, ps, keys, srows); }
        let rows = single_row(EVal::Null);
        proof { lemma_meets_row(sv, ps, rows, Val::Null); }
        return Ok(Answer::Rows(rows));
    }
    let ks = match keyset_build(kv, workers, dispatch) {
        Ok(k) => k,
        Err(e) => { return Err(QueryError::WorkerFailed(e)); },
    };
    let lc = LineCols { l_pkey: c.l_pkey, l_qty: c.l_qty, l_price: c.l_price, nl: c.nl };
    let (price_sum, nqual) = match hit_totals(lc, ks, workers, dispatch, Ghost(sv)) {
        Ok(Ok(x)) => x,
        Ok(Err(s)) => {
            proof { lemma_meets_capacity_avg(sv, ps, keys, srows, s as int); }
            return Ok(Answer::Capacity);
        },
        Err(e) => { return Err(QueryError::WorkerFailed(e)); },
    };
    let ghost t = tot(sv, ps);
    proof {
        lemma_final_tot(keys, srows, sv, ps);
        assert(price_sum as int == t.sum && nqual as int == t.cnt);
        lemma_tot_bounds(sv, ps);
    }
    // the outcome
    if nqual == 0 {
        let rows = single_row(EVal::Null);
        proof { lemma_meets_row(sv, ps, rows, Val::Null); }
        return Ok(Answer::Rows(rows));
    }
    match num_div_exec(price_sum, 2, 70, 1) {
        Ok(Ok(v)) => {
            let rows = single_row(v);
            proof { lemma_meets_row(sv, ps, rows, v@); }
            Ok(Answer::Rows(rows))
        },
        Ok(Err(e)) => {
            proof { lemma_meets_div_err(sv, ps, e); }
            Ok(Answer::SqlError(e))
        },
        Err(_) => {
            proof { lemma_meets_capacity(sv, ps); }
            Ok(Answer::Capacity)
        },
    }
}

} // verus!
