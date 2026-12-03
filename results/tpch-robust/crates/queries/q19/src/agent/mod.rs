//! TPC-H Q19 (discounted revenue) over the flat `lineitem` and `part` storages: `SUM(l_extendedprice * (1 -
//! l_discount))` over the lineitems whose part satisfies one of three branches (brand `$1`/`$3`/`$5`, a container
//! family, a size range) together with the branch's quantity window (`$2`/`$4`/`$6` to `+ 10`), shipped by air and
//! delivered in person.
//!
//! Plan of a call (`query`):
//! 1. read the columns as whole stored parts (`cols`); bind the parameters (`bind`; when some `$k + 10` leaves int4,
//!    the WHERE condition fails with that error on every joined row);
//! 2. the part pass (`parts`, parallel over 64-row words): per task, the keys and branch codes of its part rows that
//!    satisfy some branch; without any such key no lineitem row qualifies (NULL, no lineitem scan);
//! 3. the key map (`keymap`, `build`): when the qualifying keys are dense in their own range (range below
//!    `DENSE_KEYS` and below `DENSE_PER_KEY` times their number), a bit and a branch code byte per key of the range
//!    (`build::build_dense`); otherwise 64 hash partitions built in parallel: the keys in a Bloom filter of fixed
//!    size (512 KiB; the more qualifying keys, the more rows pass it) and, per partition, in a table from key to
//!    branch code (`common::key_tags`);
//! 4. the lineitem pass (`plan`, `scan`, parallel over row ranges): per 64-row word a branch-free probe of
//!    `l_partkey` in the filter or the dense bitmap, then for the candidates the branch code from the map, the
//!    quantity windows, ship instruction and mode (in the order `gather` chooses), and the volume
//!    `l_extendedprice * (1 - l_discount)` summed exactly with a saturating absolute mass;
//! 5. the outcome: `Capacity` when the volume mass leaves `i128`; NULL without a qualifying row; else the sum at
//!    scale 4.
//!
//! Proof: the tables are the stored arrays (`tables`); the statement's tree is cut into named parts (`ast`); on the
//! joined rows the WHERE condition is a two-valued function or the error of `$k + 10` (`joined`); the kept rows'
//! sums are the per-lineitem totals `line::tot` since the part key is a primary key (`common::sum_pick`); the
//! aggregate (`agg`) and the body (`body`) are stated from these totals; `outcome` states the fixed claim for each
//! outcome over every bound database. The executable passes prove their results against `line::tot` row range by
//! row range.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::gendb_entry::{Answer, answer_meets, stores_ready, bound_db};
use crate::gendb_entry::stores::{Stores, StoresView};
use crate::spec::ast::Literal;
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS};
use crate::gendb_entry::runtime::QueryError;
use crate::gendb_params::Params;
use crate::query::param_domain;
use crate::exec::value::EVal;

pub mod common;
pub mod tables;
pub mod line;
pub mod ast;
pub mod joined;
pub mod agg;
pub mod body;
pub mod outcome;
pub mod cols;
pub mod bind;
pub mod parts;
pub mod keymap;
pub mod build;
pub mod scan;
pub mod gather;
pub mod plan;

use tables::*;
use line::*;
use cols::*;
use bind::*;
use parts::*;
use keymap::*;
use build::*;
use scan::*;
use agg::grow;
use outcome::*;

verus! {

/// The partition bits of the key map: 64 partitions at every worker count. The part tasks put each key in its
/// partition's bucket, so a partition's table is built from its own keys only: its inserts stay inside one table of
/// 1/64 of the keys (cache-resident far longer than one table of all keys), and the partitions build in parallel.
pub const PART_BITS: u64 = 6;

/// The dense key map's bound on its key range (`2^27` keys: 128 MiB of codes).
pub const DENSE_KEYS: u64 = 0x800_0000;

/// The dense key map's bound on its key range per qualifying key (16 code bytes and 2 bits per key, against the
/// hashed map's 32 table bytes per key and a filter).
pub const DENSE_PER_KEY: u64 = 16;

/// Without a key with a branch bit no lineitem row qualifies.
proof fn lemma_no_keys(sv: StoresView, ps: Seq<Literal>)
    requires model_ok(sv), forall|x: i64| !#[trigger] keymap::qkey(sv, ps, x),
    ensures tot(sv, ps, 0, n_l(sv) as int) == tot_zero(),
{
    assert forall|l: int| 0 <= l < n_l(sv) implies !#[trigger] qual(sv, ps, l) by {
        scan::lemma_kbit_part(sv, ps, 0, l);
        scan::lemma_kbit_part(sv, ps, 1, l);
        scan::lemma_kbit_part(sv, ps, 2, l);
        scan::lemma_qual_lb(sv, ps, l);
        assert(!keymap::qkey(sv, ps, l_pkey(sv)[l]));
    }
    scan::lemma_tot_none(sv, ps, 0, n_l(sv) as int);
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
    }
    let lc = read_line(stores, Ghost(sv));
    let pc = read_part(stores, Ghost(sv));
    // the parameters, or the error of `$k + 10` on a non-empty product
    let x = match make_bind(params) {
        Some(x) => x,
        None => {
            if lc.nl == 0 || pc.np == 0 {
                let rows = single_row(EVal::Null);
                proof { lemma_meets_empty(sv, ps, rows); }
                return Ok(Answer::Rows(rows));
            }
            proof { lemma_meets_err(sv, ps); }
            return Ok(Answer::SqlError(SqlError::NumericValueOutOfRange));
        },
    };
    // the part pass and the key map
    let lp = PART_BITS;
    let (outs, nt) = match part_pass(pc, x, workers, lp, dispatch, Ghost(sv), Ghost(ps)) {
        Ok(b) => b,
        Err(e) => { return Err(QueryError::WorkerFailed(e)); },
    };
    proof { lemma_lists(outs@, nt as int, lp, sv, ps); }
    let nk = listed_count(&outs, Ghost(lp), Ghost(sv), Ghost(ps));
    if nk == 0 {
        // no part satisfies a branch: no lineitem row qualifies
        proof {
            lemma_lists_empty(outs@, lp, sv, ps);
            lemma_no_keys(sv, ps);
        }
        let rows = single_row(EVal::Null);
        proof {
            assert(seq![EVal::Null@] == grow(tot(sv, ps, 0, n_l(sv) as int)));
            lemma_meets_row(sv, ps, rows);
        }
        return Ok(Answer::Rows(rows));
    }
    // the qualifying keys' range: a dense map when it holds few keys per qualifying key, else the hashed map
    let (kmin, kmax) = key_bounds(&outs, Ghost(lp), Ghost(sv), Ghost(ps));
    let span = kmax as i128 - kmin as i128;
    let dense = 0 <= span && span < DENSE_KEYS as i128 && span < DENSE_PER_KEY as i128 * nk as i128;
    let (km, lists) = if dense {
        match build_dense(outs, lp, kmin, kmax, workers, dispatch, Ghost(sv), Ghost(ps)) {
            Ok(k) => k,
            Err(e) => { return Err(QueryError::WorkerFailed(e)); },
        }
    } else {
        match build_keymap(outs, lp, dispatch, Ghost(sv), Ghost(ps)) {
            Ok(k) => k,
            Err(e) => { return Err(QueryError::WorkerFailed(e)); },
        }
    };
    // the lineitem pass
    let sc = ScanCols { line: lc };
    let acc = match plan::line_pass(sc, x, Arc::new(km), lists, workers, dispatch, Ghost(sv), Ghost(ps)) {
        Ok(a) => a,
        Err(e) => { return Err(QueryError::WorkerFailed(e)); },
    };
    let ghost t = tot(sv, ps, 0, n_l(sv) as int);
    // the volume mass leaves i128
    if acc.mass == MASS_CAP {
        proof { lemma_meets_capacity(sv, ps); }
        return Ok(Answer::Capacity);
    }
    let v = if acc.cnt == 0 { EVal::Null } else { EVal::Num { coeff: acc.s_all, scale: 4 } };
    let rows = single_row(v);
    proof {
        assert(seq![v@] == grow(t));
        lemma_meets_row(sv, ps, rows);
    }
    Ok(Answer::Rows(rows))
}

} // verus!
