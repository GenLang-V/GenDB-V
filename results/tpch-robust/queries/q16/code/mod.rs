//! TPC-H Q16 (parts/supplier relationship) over the flat storages `flat_part`, `flat_partsupp`, `flat_supplier`.
//!
//! The statement's meaning is assembled and evaluated in the `sem_*` modules (`sem_result::lemma_answer_rows` and
//! the error lemmas are the final theorems). Execution: a `$2` that ends in a dangling escape is first checked for
//! the first part row whose type fails (`typecheck`). Then the general path (`general`) answers, with no assumption
//! on row order, key density or value ranges: the supplier pass finds the excluded supplier keys (`supp`), the
//! parallel part pass (`parts`) uses sampled dictionaries completed with the values they miss (`dicts`, `misses`),
//! then a join by part key (`pindex`, `join`), the parallel distinct-count pass (`counts`) and the sorted columns
//! (`output`); `sem_link` relates its counts to the statement's groups. Only for an input beyond the general
//! path's limits the serial, quadratic path (`fallback`, whose header lists them) answers.
pub mod model;
pub mod sem_ast;
pub mod common;
pub mod sem_sub;
pub mod sem_row;
pub mod sem_body;
pub mod sem_result;
pub mod cols;
pub mod supp;
pub mod parts;
pub mod counts;
pub mod output;
pub mod prep;
pub mod fallback;
pub mod keyrange;
pub mod pindex;
pub mod join;
pub mod dicts;
pub mod misses;
pub mod sem_link;
pub mod gids;
pub mod general;
pub mod typecheck;

use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::order::sorted_by;
use crate::exec::relational::schema::view_rows;
use crate::gendb_entry::{Answer, answer_meets, stores_ready, bound_db};
use crate::gendb_entry::stores::{Stores, StoresView};
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS};
use crate::gendb_entry::runtime::QueryError;
use crate::gendb_params::Params;
use crate::query::param_domain;
use crate::stores::flat_part::interface as pi;
use crate::stores::flat_partsupp::interface as psi;
use crate::stores::flat_supplier::interface as si;
use crate::agent::model::*;
use crate::agent::sem_ast::order_keys;
use crate::agent::sem_row::*;
use crate::agent::sem_result::*;
use crate::agent::sem_sub::like_res;
use crate::agent::cols::read_cols;
use crate::agent::supp::supp_pass;
use crate::agent::prep::size_list;
use crate::agent::general::{FastOut, general_answer, no_dangling_exec, lemma_types_ok};
use crate::agent::typecheck::first_type_err;
use crate::agent::cols::tval;
use crate::agent::fallback::fallback;

verus! {

/// The answer when partsupp or part is empty: no rows.
proof fn lemma_empty(sv: StoresView, ps: Seq<crate::spec::ast::Literal>)
    requires stores_wf(sv), param_domain(ps), ps_n(sv) == 0 || part_n(sv) == 0,
    ensures forall|db: Database| #[trigger] bound_db(sv, db)
        ==> crate::spec::order::ordered_ok(db, crate::query::query_spec_at(ps), Ok::<Relation, SqlError>(Seq::<Row>::empty())),
{
    let out = Seq::<Row>::empty();
    assert forall|k: Row| #[trigger] is_group(sv, ps, k) implies gcount(sv, ps, k) <= crate::spec::limits::int8_max() by {
        let (c, a) = choose|c: int, a: int| 0 <= c < ps_n(sv) && 0 <= a < part_n(sv) && #[trigger] qual(sv, ps, c, a) && krow(sv, a) == k;
    }
    assert forall|r: Row| #[trigger] out.contains(r) <==> exists|k: Row| #[trigger] is_group(sv, ps, k) && r == out_row(sv, ps, k) by {
        if exists|k: Row| #[trigger] is_group(sv, ps, k) && r == out_row(sv, ps, k) {
            let k = choose|k: Row| #[trigger] is_group(sv, ps, k) && r == out_row(sv, ps, k);
            let (c, a) = choose|c: int, a: int| 0 <= c < ps_n(sv) && 0 <= a < part_n(sv) && #[trigger] qual(sv, ps, c, a) && krow(sv, a) == k;
        }
    }
    assert(sorted_by(order_keys(), out));
    lemma_answer_rows(sv, ps, out);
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
    proof {
        let db = choose|db: Database| #[trigger] bound_db(sv, db);
        lemma_tables(sv, db);
        lemma_keys(sv, db);
    }
    let np = stores.flat_part.part_len(pi::P_PARTKEY);
    let nq = stores.flat_partsupp.part_len(psi::PS_PARTKEY);
    proof {
        assert(np == part_n(sv));
        assert(nq == ps_n(sv));
    }
    if np == 0 || nq == 0 {
        let rows: Vec<Vec<crate::exec::value::EVal>> = Vec::new();
        proof {
            lemma_empty(sv, ps);
            assert(view_rows(rows@) =~= Seq::<Row>::empty());
        }
        return Ok(Answer::Rows(rows));
    }
    proof {
        assert(is_supplier(sv, ps_skeys(sv)[0] as int));
        assert(supp_n(sv) >= 1);
    }
    let c = read_cols(stores, Ghost(sv));
    let szl = size_list(params);
    proof { lemma_params(ps); }
    // A pattern with a dangling escape fails on some texts: the first part row whose type fails decides.
    if no_dangling_exec(params.p1) {
        proof { lemma_types_ok(sv, ps); }
    } else {
        match first_type_err(c.ptype, Ghost(c.np as int), params.p1, workers, dispatch) {
            Some((a0, e)) => {
                proof {
                    assert forall|x: int| 0 <= x < a0 implies #[trigger] type_res(sv, ps, x) is Ok by {
                        assert(like_res(tval(c.ptype, x), params.p1@) is Ok);
                    }
                    assert(like_res(tval(c.ptype, a0 as int), params.p1@) is Err);
                    lemma_answer_like_err(sv, ps, a0 as int);
                }
                return Ok(Answer::SqlError(e));
            },
            None => {
                proof {
                    assert forall|x: int| 0 <= x < part_n(sv) implies #[trigger] type_res(sv, ps, x) is Ok by {
                        assert(like_res(tval(c.ptype, x), params.p1@) is Ok);
                    }
                }
            },
        }
    }
    match general_answer(&c, params, &szl, workers, dispatch, Ghost(sv)) {
        FastOut::Done(cols) => return Ok(Answer::Columns(cols)),
        FastOut::Failed(e) => return Err(QueryError::WorkerFailed(e)),
        FastOut::Fallback => {},
    }
    let supp = match supp_pass(&c, Ghost(sv), workers, dispatch) {
        Ok(s) => s,
        Err(e) => return Err(QueryError::WorkerFailed(e)),
    };
    let a = fallback(&c, params, &szl, &supp.ekeys, Ghost(sv));
    Ok(a)
}

} // verus!
