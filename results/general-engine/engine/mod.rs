//! The general engine: every supported statement over the stored tables. The fast path (`query_evaluator::eval_q`) evaluates
//! the statement body bottom-up (FROM blocks as tuple lists over base tables read in place, hash joins, hash
//! grouping) into rows proved bag-equal to SQLSpec's outcome, and `order_by_limit::finish` sorts and slices them. When the
//! fast path does not handle a statement (it returns `None`), the verified interpreter answers it over the
//! materialized database, as in version 0. Correctness for every bound database follows because the stored tables
//! determine the database (`base_tables::lemma_bound_unique`).
pub mod workload;
pub mod support;
pub mod values;
pub mod execution;
pub mod planning;
pub mod storage_access;
pub mod relations;
pub mod expressions;
pub mod filters;
pub mod joins;
pub mod aggregation;
pub mod subqueries;

use vstd::prelude::*;
use crate::gendb_entry::{answer_meets, bound_db, outcome_ok, stores_ready, supported, Answer};
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS};
use crate::gendb_entry::runtime::QueryError;
use crate::gendb_entry::stores::Stores;
use crate::exec::ast::{view_ordered, EOrderedQuery};
use crate::spec::value::Database;
use crate::agent::values::sql_values::SVal;
use crate::agent::storage_access::base_tables::open_tables;
use crate::agent::execution::query_evaluator::{eval_q, FUEL};
use crate::agent::execution::order_by_limit::finish;
use crate::agent::execution::interpreter_fallback::interpret;

verus! {

pub fn engine(stores: &mut Stores, q: &EOrderedQuery, workers: usize, dispatch: &mut Dispatch) -> (r: Result<Answer, QueryError>)
    requires
        stores_ready(old(stores)@),
        supported(view_ordered(*q)),
        1 <= workers <= MAX_WORKERS,
    ensures
        answer_meets(old(stores)@, view_ordered(*q), r),
{
    let ghost sv = stores@;
    let ghost db = choose|db: Database| bound_db(sv, db);
    let tabs = open_tables(stores, Ghost(db));
    // ORDER BY .. LIMIT over the columns of a GROUP BY: the first groups' rows alone built
    match crate::agent::execution::top_k_groups::eval_top(q, &tabs, workers, dispatch, Ghost(db)) {
        Some(ans) => {
            let r: Result<Answer, QueryError> = Ok(ans);
            proof {
                assert forall|other: Database| #[trigger] bound_db(sv, other) implies outcome_ok(other, view_ordered(*q), r) by {
                    crate::agent::storage_access::base_tables::lemma_bound_unique(sv, db, other);
                }
            }
            return r;
        },
        None => {},
    }
    let ctx: Vec<SVal> = Vec::new();
    match eval_q(FUEL, &q.body, &ctx, &tabs, workers, dispatch, Ghost(db)) {
        Some(m) => {
            proof {
                assert(crate::agent::values::sql_values::svals_view(ctx@) =~= Seq::<crate::spec::value::Val>::empty());
            }
            let ans = finish(&m, q, Ghost(db));
            let r: Result<Answer, QueryError> = Ok(ans);
            proof {
                assert forall|other: Database| #[trigger] bound_db(sv, other) implies outcome_ok(other, view_ordered(*q), r) by {
                    crate::agent::storage_access::base_tables::lemma_bound_unique(sv, db, other);
                }
            }
            return r;
        },
        None => {},
    }
    let ans = interpret(&tabs, q, Ghost(db));
    let r: Result<Answer, QueryError> = Ok(ans);
    proof {
        assert forall|other: Database| #[trigger] bound_db(sv, other) implies outcome_ok(other, view_ordered(*q), r) by {
            crate::agent::storage_access::base_tables::lemma_bound_unique(sv, db, other);
        }
    }
    r
}

} // verus!
