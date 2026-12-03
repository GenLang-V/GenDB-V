//! GROUP BY on key columns (positions of the source rows) over a tuple list, for decorrelated subqueries whose
//! grouping keys are the correlation columns.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::exec::ast::*;
use crate::agent::values::sql_values::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS};

verus! {

pub open spec fn key_cols(ks: Seq<usize>) -> Seq<Expr> {
    ks.map_values(|k: usize| Expr::Col(k as nat))
}

/// `GROUP BY Col(keys[0]), ..` with `aggs` over the rows of the tuple list (positions are environment positions:
/// the context's length plus the column of the source row).
pub fn eval_group_by_cols<'a, 'b>(env: &Env<'a, 'b>, rs: &RowSet, keys: &Vec<usize>, aggs: &'a Vec<EAgg>,
    workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>, Ghost(input): Ghost<Query>) -> (r: Option<MRel<'a>>)
    requires
        1 <= workers <= MAX_WORKERS,
        env_ok(env, db),
        rowset_wf(db, env.inputs@, rs),
        bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, rs)),
    ensures
        r matches Some(m) ==> mrel_wf(&m) && m.width == keys@.len() + aggs@.len()
            && bag_ok(db, svals_view(env.ctx@), Query::GroupBy { keys: key_cols(keys@), aggs: view_aggs(aggs@), input: Box::new(input) }, mrel_rows(&m)),
{
    // Small-domain keys: the parallel dense grouping; otherwise the hash grouping.
    let ke = col_exprs(keys);
    match crate::agent::aggregation::dense::dense_group_by::par_group_by(env, rs, &ke, aggs, workers, dispatch, Ghost(db), Ghost(input)) {
        Some(m) => {
            proof {
                assert(view_exprs(ke@) == key_cols(keys@));
            }
            return Some(m);
        },
        None => {},
    }
    let gk = crate::agent::aggregation::general_group_by::GKeys::Cols(keys);
    crate::agent::aggregation::general_group_by::eval_group_by_gen(env, rs, &gk, aggs, Ghost(db), Ghost(input))
}

fn col_exprs(ks: &Vec<usize>) -> (r: Vec<EExpr>)
    ensures view_exprs(r@) == key_cols(ks@), r@.len() == ks@.len(),
{
    let n = ks.len();
    let mut r: Vec<EExpr> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            n == ks@.len(),
            i <= n,
            r@.len() == i,
            forall|j: int| 0 <= j < i ==> #[trigger] view_expr(r@[j]) == Expr::Col(ks@[j] as nat),
        decreases n - i,
    {
        r.push(EExpr::Col(ks[i]));
        i = i + 1;
    }
    proof {
        crate::exec::ast::lemma_view_exprs_index(r@);
        assert(view_exprs(r@) =~= key_cols(ks@));
    }
    r
}

} // verus!
