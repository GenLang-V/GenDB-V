//! HAVING recognised as one aggregate compared with a constant (`having_cmp`), the aggregate a select column
//! names (`agg_column`), and the one value of a one-row relation (`scalar_of`).
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::scalar::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::exec::ast::*;
use crate::agent::values::sql_values::{SVal, svals_ok, sval_ok, svals_view, cast_sval, neg_sval};
use crate::agent::expressions::row_evaluation::ev_lit;
use crate::agent::aggregation::dense::dense_group_by::having_view;
use crate::agent::relations::inputs_and_tuples::{MRel, mrel_wf};

verus! {

/// The value of an expression over the context only (context columns, literals, casts, negations): the same after
/// the context on every row.
pub fn const_sval<'a>(e: &'a EExpr, ctx: &Vec<SVal<'a>>, Ghost(db): Ghost<Database>) -> (r: Option<SVal<'a>>)
    requires svals_ok(ctx@),
    ensures
        r matches Some(v) ==> sval_ok(v) && forall|row: Row|
            #[trigger] eval_expr(db, svals_view(ctx@) + row, view_expr(*e)) == Ok::<Val, SqlError>(v@),
    decreases e,
{
    match e {
        EExpr::Col(i) => {
            if *i >= ctx.len() {
                return None;
            }
            let v = ctx[*i];
            proof {
                assert(sval_ok(ctx@[*i as int]));
                assert forall|row: Row| #[trigger] eval_expr(db, svals_view(ctx@) + row, view_expr(*e)) == Ok::<Val, SqlError>(v@) by {
                    assert((svals_view(ctx@) + row)[*i as int] == svals_view(ctx@)[*i as int]);
                }
            }
            Some(v)
        },
        EExpr::Lit(l) => {
            let v = ev_lit(l)?;
            Some(v)
        },
        EExpr::Cast { cast, arg } => {
            let v = const_sval(arg, ctx, Ghost(db))?;
            let w = cast_sval(*cast, v)?;
            proof {
                assert forall|row: Row| #[trigger] eval_expr(db, svals_view(ctx@) + row, view_expr(*e)) == Ok::<Val, SqlError>(w@) by {
                    assert(eval_expr(db, svals_view(ctx@) + row, view_expr(**arg)) == Ok::<Val, SqlError>(v@));
                }
            }
            Some(w)
        },
        EExpr::Neg { kind, arg } => {
            let v = const_sval(arg, ctx, Ghost(db))?;
            let w = neg_sval(*kind, v)?;
            proof {
                assert forall|row: Row| #[trigger] eval_expr(db, svals_view(ctx@) + row, view_expr(*e)) == Ok::<Val, SqlError>(w@) by {
                    assert(eval_expr(db, svals_view(ctx@) + row, view_expr(**arg)) == Ok::<Val, SqlError>(v@));
                }
            }
            Some(w)
        },
        _ => None,
    }
}

/// `Some(j)` when `e` is the column of aggregate `j` of a group row after a context of length `cl` (`nk` keys,
/// `na` aggregates).
pub fn agg_column(e: &EExpr, cl: usize, nk: usize, na: usize) -> (r: Option<usize>)
    ensures r matches Some(j) ==> j < na && view_expr(*e) == Expr::Col((cl + nk + j) as nat),
{
    match e {
        EExpr::Col(i) => {
            if *i >= cl && *i - cl >= nk && *i - cl - nk < na {
                Some(*i - cl - nk)
            } else {
                None
            }
        },
        _ => None,
    }
}

pub proof fn lemma_having_cmp<'c>(db: Database, c: Row, pred: Pred, k: nat, other: Expr, nk: int, w: int,
    h: crate::agent::aggregation::dense::dense_group_by::HavingCmp<'c>)
    requires
        pred == (if h.flip { Pred::Cmp { op: h.op, a: other, b: Expr::Col(k) } } else { Pred::Cmp { op: h.op, a: Expr::Col(k), b: other } }),
        k == c.len() + nk + h.j,
        0 <= nk,
        nk + h.j < w,
        forall|r: Row| #[trigger] eval_expr(db, c + r, other) == Ok::<Val, SqlError>(h.c@),
    ensures
        having_view(db, c, pred, nk, w, h),
{
    assert forall|r: Row| r.len() == w implies #[trigger] eval_pred(db, c + r, pred) == crate::agent::aggregation::dense::dense_group_by::hv_truth(h, r[nk + h.j]) by {
        assert(eval_expr(db, c + r, other) == Ok::<Val, SqlError>(h.c@));
        assert((c + r)[k as int] == r[nk + h.j]);
        assert(eval_expr(db, c + r, Expr::Col(k)) == Ok::<Val, SqlError>(r[nk + h.j]));
    }
}

/// The HAVING comparison `agg op c` / `c op agg` of a condition (`None`: another condition).
pub fn having_cmp<'a>(pred: &'a EPred, ctx: &Vec<SVal<'a>>, nk: usize, na: usize, Ghost(db): Ghost<Database>)
    -> (r: Option<crate::agent::aggregation::dense::dense_group_by::HavingCmp<'a>>)
    requires svals_ok(ctx@),
    ensures
        r matches Some(h) ==> h.j < na && having_view(db, svals_view(ctx@), view_pred(*pred), nk as int, (nk + na) as int, h),
{
    let cl = ctx.len();
    match pred {
        EPred::Cmp { op, a, b } => {
            match agg_column(a, cl, nk, na) {
                Some(j) => {
                    let cv = const_sval(b, ctx, Ghost(db))?;
                    let h = crate::agent::aggregation::dense::dense_group_by::HavingCmp { j, op: *op, c: cv, flip: false };
                    proof {
                        lemma_having_cmp(db, svals_view(ctx@), view_pred(*pred), (cl + nk + j) as nat, view_expr(*b),
                            nk as int, (nk + na) as int, h);
                    }
                    Some(h)
                },
                None => match agg_column(b, cl, nk, na) {
                    Some(j) => {
                        let cv = const_sval(a, ctx, Ghost(db))?;
                        let h = crate::agent::aggregation::dense::dense_group_by::HavingCmp { j, op: *op, c: cv, flip: true };
                        proof {
                            lemma_having_cmp(db, svals_view(ctx@), view_pred(*pred), (cl + nk + j) as nat, view_expr(*a),
                                nk as int, (nk + na) as int, h);
                        }
                        Some(h)
                    },
                    None => None,
                },
            }
        },
        _ => None,
    }
}

/// The value of a scalar subquery from its materialized rows: `None` when it has more than one row.
pub fn scalar_of<'a>(m: &MRel<'a>) -> (r: Option<SVal<'a>>)
    requires mrel_wf(m),
    ensures
        r matches Some(c) ==> sval_ok(c) && (m.len == 0 && c is Null || m.len == 1 && m.width >= 1 && c == m.cols@[0]@[0]),
{
    if m.len == 0 {
        Some(SVal::Null)
    } else if m.len == 1 && m.width >= 1 {
        proof { assert(m.cols@[0]@.len() == m.len); }
        Some(m.cols[0][0])
    } else {
        None
    }
}

} // verus!
