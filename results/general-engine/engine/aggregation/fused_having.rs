//! HAVING fused into the grouping: `Filter(agg op c, GroupBy(keys, aggs, block))` with `c` a value over the context
//! alone (a literal, a context column, or an uncorrelated scalar subquery, evaluated once in the context followed by
//! NULLs for the group row, `engine_link::locality`) and the grouped input a FROM block of several inputs. The
//! dense groups of `dense_group_by` are tested on their accumulators and only the passing groups' rows are built
//! (`dense_group_by::par_group_having_own`); `None` (the caller then evaluates the node its usual way) when the shape differs
//! or the fast grouping does not apply.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::exec::ast::*;
use crate::agent::values::sql_values::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::expressions::row_evaluation::ev_lit;
use crate::agent::storage_access::base_tables::*;
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS};
use crate::agent::execution::query_evaluator::{eval_q, eval_src};
use crate::agent::aggregation::dense::dense_group_by::{
    HavingCmp, hv_truth, hv_keeps, par_group_having_own, lemma_keep_take, lemma_having_filter, having_view
};
use crate::link::join::keep;
use crate::agent::planning::column_references::{query_avoids, skip_range};
use crate::engine_link::locality::{env_agree, db_agree, col_read_ok, lemma_query_local};
use crate::agent::relations::sources::Src;
use crate::agent::aggregation::having_recognition::{scalar_of, agg_column};

verus! {

pub fn null_padded<'a>(ctx: &Vec<SVal<'a>>, w: usize) -> (r: Vec<SVal<'a>>)
    requires svals_ok(ctx@), ctx@.len() + w < usize::MAX,
    ensures
        r@.len() == ctx@.len() + w,
        svals_ok(r@),
        forall|i: int| 0 <= i < ctx@.len() ==> r@[i] == ctx@[i],
        forall|i: int| ctx@.len() <= i < r@.len() ==> (#[trigger] r@[i]) is Null,
{
    let c = ctx.len();
    let mut r: Vec<SVal<'a>> = Vec::with_capacity(c + w);
    let mut i: usize = 0;
    while i < c
        invariant
            c == ctx@.len(),
            i <= c,
            r@.len() == i,
            forall|j: int| 0 <= j < i ==> r@[j] == ctx@[j],
        decreases c - i,
    {
        r.push(ctx[i]);
        i = i + 1;
    }
    let mut k: usize = 0;
    while k < w
        invariant
            c == ctx@.len(),
            k <= w,
            r@.len() == c + k,
            forall|j: int| 0 <= j < c ==> r@[j] == ctx@[j],
            forall|j: int| c <= j < r@.len() ==> (#[trigger] r@[j]) is Null,
        decreases w - k,
    {
        r.push(SVal::Null);
        k = k + 1;
    }
    proof {
        assert forall|j: int| 0 <= j < r@.len() implies sval_ok(#[trigger] r@[j]) by {
            if j < c {
                assert(sval_ok(ctx@[j]));
            }
        }
    }
    r
}

pub open spec fn const_on(db: Database, c: Row, e: Expr, w: int, v: Val) -> bool {
    forall|row: Row| row.len() == w ==> #[trigger] eval_expr(db, c + row, e) == Ok::<Val, SqlError>(v)
}

/// The value of a comparison operand that reads no position of the group row (width `w`): a literal, a context
/// column, or an uncorrelated scalar subquery (evaluated once).
fn hv_operand<'a>(fuel: u64, e: &'a EExpr, ctx: &Vec<SVal<'a>>, w: usize, tabs: &Tables, workers: usize,
    dispatch: &mut Dispatch, Ghost(db): Ghost<Database>) -> (r: Option<SVal<'a>>)
    requires
        1 <= workers <= MAX_WORKERS,
        tables_ok(tabs, db),
        svals_ok(ctx@),
    ensures
        r matches Some(v) ==> sval_ok(v) && const_on(db, svals_view(ctx@), view_expr(*e), w as int, v@),
    decreases fuel, 0nat,
{
    let ghost c = svals_view(ctx@);
    match e {
        EExpr::Lit(l) => {
            let v = ev_lit(l)?;
            Some(v)
        },
        EExpr::Col(i) => {
            if *i >= ctx.len() {
                return None;
            }
            let v = ctx[*i];
            proof {
                assert(sval_ok(ctx@[*i as int]));
                assert forall|row: Row| row.len() == w implies #[trigger] eval_expr(db, c + row, view_expr(*e)) == Ok::<Val, SqlError>(v@) by {
                    assert((c + row)[*i as int] == c[*i as int]);
                }
            }
            Some(v)
        },
        EExpr::Subquery(q) => {
            if fuel == 0 {
                return None;
            }
            let cl = ctx.len();
            if cl >= usize::MAX - w {
                return None;
            }
            if !query_avoids(q, cl, cl + w) {
                return None;
            }
            let ctx2 = null_padded(ctx, w);
            let m = eval_q(fuel - 1, q, &ctx2, tabs, workers, dispatch, Ghost(db))?;
            let v = scalar_of(&m)?;
            proof {
                let c2 = svals_view(ctx2@);
                let rd = skip_range(cl as nat, (cl + w) as nat);
                assert forall|row: Row| row.len() == w implies #[trigger] eval_expr(db, c + row, view_expr(*e)) == Ok::<Val, SqlError>(v@) by {
                    let x = c + row;
                    assert forall|i: int| 0 <= i < x.len() && col_read_ok(i as nat, rd) implies #[trigger] x[i] == c2[i] by {
                        assert(i < cl);
                        assert(x[i] == c[i]);
                    }
                    assert(env_agree(x, c2, rd));
                    assert(db_agree(db, db, rd));
                    lemma_query_local(db, db, x, c2, view_query(**q), rd);
                    let rows = eval_query(db, x, view_query(**q))->Ok_0;
                    let mrows = mrel_rows(&m);
                    rows.to_multiset_ensures();
                    mrows.to_multiset_ensures();
                    assert(rows.len() == m.len);
                    if m.len == 1 {
                        let j = crate::engine_link::bag::lemma_bag_contains(rows, mrows, 0);
                        assert(j == 0);
                        assert(mrows[0] == mrel_row(&m, 0));
                        assert(rows[0][0] == m.cols@[0]@[0]@);
                    }
                }
            }
            Some(v)
        },
        _ => None,
    }
}

/// The comparison `agg op c` (`c op agg` when flipped) of aggregate column `nk + h.j` with an operand constant on
/// the group rows is `hv_truth(h, _)` of the aggregate value (apart from `having_of`, which only calls it).
proof fn lemma_having_cmp<'a>(db: Database, c: Seq<Val>, op: crate::spec::scalar::CmpOp, a: Expr, b: Expr, other: Expr,
    cl: int, nk: int, w: int, h: HavingCmp<'a>)
    requires
        c.len() == cl,
        0 <= nk,
        0 <= h.j,
        nk + h.j < w,
        h.op == op,
        if h.flip { b == Expr::Col((cl + nk + h.j) as nat) && other == a }
        else { a == Expr::Col((cl + nk + h.j) as nat) && other == b },
        const_on(db, c, other, w, h.c@),
    ensures
        forall|r: Row| r.len() == w ==> #[trigger] eval_pred(db, c + r, Pred::Cmp { op, a, b }) == hv_truth(h, r[nk + h.j]),
{
    let j = h.j as int;
    assert forall|r: Row| r.len() == w implies #[trigger] eval_pred(db, c + r, Pred::Cmp { op, a, b })
        == hv_truth(h, r[nk + h.j]) by {
        assert(eval_expr(db, c + r, other) == Ok::<Val, SqlError>(h.c@));
        assert((c + r)[(cl + nk + j) as int] == r[nk + j]);
        assert(eval_expr(db, c + r, Expr::Col((cl + nk + j) as nat)) == Ok::<Val, SqlError>(r[nk + j]));
    }
}

/// The HAVING condition `agg op c` / `c op agg` of a group row as a comparison with a value (`None`: another
/// condition).
pub fn having_of<'a>(fuel: u64, pred: &'a EPred, ctx: &Vec<SVal<'a>>, nk: usize, na: usize, tabs: &Tables, workers: usize,
    dispatch: &mut Dispatch, Ghost(db): Ghost<Database>) -> (r: Option<HavingCmp<'a>>)
    requires
        1 <= workers <= MAX_WORKERS,
        tables_ok(tabs, db),
        svals_ok(ctx@),
        nk + na < usize::MAX,
    ensures
        r matches Some(h) ==> h.j < na && having_view(db, svals_view(ctx@), view_pred(*pred), nk as int, (nk + na) as int, h),
    decreases fuel, 1nat,
{
    hide(crate::agent::storage_access::base_tables::tcol_wf);
    hide(crate::agent::storage_access::base_tables::tcol_value);
    let ghost c = svals_view(ctx@);
    let cl = ctx.len();
    let w = nk + na;
    match pred {
        EPred::Cmp { op, a, b } => {
            let (j, other, flip) = match agg_column(a, cl, nk, na) {
                Some(j) => (j, b, false),
                None => match agg_column(b, cl, nk, na) {
                    Some(j) => (j, a, true),
                    None => { return None; },
                },
            };
            let cv = hv_operand(fuel, other, ctx, w, tabs, workers, dispatch, Ghost(db))?;
            let h = HavingCmp { j, op: *op, c: cv, flip };
            proof {
                lemma_having_cmp(db, c, *op, view_expr(*a), view_expr(*b), view_expr(*other), cl as int, nk as int,
                    w as int, h);
            }
            Some(h)
        },
        _ => None,
    }
}

/// `Filter(agg op c, GroupBy(keys, aggs, block))` with the comparison decided on the dense groups and only the
/// passing groups' rows built (`None`: another shape, or a case the fused path does not handle).
#[verifier::spinoff_prover]
pub fn having_group<'a>(fuel: u64, q: &'a EQuery, ctx: &Vec<SVal<'a>>, tabs: &Tables, workers: usize,
    dispatch: &mut Dispatch, Ghost(db): Ghost<Database>) -> (r: Option<MRel<'a>>)
    requires
        1 <= workers <= MAX_WORKERS,
        tables_ok(tabs, db),
        svals_ok(ctx@),
    ensures
        r matches Some(m) ==> mrel_wf(&m) && bag_ok(db, svals_view(ctx@), view_query(*q), mrel_rows(&m))
            && m.width == query_arity(db.schema, view_query(*q)),
    decreases fuel, 2nat,
{
    if fuel == 0 {
        return None;
    }
    let (pred, gq): (&'a EPred, &'a EQuery) = match q {
        EQuery::Filter { pred, input } => (pred, &**input),
        _ => { return None; },
    };
    let (keys, aggs, gin): (&'a Vec<EExpr>, &'a Vec<EAgg>, &'a EQuery) = match gq {
        EQuery::GroupBy { keys, aggs, input } => (keys, aggs, &**input),
        _ => { return None; },
    };
    // the grouped input: a FROM block of several inputs (a single table goes to its fused scan)
    let blk = match gin {
        EQuery::Product { .. } => true,
        EQuery::Filter { input: fi, .. } => match &**fi {
            EQuery::Product { .. } => true,
            _ => false,
        },
        _ => false,
    };
    if !blk && !crate::agent::joins::join_chain_flattening::chain_shape(gin) {
        return None;
    }
    let nk = keys.len();
    let na = aggs.len();
    if nk >= 0x1000 || na >= 0x1000 {
        return None;
    }
    // a subquery grouping the same block again: the block evaluated once (having_subquery_reuse)
    match crate::agent::aggregation::having_subquery_reuse::having_reuse_group(fuel - 1, pred, keys, aggs, gin, ctx, tabs, workers, dispatch, Ghost(db)) {
        Some(m) => {
            proof {
                crate::exec::ast::lemma_view_exprs_index(keys@);
                crate::exec::ast::lemma_view_aggs_index(aggs@);
                assert(view_query(*gq) == Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@),
                    input: Box::new(view_query(*gin)) });
                assert(view_query(*q) == Query::Filter { pred: view_pred(*pred), input: Box::new(view_query(*gq)) });
                assert(query_arity(db.schema, view_query(*gq)) == keys@.len() + aggs@.len());
            }
            return Some(m);
        },
        None => {},
    }
    let h = having_of(fuel - 1, pred, ctx, nk, na, tabs, workers, dispatch, Ghost(db))?;
    let s = eval_src(fuel - 1, gin, ctx, tabs, workers, dispatch, Ghost(db))?;
    let Src { inputs, posmap, rs } = s;
    let env = Env { ctx, tabs, inputs: &inputs, posmap: &posmap };
    match par_group_having_own(&env, rs, keys, aggs, &h, workers, dispatch, Ghost(db), Ghost(view_query(*gin)),
        Ghost(view_pred(*pred))) {
        Ok(m) => {
            proof {
                crate::exec::ast::lemma_view_exprs_index(keys@);
                crate::exec::ast::lemma_view_aggs_index(aggs@);
                assert(view_query(*gq) == Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@),
                    input: Box::new(view_query(*gin)) });
                assert(view_query(*q) == Query::Filter { pred: view_pred(*pred), input: Box::new(view_query(*gq)) });
                assert(query_arity(db.schema, view_query(*gq)) == keys@.len() + aggs@.len());
                assert(mrel_wf(&m));
                assert(bag_ok(db, svals_view(ctx@), view_query(*q), mrel_rows(&m)));
                assert(m.width == query_arity(db.schema, view_query(*q)));
            }
            Some(m)
        },
        Err((rs2, retry)) => {
            // the general grouping (the parallel dense one only when it may still apply), then the comparison on
            // each group row
            let ghost iq = view_query(*gin);
            let first = if retry {
                crate::agent::aggregation::dense::dense_group_by::par_group_by_own(&env, rs2, keys, aggs, workers, dispatch, Ghost(db), Ghost(iq))
            } else {
                Err(rs2)
            };
            let m = match first {
                Ok(m) => m,
                Err(rs3) => match crate::agent::aggregation::aggregation_routing::dgroup_block(&env, &rs3, Some(keys), aggs, workers, dispatch,
                    Ghost(db), Ghost(iq)) {
                    Some(m) => m,
                    None => crate::agent::aggregation::general_group_by::eval_group_by(&env, &rs3, keys, aggs, Ghost(db), Ghost(iq))?,
                },
            };
            if m.width != nk + na {
                return None;
            }
            proof {
                crate::exec::ast::lemma_view_exprs_index(keys@);
                crate::exec::ast::lemma_view_aggs_index(aggs@);
                assert(view_query(*gq) == Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@),
                    input: Box::new(view_query(*gin)) });
                assert(view_query(*q) == Query::Filter { pred: view_pred(*pred), input: Box::new(view_query(*gq)) });
                assert(query_arity(db.schema, view_query(*gq)) == keys@.len() + aggs@.len());
            }
            let r = filter_rel(m, &h, nk, Ghost(db), Ghost(svals_view(ctx@)), Ghost(view_pred(*pred)), Ghost(view_query(*gq)));
            proof {
                match &r {
                    Some(o) => {
                        assert(mrel_wf(o));
                        assert(bag_ok(db, svals_view(ctx@), view_query(*q), mrel_rows(o)));
                        assert(o.width == query_arity(db.schema, view_query(*q)));
                    },
                    None => {},
                }
            }
            r
        },
    }
}

/// The rows of `m` (group rows, `nk` keys first) passing the comparison `h`, in order (`None`: an error of the
/// comparison).
#[verifier::spinoff_prover]
pub fn filter_rel<'a, 'c>(m: MRel<'a>, h: &HavingCmp<'c>, nk: usize, Ghost(db): Ghost<Database>, Ghost(c): Ghost<Row>,
    Ghost(pred): Ghost<Pred>, Ghost(gq): Ghost<Query>) -> (r: Option<MRel<'a>>)
    requires
        mrel_wf(&m),
        bag_ok(db, c, gq, mrel_rows(&m)),
        nk + h.j < m.width,
        having_view(db, c, pred, nk as int, m.width as int, *h),
    ensures
        r matches Some(o) ==> mrel_wf(&o) && o.width == m.width
            && bag_ok(db, c, Query::Filter { pred, input: Box::new(gq) }, mrel_rows(&o)),
{
    let ghost g = mrel_rows(&m);
    let ghost fp = hv_keeps(*h, nk as int);
    let n = m.len;
    let w = m.width;
    let hc = nk + h.j;
    let col = &m.cols[hc];
    proof {
        assert(col@.len() == n);
        assert(keep(g.take(0), fp) =~= Seq::<Row>::empty());
    }
    let mut sel: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            mrel_wf(&m),
            g == mrel_rows(&m),
            fp == hv_keeps(*h, nk as int),
            n == m.len,
            w == m.width,
            hc == nk + h.j,
            hc < w,
            col == &m.cols@[hc as int],
            i <= n,
            forall|i2: int| 0 <= i2 < i ==> hv_truth(*h, (#[trigger] g[i2])[nk + h.j]) is Ok,
            forall|t: int| 0 <= t < sel@.len() ==> (#[trigger] sel@[t] as int) < i,
            sel@.len() <= i,
            keep(g.take(i as int), fp) == Seq::new(sel@.len(), |t: int| g[sel@[t] as int]),
        decreases n - i,
    {
        let v = col[i];
        let t = if h.flip { cmp_truth_sval(h.op, h.c, v) } else { cmp_truth_sval(h.op, v, h.c) };
        let pass = match t {
            Ok(Truth::True) => true,
            Ok(_) => false,
            Err(_) => { return None; },
        };
        proof {
            assert(g[i as int] == mrel_row(&m, i as int));
            assert(g[i as int][nk + h.j] == v@);
            assert(fp(g[i as int]) == pass);
            lemma_keep_take(g, fp, i as int);
        }
        if pass {
            sel.push(i);
            proof {
                assert(keep(g.take(i + 1), fp) =~= Seq::new(sel@.len(), |t: int| g[sel@[t] as int]));
            }
        }
        i = i + 1;
    }
    let k = sel.len();
    let mut cols: Vec<Vec<SVal<'a>>> = Vec::with_capacity(w);
    let mut q: usize = 0;
    while q < w
        invariant
            mrel_wf(&m),
            n == m.len,
            w == m.width,
            k == sel@.len(),
            forall|t: int| 0 <= t < k ==> (#[trigger] sel@[t] as int) < n,
            q <= w,
            cols@.len() == q,
            forall|q2: int| 0 <= q2 < q ==> (#[trigger] cols@[q2])@.len() == k,
            forall|q2: int, t: int| 0 <= q2 < q && 0 <= t < k ==> (#[trigger] cols@[q2]@[t]) == m.cols@[q2]@[sel@[t] as int],
        decreases w - q,
    {
        let src = &m.cols[q];
        proof {
            assert(src@.len() == n);
        }
        let mut out: Vec<SVal<'a>> = Vec::with_capacity(k);
        let mut t: usize = 0;
        while t < k
            invariant
                k == sel@.len(),
                forall|t2: int| 0 <= t2 < k ==> (#[trigger] sel@[t2] as int) < n,
                src@.len() == n,
                t <= k,
                out@.len() == t,
                forall|t2: int| 0 <= t2 < t ==> (#[trigger] out@[t2]) == src@[sel@[t2] as int],
            decreases k - t,
        {
            out.push(src[sel[t]]);
            t = t + 1;
        }
        let ghost c0 = cols@;
        cols.push(out);
        proof {
            assert forall|q2: int| 0 <= q2 < q + 1 implies (#[trigger] cols@[q2])@.len() == k by {
                if q2 < q {
                    assert(cols@[q2] == c0[q2]);
                }
            }
            assert forall|q2: int, t2: int| 0 <= q2 < q + 1 && 0 <= t2 < k implies
                (#[trigger] cols@[q2]@[t2]) == m.cols@[q2]@[sel@[t2] as int] by {
                if q2 < q {
                    assert(cols@[q2] == c0[q2]);
                }
            }
        }
        q = q + 1;
    }
    let o = MRel { width: w, len: k, cols };
    proof {
        assert(k <= n);
        assert forall|q2: int, t: int| 0 <= q2 < o.width && 0 <= t < o.len implies sval_ok(#[trigger] o.cols@[q2]@[t]) by {
            assert(o.cols@[q2]@[t] == m.cols@[q2]@[sel@[t] as int]);
        }
        assert(mrel_wf(&o));
        assert(g.take(n as int) =~= g);
        assert forall|i2: int| 0 <= i2 < g.len() implies (#[trigger] g[i2]).len() == w && hv_truth(*h, g[i2][nk + h.j]) is Ok by {}
        lemma_having_filter(db, c, gq, pred, g, nk as int, w as int, *h);
        let kept = Seq::new(sel@.len(), |t: int| g[sel@[t] as int]);
        assert forall|t: int| 0 <= t < k implies #[trigger] mrel_rows(&o)[t] == kept[t] by {
            assert(mrel_rows(&o)[t] =~= mrel_row(&m, sel@[t] as int));
        }
        assert(mrel_rows(&o) =~= kept);
    }
    Some(o)
}

} // verus!
