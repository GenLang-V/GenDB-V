//! A HAVING comparison with an uncorrelated scalar subquery that groups the same FROM block again:
//! `Filter(agg op (SELECT .. FROM (SELECT .. FROM block' GROUP BY ..)), GroupBy(keys, aggs, block))` where `block'` is
//! `block` with its column references moved past the group row (positions are absolute: the subquery runs in the
//! context followed by the group row's NULLs, `fused_having`). `eq_query` recognizes `block'` as
//! `engine_link::remap::remap_query(block, id_map(|ctx|), |ctx| + w)`, so by `lemma_query_remap` it has `block`'s
//! rows: the block is evaluated once, its tuple list serves the outer grouping and, read through the shifted
//! environment (the padded context, the same inputs), the subquery's grouping; the subquery's Project / Aggregate
//! layers then run over that grouping's rows (`eval_cached`). The value is the subquery's on every group row as in
//! `fused_having::hv_operand` (`engine_link::locality`).
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::exec::ast::*;
use crate::agent::values::sql_values::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::storage_access::base_tables::*;
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS};
use crate::agent::execution::query_evaluator::eval_src;
use crate::agent::aggregation::dense::dense_group_by::{HavingCmp, hv_truth, having_view};
use crate::agent::planning::column_references::{query_avoids, skip_range};
use crate::agent::planning::implied_predicates::eq_query;
use crate::agent::aggregation::fused_having::{const_on, null_padded};
use crate::engine_link::colmap::id_map;
use crate::engine_link::remap::{remap_query, remap_reads, env_mapped, reads_all, lemma_query_remap, lemma_query_reads_all,
    remap_col, table_ok};
use crate::engine_link::locality::{env_agree, db_agree, col_read_ok, lemma_query_local, query_reads};
use crate::agent::relations::tuple_lists::copy_id_lists;
use crate::agent::relations::sources::{Src, mat_src};
use crate::agent::expressions::projection::project_src;
use crate::agent::aggregation::having_recognition::{scalar_of, agg_column};

verus! {

/// `q` (Project / Aggregate layers over one GROUP BY) evaluated in the padded context `ctx2` (the shifted
/// environment `env2`: `ctx2` and the block's inputs), its GROUP BY's input being the block `gin` remapped, whose
/// rows the tuple list `rs` holds (its id lists shared in `shared`) (`None`: another shape, or a step that fails).
fn eval_cached<'a, 'b>(q: &'a EQuery, gin: &'a EQuery, env2: &Env<'a, 'b>, shared: &Arc<Vec<Vec<u32>>>, n: usize,
    Ghost(rs): Ghost<RowSet>, cl: usize, hi: usize, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>)
    -> (r: Option<MRel<'a>>)
    requires
        1 <= workers <= MAX_WORKERS,
        env_ok(env2, db),
        rowset_wf(db, env2.inputs@, &rs), (**shared)@ == rs.ids@, n == rs.n,
        bag_ok(db, svals_view(env2.ctx@), remap_query(view_query(*gin), id_map(cl as nat), hi as nat),
            src_rows(db, env2.inputs@, &rs)),
    ensures
        r matches Some(m) ==> mrel_wf(&m) && bag_ok(db, svals_view(env2.ctx@), view_query(*q), mrel_rows(&m)),
    decreases q,
{
    let ghost c2 = svals_view(env2.ctx@);
    match q {
        EQuery::GroupBy { keys, aggs, input } => {
            if !eq_query(gin, input, cl, hi) {
                return None;
            }
            let ghost iq = view_query(**input);
            let m = match crate::agent::aggregation::dense::dense_group_by::par_group_by_shared(env2, shared, n, Ghost(rs), keys, aggs, workers, dispatch,
                Ghost(db), Ghost(iq)) {
                Some(m) => m,
                None => {
                    let r2 = copy_rows(shared, n, Ghost(db), Ghost(env2.inputs@), Ghost(rs));
                    match crate::agent::aggregation::aggregation_routing::dgroup_block(env2, &r2, Some(keys), aggs, workers, dispatch, Ghost(db), Ghost(iq)) {
                        Some(m) => m,
                        None => crate::agent::aggregation::general_group_by::eval_group_by(env2, &r2, keys, aggs, Ghost(db), Ghost(iq))?,
                    }
                },
            };
            proof {
                lemma_view_exprs_index(keys@);
                lemma_view_aggs_index(aggs@);
                assert(view_query(*q) == Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@), input: Box::new(iq) });
            }
            Some(m)
        },
        EQuery::Project { exprs, input } => {
            let m = eval_cached(input, gin, env2, shared, n, Ghost(rs), cl, hi, workers, dispatch, Ghost(db))?;
            let s = mat_src(m, Ghost(db), Ghost(c2), Ghost(view_query(**input)));
            let env3 = Env { ctx: env2.ctx, tabs: env2.tabs, inputs: &s.inputs, posmap: &s.posmap };
            let m2 = project_src(&env3, &s.rs, exprs, workers, dispatch, Ghost(db), Ghost(view_query(**input)))?;
            Some(m2)
        },
        EQuery::Aggregate { aggs, input } => {
            let m = eval_cached(input, gin, env2, shared, n, Ghost(rs), cl, hi, workers, dispatch, Ghost(db))?;
            let s = mat_src(m, Ghost(db), Ghost(c2), Ghost(view_query(**input)));
            let env3 = Env { ctx: env2.ctx, tabs: env2.tabs, inputs: &s.inputs, posmap: &s.posmap };
            let m2 = crate::agent::aggregation::general_group_by::eval_aggregate(&env3, &s.rs, aggs, Ghost(db), Ghost(view_query(**input)))?;
            Some(m2)
        },
        _ => None,
    }
}

/// A tuple list of its own over the shared id lists of `rs` (copied), with `rs`'s rows.
fn copy_rows<'a>(shared: &Arc<Vec<Vec<u32>>>, n: usize, Ghost(db): Ghost<Database>, Ghost(inputs): Ghost<Seq<Input<'a>>>,
    Ghost(rs): Ghost<RowSet>) -> (r: RowSet)
    requires rowset_wf(db, inputs, &rs), (**shared)@ == rs.ids@, n == rs.n,
    ensures rowset_wf(db, inputs, &r), src_rows(db, inputs, &r) == src_rows(db, inputs, &rs),
{
    let ids: &Vec<Vec<u32>> = &**shared;
    let r = RowSet { n, ids: copy_id_lists(ids) };
    proof {
        assert forall|q: int| 0 <= q < n implies #[trigger] src_tuple(&r, q) == src_tuple(&rs, q) by {
            assert(src_tuple(&r, q) =~= src_tuple(&rs, q));
        }
        assert forall|k: int| 0 <= k < inputs.len() implies (#[trigger] r.ids@[k])@.len() == r.n by {
            assert(r.ids@[k]@ == rs.ids@[k]@);
        }
        assert(src_rows(db, inputs, &r) =~= src_rows(db, inputs, &rs));
    }
    r
}

/// The subquery's GROUP BY input under its Project / Aggregate layers is the block `gin` remapped (a syntactic
/// pre-check before the block is evaluated).
fn reuses_block(q: &EQuery, gin: &EQuery, cl: usize, hi: usize) -> (r: bool)
    decreases q,
{
    match q {
        EQuery::GroupBy { input, .. } => eq_query(gin, input, cl, hi),
        EQuery::Project { input, .. } => reuses_block(input, gin, cl, hi),
        EQuery::Aggregate { input, .. } => reuses_block(input, gin, cl, hi),
        _ => false,
    }
}

/// The context's rows of the block, read through the padded context: the remapped block has the block's outcome.
proof fn lemma_shift_bag<'a>(db: Database, c: Row, c2: Row, gin: Query, cl: nat, hi: nat, rows: Seq<Row>)
    requires
        c.len() == cl,
        c2.len() == hi,
        cl <= hi,
        forall|i: int| 0 <= i < cl ==> #[trigger] c2[i] == c[i],
        bag_ok(db, c, gin, rows),
    ensures
        bag_ok(db, c2, remap_query(gin, id_map(cl), hi), rows),
{
    let m = id_map(cl);
    let r = remap_reads(m, hi);
    assert forall|i: nat| #[trigger] col_read_ok(i, r) by {
        if i < cl {
            assert(m[i as int] == i);
        }
    }
    assert forall|t: nat| #[trigger] table_ok(t, r) by {}
    assert(reads_all(r));
    lemma_query_reads_all(gin, r);
    assert forall|i: int| 0 <= i < c.len() && col_read_ok(i as nat, r) implies #[trigger] c[i] == c2[remap_col(m, hi, i as nat) as int] by {
        assert(m[i] == i as nat);
    }
    assert(env_mapped(c, c2, m, hi));
    lemma_query_remap(db, c, c2, gin, m, hi);
}

/// The subquery's value (its materialized rows `m`, evaluated in the padded context `c2`) is its value on every
/// group row after the context `c` (it reads no position of the group row).
proof fn lemma_sub_const<'a>(db: Database, c: Row, c2: Row, sq: Query, cl: nat, w: nat, m: &MRel<'a>, v: SVal<'a>)
    requires
        c.len() == cl,
        c2.len() == cl + w,
        forall|i: int| 0 <= i < cl ==> #[trigger] c2[i] == c[i],
        query_reads(sq, skip_range(cl, cl + w)),
        mrel_wf(m),
        bag_ok(db, c2, sq, mrel_rows(m)),
        m.len == 0 && v is Null || m.len == 1 && m.width >= 1 && v == m.cols@[0]@[0],
    ensures
        const_on(db, c, Expr::Subquery(Box::new(sq)), w as int, v@),
{
    hide(eval_query);
    let rd = skip_range(cl, cl + w);
    assert forall|row: Row| row.len() == w implies #[trigger] eval_expr(db, c + row, Expr::Subquery(Box::new(sq))) == Ok::<Val, SqlError>(v@) by {
        let x = c + row;
        assert forall|i: int| 0 <= i < x.len() && col_read_ok(i as nat, rd) implies #[trigger] x[i] == c2[i] by {
            assert(i < cl);
            assert(x[i] == c[i]);
        }
        assert(env_agree(x, c2, rd));
        assert(db_agree(db, db, rd));
        lemma_query_local(db, db, x, c2, sq, rd);
        let rows = eval_query(db, x, sq)->Ok_0;
        let mrows = mrel_rows(m);
        rows.to_multiset_ensures();
        mrows.to_multiset_ensures();
        assert(rows.len() == m.len);
        if m.len == 1 {
            let j2 = crate::engine_link::bag::lemma_bag_contains(rows, mrows, 0);
            assert(j2 == 0);
            assert(mrows[0] == mrel_row(m, 0));
            assert(rows[0][0] == m.cols@[0]@[0]@);
        }
        reveal(eval_query);
    }
}

proof fn lemma_hv<'c>(db: Database, c: Row, pred: Pred, k: nat, other: Expr, nk: int, w: int, h: HavingCmp<'c>)
    requires
        pred == (if h.flip { Pred::Cmp { op: h.op, a: other, b: Expr::Col(k) } } else { Pred::Cmp { op: h.op, a: Expr::Col(k), b: other } }),
        k == c.len() + nk + h.j,
        0 <= nk,
        nk + h.j < w,
        const_on(db, c, other, w, h.c@),
    ensures
        having_view(db, c, pred, nk, w, h),
{
    assert forall|r: Row| r.len() == w implies #[trigger] eval_pred(db, c + r, pred) == hv_truth(h, r[nk + h.j]) by {
        assert(eval_expr(db, c + r, other) == Ok::<Val, SqlError>(h.c@));
        assert((c + r)[k as int] == r[nk + h.j]);
        assert(eval_expr(db, c + r, Expr::Col(k)) == Ok::<Val, SqlError>(r[nk + h.j]));
    }
}

/// The subquery's value from the block's tuple list (shared id lists), through the padded context (`None`:
/// another shape or a failed step).
fn sub_value<'a, 'b>(sq: &'a EQuery, gin: &'a EQuery, env: &Env<'a, 'b>, shared: &Arc<Vec<Vec<u32>>>, n: usize,
    Ghost(rs): Ghost<RowSet>, w: usize, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>)
    -> (r: Option<SVal<'a>>)
    requires
        1 <= workers <= MAX_WORKERS,
        env_ok(env, db),
        rowset_wf(db, env.inputs@, &rs), (**shared)@ == rs.ids@, n == rs.n,
        bag_ok(db, svals_view(env.ctx@), view_query(*gin), src_rows(db, env.inputs@, &rs)),
        env.ctx@.len() + w < usize::MAX,
        query_reads(view_query(*sq), skip_range(env.ctx@.len() as nat, (env.ctx@.len() + w) as nat)),
    ensures
        r matches Some(v) ==> sval_ok(v) && const_on(db, svals_view(env.ctx@), Expr::Subquery(Box::new(view_query(*sq))), w as int, v@),
{
    let ghost c = svals_view(env.ctx@);
    let cl = env.ctx.len();
    let hi = cl + w;
    let ctx2 = null_padded(env.ctx, w);
    let ghost c2 = svals_view(ctx2@);
    proof {
        assert forall|i: int| 0 <= i < cl implies #[trigger] c2[i] == c[i] by {
            assert(ctx2@[i] == env.ctx@[i]);
        }
    }
    let m = {
        let env2 = Env { ctx: &ctx2, tabs: env.tabs, inputs: env.inputs, posmap: env.posmap };
        proof {
            lemma_shift_bag(db, c, c2, view_query(*gin), cl as nat, hi as nat, src_rows(db, env.inputs@, &rs));
        }
        eval_cached(sq, gin, &env2, shared, n, Ghost(rs), cl, hi, workers, dispatch, Ghost(db))?
    };
    let v = scalar_of(&m)?;
    proof {
        lemma_sub_const(db, c, c2, view_query(*sq), cl as nat, w as nat, &m, v);
    }
    Some(v)
}

/// The HAVING comparison with the subquery's value (`None`: another shape, or a failed step).
fn hv_reuse<'a, 'b>(pred: &'a EPred, gin: &'a EQuery, env: &Env<'a, 'b>, shared: &Arc<Vec<Vec<u32>>>,
    n: usize, Ghost(rs): Ghost<RowSet>, nk: usize, na: usize, workers: usize, dispatch: &mut Dispatch,
    Ghost(db): Ghost<Database>) -> (r: Option<HavingCmp<'a>>)
    requires
        1 <= workers <= MAX_WORKERS,
        env_ok(env, db),
        rowset_wf(db, env.inputs@, &rs), (**shared)@ == rs.ids@, n == rs.n,
        bag_ok(db, svals_view(env.ctx@), view_query(*gin), src_rows(db, env.inputs@, &rs)),
        env.ctx@.len() + nk + na < usize::MAX,
    ensures
        r matches Some(h) ==> h.j < na && having_view(db, svals_view(env.ctx@), view_pred(*pred), nk as int, (nk + na) as int, h),
{
    let ghost c = svals_view(env.ctx@);
    let cl = env.ctx.len();
    let w = nk + na;
    let (op, a, b) = match pred {
        EPred::Cmp { op, a, b } => (op, a, b),
        _ => { return None; },
    };
    let (j, other, flip) = match agg_column(a, cl, nk, na) {
        Some(j) => (j, b, false),
        None => match agg_column(b, cl, nk, na) {
            Some(j) => (j, a, true),
            None => { return None; },
        },
    };
    let sq: &'a EQuery = match other {
        EExpr::Subquery(q) => &**q,
        _ => { return None; },
    };
    if !query_avoids(sq, cl, cl + w) {
        return None;
    }
    let v = sub_value(sq, gin, env, shared, n, Ghost(rs), w, workers, dispatch, Ghost(db))?;
    let h = HavingCmp { j, op: *op, c: v, flip };
    proof {
        assert(view_expr(*other) == Expr::Subquery(Box::new(view_query(*sq))));
        lemma_hv(db, c, view_pred(*pred), (cl + nk + j) as nat, view_expr(*other), nk as int, w as int, h);
    }
    Some(h)
}

/// The subquery of a HAVING comparison `agg op (subquery)` (`None`: another condition).
fn having_sub<'a>(pred: &'a EPred, cl: usize, nk: usize, na: usize) -> (r: Option<&'a EQuery>)
{
    match pred {
        EPred::Cmp { op, a, b } => {
            let other = match agg_column(a, cl, nk, na) {
                Some(_) => b,
                None => match agg_column(b, cl, nk, na) {
                    Some(_) => a,
                    None => { return None; },
                },
            };
            match other {
                EExpr::Subquery(q) => Some(&**q),
                _ => None,
            }
        },
        _ => None,
    }
}

pub open spec fn sub_gb_view(q: Query) -> Query
    decreases q,
{
    match q {
        Query::Project { exprs, input } => sub_gb_view(*input),
        Query::Aggregate { aggs, input } => sub_gb_view(*input),
        _ => q,
    }
}

fn sub_gb<'a>(q: &'a EQuery) -> (r: Option<(&'a Vec<EExpr>, &'a Vec<EAgg>, &'a EQuery)>)
    ensures
        r matches Some((keys, aggs, input)) ==> sub_gb_view(view_query(*q))
            == (Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@), input: Box::new(view_query(*input)) }),
    decreases q,
{
    match q {
        EQuery::GroupBy { keys, aggs, input } => {
            proof {
                lemma_view_exprs_index(keys@);
                lemma_view_aggs_index(aggs@);
            }
            Some((keys, aggs, &**input))
        },
        EQuery::Project { input, .. } => sub_gb(input),
        EQuery::Aggregate { input, .. } => sub_gb(input),
        _ => None,
    }
}

/// `eval_cached` with the rows `g` of the subquery's GROUP BY given (`None`: another shape, or a step that fails).
fn ea_cached<'a, 'b>(q: &'a EQuery, env2: &Env<'a, 'b>, g: MRel<'a>, workers: usize, dispatch: &mut Dispatch,
    Ghost(db): Ghost<Database>) -> (r: Option<MRel<'a>>)
    requires
        1 <= workers <= MAX_WORKERS,
        env_ok(env2, db),
        mrel_wf(&g),
        bag_ok(db, svals_view(env2.ctx@), sub_gb_view(view_query(*q)), mrel_rows(&g)),
    ensures
        r matches Some(m) ==> mrel_wf(&m) && bag_ok(db, svals_view(env2.ctx@), view_query(*q), mrel_rows(&m)),
    decreases q,
{
    let ghost c2 = svals_view(env2.ctx@);
    match q {
        EQuery::GroupBy { .. } => Some(g),
        EQuery::Project { exprs, input } => {
            let m = ea_cached(input, env2, g, workers, dispatch, Ghost(db))?;
            let s = mat_src(m, Ghost(db), Ghost(c2), Ghost(view_query(**input)));
            let env3 = Env { ctx: env2.ctx, tabs: env2.tabs, inputs: &s.inputs, posmap: &s.posmap };
            let m2 = project_src(&env3, &s.rs, exprs, workers, dispatch, Ghost(db), Ghost(view_query(**input)))?;
            Some(m2)
        },
        EQuery::Aggregate { aggs, input } => {
            let m = ea_cached(input, env2, g, workers, dispatch, Ghost(db))?;
            let s = mat_src(m, Ghost(db), Ghost(c2), Ghost(view_query(**input)));
            let env3 = Env { ctx: env2.ctx, tabs: env2.tabs, inputs: &s.inputs, posmap: &s.posmap };
            let m2 = crate::agent::aggregation::general_group_by::eval_aggregate(&env3, &s.rs, aggs, Ghost(db), Ghost(view_query(**input)))?;
            Some(m2)
        },
        _ => None,
    }
}

/// Both groupings of the block from one fused scan: `keys2` / `aggs2` read through the shifted environment `env2`
/// (the padded context, the same inputs), then `keys` / `aggs` (`None`: a shape `eager_aggregation` does not take, or a
/// failed step).
#[verifier::spinoff_prover]
fn ea_both<'a, 'b>(env: &Env<'a, 'b>, env2: &Env<'a, 'b>, eb: &crate::agent::aggregation::eager_aggregation::EaBlk<'a>, keys: &'a Vec<EExpr>,
    aggs: &'a Vec<EAgg>, keys2: &'a Vec<EExpr>, aggs2: &'a Vec<EAgg>, workers: usize, dispatch: &mut Dispatch,
    Ghost(db): Ghost<Database>, Ghost(gq): Ghost<Query>, Ghost(gq2): Ghost<Query>) -> (r: Option<(MRel<'a>, MRel<'a>)>)
    requires
        1 <= workers <= MAX_WORKERS,
        crate::agent::aggregation::eager_aggregation::ea_wf(db, env, eb),
        env_ok(env2, db),
        env2.inputs@ == env.inputs@,
        crate::agent::aggregation::eager_aggregation::ea_list_ok(db, env.inputs@, eb),
        bag_ok(db, svals_view(env.ctx@), gq, crate::agent::aggregation::eager_aggregation_correctness::lrows(db, env.inputs@, crate::agent::aggregation::eager_aggregation::ea_iv(eb),
            crate::agent::aggregation::eager_aggregation::ea_n(eb))),
        bag_ok(db, svals_view(env2.ctx@), gq2, crate::agent::aggregation::eager_aggregation_correctness::lrows(db, env.inputs@, crate::agent::aggregation::eager_aggregation::ea_iv(eb),
            crate::agent::aggregation::eager_aggregation::ea_n(eb))),
    ensures
        r matches Some((g2, m1)) ==> mrel_wf(&g2)
            && bag_ok(db, svals_view(env2.ctx@), Query::GroupBy { keys: view_exprs(keys2@), aggs: view_aggs(aggs2@), input: Box::new(gq2) }, mrel_rows(&g2))
            && mrel_wf(&m1) && m1.width == keys@.len() + aggs@.len()
            && bag_ok(db, svals_view(env.ctx@), Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@), input: Box::new(gq) }, mrel_rows(&m1)),
{
    let (sh1, ks1) = crate::agent::aggregation::eager_aggregation::ea_shape(env, eb, keys, aggs, workers, dispatch, Ghost(db))?;
    let (sh2, ks2) = crate::agent::aggregation::eager_aggregation::ea_shape(env2, eb, keys2, aggs2, workers, dispatch, Ghost(db))?;
    // one scan for both groupings
    let (cel, wd) = crate::agent::aggregation::eager_aggregation::ea_cells(env, eb, &sh1, &sh2, true, workers, dispatch, Ghost(db))?;
    let ghost exs = crate::agent::aggregation::eager_aggregation::ea_exs(crate::agent::aggregation::eager_aggregation::sv(&sh1), crate::agent::aggregation::eager_aggregation::sv(&sh2), true);
    let ghost ops = crate::agent::aggregation::eager_aggregation::ea_ops(crate::agent::aggregation::eager_aggregation::sv(&sh1), crate::agent::aggregation::eager_aggregation::sv(&sh2), true);
    proof {
        crate::agent::aggregation::eager_aggregation::lemma_exs_wf(crate::agent::aggregation::eager_aggregation::sv(&sh1), crate::agent::aggregation::eager_aggregation::sv(&sh2), true);
        assert forall|j2: int| 0 <= j2 < sh2.na implies #[trigger] exs[(1 + sh1.na) - 1 + j2] == sh2.exprs@[j2]
            && ops[(1 + sh1.na) - 1 + j2] == sh2.ops@[j2] by {
            assert(exs[sh1.na + j2] == sh2.exprs@[j2]);
        }
        assert forall|j2: int| 0 <= j2 < sh1.na implies #[trigger] exs[1 - 1 + j2] == sh1.exprs@[j2]
            && ops[1 - 1 + j2] == sh1.ops@[j2] by {
            assert(exs[j2] == sh1.exprs@[j2]);
        }
    }
    let g2 = crate::agent::aggregation::eager_aggregation::ea_finish(env2, eb, keys2, aggs2, &*sh2, &ks2, &cel, wd, 1 + sh1.na, workers,
        dispatch, Ghost(db), Ghost(gq2), Ghost(exs), Ghost(ops))?;
    let m1 = crate::agent::aggregation::eager_aggregation::ea_finish(env, eb, keys, aggs, &*sh1, &ks1, &cel, wd, 1, workers, dispatch,
        Ghost(db), Ghost(gq), Ghost(exs), Ghost(ops))?;
    Some((g2, m1))
}

/// `having_reuse_group` over an eagerly aggregated block (`eager_aggregation`): both groupings accumulated in one fused scan
/// (`None`: the block is not of `eager_aggregation`'s shape, or a step that fails).
#[verifier::spinoff_prover]
fn ea_reuse<'a>(fuel: u64, pred: &'a EPred, keys: &'a Vec<EExpr>, aggs: &'a Vec<EAgg>, gin: &'a EQuery,
    ctx: &Vec<SVal<'a>>, tabs: &Tables, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>)
    -> (r: Option<MRel<'a>>)
    requires
        1 <= workers <= MAX_WORKERS,
        tables_ok(tabs, db),
        svals_ok(ctx@),
        ctx@.len() + keys@.len() + aggs@.len() < usize::MAX,
    ensures
        r matches Some(m) ==> mrel_wf(&m) && m.width == keys@.len() + aggs@.len()
            && bag_ok(db, svals_view(ctx@), Query::Filter { pred: view_pred(*pred), input: Box::new(Query::GroupBy {
                keys: view_exprs(keys@), aggs: view_aggs(aggs@), input: Box::new(view_query(*gin)) }) }, mrel_rows(&m)),
    decreases fuel, 1nat,
{
    hide(crate::agent::aggregation::eager_aggregation_correctness::lrows);
    let ghost c = svals_view(ctx@);
    let cl = ctx.len();
    let nk = keys.len();
    let na = aggs.len();
    let w = nk + na;
    let hi = cl + w;
    let (op, a, b) = match pred {
        EPred::Cmp { op, a, b } => (op, a, b),
        _ => { return None; },
    };
    let (j, other, flip) = match agg_column(a, cl, nk, na) {
        Some(j) => (j, b, false),
        None => match agg_column(b, cl, nk, na) {
            Some(j) => (j, a, true),
            None => { return None; },
        },
    };
    let sq: &'a EQuery = match other {
        EExpr::Subquery(q) => &**q,
        _ => { return None; },
    };
    if !query_avoids(sq, cl, hi) {
        return None;
    }
    let (keys2, aggs2, gin2) = sub_gb(sq)?;
    if !eq_query(gin, gin2, cl, hi) {
        return None;
    }
    let eb = crate::agent::aggregation::eager_aggregation::ea_block(fuel, gin, keys, ctx, tabs, workers, dispatch, Ghost(db))?;
    let ghost gq = view_query(*gin);
    let ghost gq2 = view_query(*gin2);
    let env = Env { ctx, tabs, inputs: &eb.inputs, posmap: &eb.posmap };
    let ghost rows = crate::agent::aggregation::eager_aggregation_correctness::lrows(db, env.inputs@, crate::agent::aggregation::eager_aggregation::ea_iv(&eb), crate::agent::aggregation::eager_aggregation::ea_n(&eb));
    proof {
        crate::agent::aggregation::eager_aggregation::lemma_ea_rows(db, &env, &eb, gq);
    }
    let ctx2 = null_padded(ctx, w);
    let ghost c2 = svals_view(ctx2@);
    proof {
        assert forall|i: int| 0 <= i < cl implies #[trigger] c2[i] == c[i] by {
            assert(ctx2@[i] == ctx@[i]);
        }
        lemma_shift_bag(db, c, c2, gq, cl as nat, hi as nat, rows);
        assert(gq2 == remap_query(gq, id_map(cl as nat), hi as nat));
    }
    let env2 = Env { ctx: &ctx2, tabs, inputs: &eb.inputs, posmap: &eb.posmap };
    let (g2, m1) = ea_both(&env, &env2, &eb, keys, aggs, keys2, aggs2, workers, dispatch, Ghost(db), Ghost(gq), Ghost(gq2))?;
    let m = ea_cached(sq, &env2, g2, workers, dispatch, Ghost(db))?;
    let v = scalar_of(&m)?;
    proof {
        lemma_sub_const(db, c, c2, view_query(*sq), cl as nat, w as nat, &m, v);
    }
    let h = HavingCmp { j, op: *op, c: v, flip };
    proof {
        assert(view_expr(*other) == Expr::Subquery(Box::new(view_query(*sq))));
        lemma_hv(db, c, view_pred(*pred), (cl + nk + j) as nat, view_expr(*other), nk as int, w as int, h);
    }
    proof {
        lemma_view_exprs_index(keys@);
        lemma_view_aggs_index(aggs@);
    }
    crate::agent::aggregation::fused_having::filter_rel(m1, &h, nk, Ghost(db), Ghost(svals_view(ctx@)), Ghost(view_pred(*pred)),
        Ghost(Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@), input: Box::new(view_query(*gin)) }))
}

/// `Filter(pred, GroupBy(keys, aggs, gin))` whose condition compares an aggregate with an uncorrelated subquery
/// grouping `gin` (remapped) again: the block evaluated once, its id lists shared by the subquery's grouping and the
/// fused HAVING grouping (`None`: another shape, or a step that fails).
pub fn having_reuse_group<'a>(fuel: u64, pred: &'a EPred, keys: &'a Vec<EExpr>, aggs: &'a Vec<EAgg>, gin: &'a EQuery,
    ctx: &Vec<SVal<'a>>, tabs: &Tables, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>)
    -> (r: Option<MRel<'a>>)
    requires
        1 <= workers <= MAX_WORKERS,
        tables_ok(tabs, db),
        svals_ok(ctx@),
        keys@.len() < 0x1000,
        aggs@.len() < 0x1000,
    ensures
        r matches Some(m) ==> mrel_wf(&m) && m.width == keys@.len() + aggs@.len()
            && bag_ok(db, svals_view(ctx@), Query::Filter { pred: view_pred(*pred), input: Box::new(Query::GroupBy {
                keys: view_exprs(keys@), aggs: view_aggs(aggs@), input: Box::new(view_query(*gin)) }) }, mrel_rows(&m)),
    decreases fuel, 2nat,
{
    if fuel == 0 {
        return None;
    }
    let cl = ctx.len();
    let nk = keys.len();
    let na = aggs.len();
    let w = nk + na;
    if cl >= usize::MAX - w {
        return None;
    }
    let hi = cl + w;
    let sq = having_sub(pred, cl, nk, na)?;
    if !query_avoids(sq, cl, hi) {
        return None;
    }
    if !reuses_block(sq, gin, cl, hi) {
        return None;
    }
    // the block eagerly aggregated in its fused scan (`eager_aggregation`)
    match ea_reuse(fuel - 1, pred, keys, aggs, gin, ctx, tabs, workers, dispatch, Ghost(db)) {
        Some(m) => { return Some(m); },
        None => {},
    }
    let s = eval_src(fuel - 1, gin, ctx, tabs, workers, dispatch, Ghost(db))?;
    let Src { inputs, posmap, rs } = s;
    let ghost rsg = rs;
    let n = rs.n;
    let RowSet { n: _, ids } = rs;
    let shared = Arc::new(ids);
    let env = Env { ctx, tabs, inputs: &inputs, posmap: &posmap };
    let ghost iq = view_query(*gin);
    let h = match hv_reuse(pred, gin, &env, &shared, n, Ghost(rsg), nk, na, workers, dispatch, Ghost(db)) {
        Some(h) => h,
        None => crate::agent::aggregation::fused_having::having_of(fuel - 1, pred, ctx, nk, na, tabs, workers, dispatch, Ghost(db))?,
    };
    match crate::agent::aggregation::dense::dense_group_by::par_group_having_shared(&env, &shared, n, Ghost(rsg), keys, aggs, &h, workers, dispatch,
        Ghost(db), Ghost(iq), Ghost(view_pred(*pred))) {
        Ok(m) => Some(m),
        Err(retry) => {
            // The grouping over the shared lists first (no copy of the tuple list on the calling thread).
            let m0 = if retry {
                crate::agent::aggregation::dense::dense_group_by::par_group_by_shared(&env, &shared, n, Ghost(rsg), keys, aggs, workers, dispatch, Ghost(db),
                    Ghost(iq))
            } else {
                None
            };
            let m = match m0 {
                Some(m) => m,
                None => {
                    let r2 = copy_rows(&shared, n, Ghost(db), Ghost(inputs@), Ghost(rsg));
                    let first = if retry {
                        crate::agent::aggregation::dense::dense_group_by::par_group_by_own(&env, r2, keys, aggs, workers, dispatch, Ghost(db), Ghost(iq))
                    } else {
                        Err(r2)
                    };
                    match first {
                        Ok(m) => m,
                        Err(r3) => match crate::agent::aggregation::aggregation_routing::dgroup_block(&env, &r3, Some(keys), aggs, workers, dispatch,
                            Ghost(db), Ghost(iq)) {
                            Some(m) => m,
                            None => crate::agent::aggregation::general_group_by::eval_group_by(&env, &r3, keys, aggs, Ghost(db), Ghost(iq))?,
                        },
                    }
                },
            };
            if m.width != nk + na {
                return None;
            }
            proof {
                lemma_view_exprs_index(keys@);
                lemma_view_aggs_index(aggs@);
            }
            crate::agent::aggregation::fused_having::filter_rel(m, &h, nk, Ghost(db), Ghost(svals_view(ctx@)), Ghost(view_pred(*pred)),
                Ghost(Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@), input: Box::new(iq) }))
        },
    }
}

} // verus!
