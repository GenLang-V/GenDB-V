//! The query evaluator: a statement body is evaluated bottom-up into materialized relations whose rows are, as a bag,
//! SQLSpec's outcome of each node. A FROM block (WHERE over a product tree) becomes a tuple list over its inputs
//! (base tables read in place, other leaves evaluated recursively), and the operators above it (SELECT lists,
//! GROUP BY, aggregates, DISTINCT) read their input rows through that tuple list. `None` anywhere means "not handled
//! here": the caller answers the statement with the general path.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::spec::relation::collect;
use crate::spec::typing::db_wf;
use crate::schema::schema_spec;
use crate::exec::ast::*;
use crate::exec::relational::domain::project_results;
use crate::flat_tables::TABLE_COUNT;
use crate::engine_link::bag::{bag_eq, lemma_bag_contains};
use crate::engine_link::ops::{project_op, lemma_eval_op, uniform};
use crate::engine_link::congruence::lemma_project_bag;
use crate::bridge::collect::lemma_collect_all;
use std::sync::Arc;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::work::filled;
use crate::agent::values::sql_values::*;
use crate::agent::storage_access::base_tables::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::expressions::row_evaluation::*;
use crate::agent::planning::conjunct_totality::{check_total, env_classes};
use crate::agent::planning::implied_predicates::{or_common_atoms, implies_atom, implies_pred, lemma_implies_pred, lemma_atom_implies_pred, or_input_filters};
use crate::agent::planning::implied_predicates::{chain_implied, eq_chain, lemma_eq_chain, eq_chains};
use crate::agent::joins::from_block_correctness::{lemma_block_bag, block_leaves_ok, block_tree};
use crate::agent::aggregation::general_group_by::{eval_group_by, eval_aggregate, eval_distinct};
use crate::agent::joins::left::left_join::eval_left_join;
use crate::agent::relations::sources::{Src, mat_src, rows_to_mrel, src_ok};
use crate::agent::relations::from_block_shape::{
    block_spec, collect_conjs, collect_leaves, leaves_arity, lemma_tree_arity, make_posmap, qviews
};
use crate::agent::expressions::projection::{
    lemma_project_link, project_src, tuple_at
};

verus! {

/// Nesting budget of the evaluator (every recursive call spends one).
pub const FUEL: u64 = 64;

proof fn lemma_block_query<'a>(db: Database, ctx: Row, q: Query, tree: Query, inputs: Seq<Input<'a>>, leaves: Seq<Query>,
    conjs: Seq<Pred>)
    requires
        block_spec(q, tree, conjs),
        leaves == prod_leaves(tree),
        leaves.len() == inputs.len(),
        forall|k: int| 0 <= k < inputs.len() ==> leaf_ok(db, ctx, #[trigger] leaves[k], &inputs[k]),
    ensures
        block_query_ok(db, ctx, q, inputs, conjs),
        block_leaves_ok(db, ctx, q, inputs),
{
    assert(block_tree(q) == tree);
}

// ------------------------------------------------------------------------------------------- parallel SELECT lists

fn materialize_src<'a, 'b>(env: &Env<'a, 'b>, rs: &RowSet, Ghost(db): Ghost<Database>) -> (r: Option<MRel<'a>>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, rs),
    ensures
        r matches Some(m) ==> mrel_wf(&m) && mrel_rows(&m) == src_rows(db, env.inputs@, rs) && m.width == env.posmap@.len(),
{
    let ghost srows = src_rows(db, env.inputs@, rs);
    let w = env.posmap.len();
    let nctx = env.ctx.len();
    let n = rs.n;
    if n >= NULL_ID as usize || nctx > usize::MAX - w {
        return None;
    }
    let m_in = env.inputs.len();
    let mut tup: Vec<u32> = Vec::with_capacity(m_in);
    let mut k: usize = 0;
    while k < m_in
        invariant k <= m_in, tup@.len() == k,
        decreases m_in - k,
    {
        tup.push(0);
        k = k + 1;
    }
    let mut rows: Vec<Vec<SVal<'a>>> = Vec::with_capacity(n);
    let mut r: usize = 0;
    while r < n
        invariant
            env_ok(env, db),
            rowset_wf(db, env.inputs@, rs),
            n == rs.n,
            n < NULL_ID,
            w == env.posmap@.len(),
            nctx == env.ctx@.len(),
            srows == src_rows(db, env.inputs@, rs),
            tup@.len() == m_in,
            m_in == env.inputs@.len(),
            nctx + w <= usize::MAX,
            r <= n,
            rows@.len() == r,
            forall|i: int| 0 <= i < r ==> (#[trigger] rows@[i])@.len() == w,
            forall|i: int| 0 <= i < r ==> svals_ok((#[trigger] rows@[i])@),
            forall|i: int| 0 <= i < r ==> svals_view((#[trigger] rows@[i])@) == srows[i],
        decreases n - r,
    {
        tuple_at(rs, r, &mut tup);
        proof {
            assert(tuple_ok(db, env.inputs@, src_tuple(rs, r as int)));
            lemma_tuple_row_k(db, env.inputs@, tup@, env.inputs@.len());
            assert(srows[r as int] == tuple_row(db, env.inputs@, tup@));
            assert(env_row(db, env, tup@) == svals_view(env.ctx@) + srows[r as int]);
            assert(srows[r as int].len() == w);
        }
        let mut row: Vec<SVal<'a>> = Vec::with_capacity(w);
        let mut j: usize = 0;
        while j < w
            invariant
                env_ok(env, db),
                tuple_ok(db, env.inputs@, tup@),
                w == env.posmap@.len(),
                nctx == env.ctx@.len(),
                srows[r as int].len() == w,
                env_row(db, env, tup@) == svals_view(env.ctx@) + srows[r as int],
                nctx + w <= usize::MAX,
                j <= w,
                row@.len() == j,
                svals_ok(row@),
                forall|x: int| 0 <= x < j ==> (#[trigger] row@[x])@ == srows[r as int][x],
            decreases w - j,
        {
            let v = match read_col(env, &tup, nctx + j, Ghost(db)) { Some(v) => v, None => { return None; } };
            proof {
                assert(svals_view(env.ctx@).len() == nctx);
                assert((svals_view(env.ctx@) + srows[r as int])[nctx + j] == srows[r as int][j as int]);
            }
            let ghost before = row@;
            row.push(v);
            proof {
                assert forall|x: int| 0 <= x < row@.len() implies sval_ok(#[trigger] row@[x]) by {
                    if x < j { assert(row@[x] == before[x]); }
                }
            }
            j = j + 1;
        }
        proof {
            assert(svals_view(row@) =~= srows[r as int]);
        }
        rows.push(row);
        r = r + 1;
    }
    let m = rows_to_mrel(rows, w, Ghost(srows));
    Some(m)
}

pub open spec fn implied_by_some<'a>(conjs: Seq<&'a EPred>, a: &'a EPred) -> bool {
    implied_view_by_some(conjs, view_pred(*a))
}

pub open spec fn implied_view_by_some<'a>(conjs: Seq<&'a EPred>, q: Pred) -> bool {
    (exists|y: int| 0 <= y < conjs.len() && #[trigger] implies_pred(view_pred(*conjs[y]), q)) || chain_implied(conjs, q)
}

/// Most implied single-input disjunctions added to one block.
pub const MAX_IMPLIED_ORS: usize = 4;

proof fn lemma_exact_drop_implied<'a, 'b>(db: Database, env: &Env<'a, 'b>, conjs: Seq<&'a EPred>, all: Seq<&'a EPred>, rs: &RowSet)
    requires
        env_ok(env, db),
        all.len() >= conjs.len(),
        all.subrange(0, conjs.len() as int) == conjs,
        forall|x: int| conjs.len() <= x < all.len() ==> #[trigger] implied_by_some(conjs, all[x]),
        conjs_total(db, env, conj_views(all)),
        block_exact(db, env, conj_views(all), rs),
    ensures
        block_exact(db, env, conj_views(conjs), rs),
{
    let ca = conj_views(all);
    let cc = conj_views(conjs);
    assert forall|tup: Seq<u32>| #[trigger] all_true(db, env, tup, ca) implies all_true(db, env, tup, cc) by {
        assert forall|j: int| 0 <= j < cc.len() implies #[trigger] conj_true(db, env, tup, cc[j]) by {
            assert(cc[j] == ca[j]);
            assert(conj_true(db, env, tup, ca[j]));
        }
    }
    assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) && #[trigger] all_true(db, env, tup, cc) implies
        all_true(db, env, tup, ca) by {
        assert forall|x: int| 0 <= x < ca.len() implies #[trigger] conj_true(db, env, tup, ca[x]) by {
            if x < cc.len() {
                assert(ca[x] == cc[x]);
                assert(conj_true(db, env, tup, cc[x]));
            } else if chain_implied(conjs, view_pred(*all[x])) {
                let (y, z) = choose|y: int, z: int| 0 <= y < conjs.len() && 0 <= z < conjs.len()
                    && #[trigger] eq_chain(view_pred(*conjs[y]), view_pred(*conjs[z]), view_pred(*all[x]));
                assert(cc[y] == view_pred(*conjs[y]) && cc[z] == view_pred(*conjs[z]));
                assert(conj_true(db, env, tup, cc[y]) && conj_true(db, env, tup, cc[z]));
                assert(ca[x] == view_pred(*all[x]));
                lemma_eq_chain(db, env_row(db, env, tup), view_pred(*conjs[y]), view_pred(*conjs[z]), view_pred(*all[x]));
            } else {
                assert(implied_by_some(conjs, all[x]));
                let y = choose|y: int| 0 <= y < conjs.len() && #[trigger] implies_pred(view_pred(*conjs[y]), view_pred(*all[x]));
                assert(cc[y] == view_pred(*conjs[y]));
                assert(conj_true(db, env, tup, cc[y]));
                assert(ca[x] == view_pred(*all[x]));
                assert(eval_pred(db, env_row(db, env, tup), ca[x]) is Ok);
                lemma_implies_pred(db, env_row(db, env, tup), view_pred(*conjs[y]), view_pred(*all[x]));
            }
        }
    }
}

proof fn lemma_conjs_total_prefix<'a, 'b>(db: Database, env: &Env<'a, 'b>, conjs: Seq<&'a EPred>, all: Seq<&'a EPred>)
    requires
        all.len() >= conjs.len(),
        all.subrange(0, conjs.len() as int) == conjs,
        conjs_total(db, env, conj_views(all)),
    ensures
        conjs_total(db, env, conj_views(conjs)),
{
    let ca = conj_views(all);
    let cc = conj_views(conjs);
    assert forall|j: int, tup: Seq<u32>| 0 <= j < cc.len() && full_tuple(db, env.inputs@, tup) implies
        #[trigger] eval_pred(db, env_row(db, env, tup), cc[j]) is Ok by {
        assert(cc[j] == ca[j]);
        assert(eval_pred(db, env_row(db, env, tup), ca[j]) is Ok);
    }
}

pub open spec fn identity_exprs(es: Seq<EExpr>, n: nat) -> bool {
    &&& n + es.len() <= usize::MAX
    &&& forall|j: int| 0 <= j < es.len() ==> #[trigger] es[j] == EExpr::Col((n + j) as usize)
}

fn is_identity(es: &Vec<EExpr>, n: usize) -> (r: bool)
    ensures r ==> identity_exprs(es@, n as nat),
{
    let m = es.len();
    if n > usize::MAX - m {
        return false;
    }
    let mut j: usize = 0;
    while j < m
        invariant
            m == es@.len(),
            n + m <= usize::MAX,
            j <= m,
            forall|x: int| 0 <= x < j ==> #[trigger] es@[x] == EExpr::Col((n + x) as usize),
        decreases m - j,
    {
        match &es[j] {
            EExpr::Col(i) => {
                if n > usize::MAX - j || *i != n + j {
                    return false;
                }
            },
            _ => { return false; },
        }
        j = j + 1;
    }
    true
}

proof fn lemma_identity_project<'a>(db: Database, ctx: Row, es: Seq<EExpr>, input: Query, inputs: Seq<Input<'a>>, rs: &RowSet)
    requires
        identity_exprs(es, ctx.len()),
        db.schema == schema_spec(),
        db_wf(db),
        db.tables.len() == TABLE_COUNT,
        inputs_wf(db, inputs),
        rowset_wf(db, inputs, rs),
        prefix_width(inputs, inputs.len()) == es.len(),
        bag_ok(db, ctx, input, src_rows(db, inputs, rs)),
    ensures
        bag_ok(db, ctx, Query::Project { exprs: view_exprs(es), input: Box::new(input) }, src_rows(db, inputs, rs)),
{
    hide(eval_query);
    hide(eval_exprs);
    let srows = src_rows(db, inputs, rs);
    let ges = view_exprs(es);
    crate::exec::ast::lemma_view_exprs_index(es);
    let canon = eval_query(db, ctx, input)->Ok_0;
    assert forall|i: int| 0 <= i < canon.len() implies #[trigger] eval_exprs(db, ctx + canon[i], ges) == Ok::<Row, SqlError>(canon[i]) by {
        let j = lemma_bag_contains(srows, canon, i);
        assert(canon[i] == srows[j]);
        assert(tuple_ok(db, inputs, src_tuple(rs, j)));
        lemma_tuple_row_k(db, inputs, src_tuple(rs, j), inputs.len());
        assert(canon[i].len() == es.len());
        assert forall|x: int| 0 <= x < ges.len() implies #[trigger] ges[x] == Expr::Col((ctx.len() + x) as nat) by {
            assert(es[x] == EExpr::Col((ctx.len() + x) as usize));
            assert(ges[x] == view_expr(es[x]));
        }
        lemma_eval_cols_identity(db, ctx, canon[i], ges);
    }
    let pr = project_results(db, ctx, canon, ges);
    assert forall|i: int| 0 <= i < pr.len() implies #[trigger] pr[i] == Ok::<Row, SqlError>(canon[i]) by {}
    lemma_collect_all(pr, canon);
    lemma_eval_op(db, ctx, Query::Project { exprs: ges, input: Box::new(input) });
}

proof fn lemma_eval_cols_identity(db: Database, ctx: Row, r: Row, ges: Seq<Expr>)
    requires
        ges.len() == r.len(),
        forall|j: int| 0 <= j < ges.len() ==> #[trigger] ges[j] == Expr::Col((ctx.len() + j) as nat),
    ensures
        eval_exprs(db, ctx + r, ges) == Ok::<Row, SqlError>(r),
{
    hide(eval_query);
    let env = ctx + r;
    let rs = expr_results(db, env, ges);
    assert forall|j: int| 0 <= j < rs.len() implies #[trigger] rs[j] == Ok::<Val, SqlError>(r[j]) by {
        assert(ges[j] == Expr::Col((ctx.len() + j) as nat));
        assert(env[ctx.len() + j] == r[j]);
    }
    lemma_collect_all(rs, r);
}

// ------------------------------------------------------------------------------------------- column projections

pub open spec fn col_exprs(es: Seq<EExpr>, n: nat, w: nat) -> bool {
    forall|k: int| 0 <= k < es.len() ==> (#[trigger] es[k]) is Col && n <= es[k]->Col_0 < n + w
}

pub open spec fn col_of(es: Seq<EExpr>, n: nat, k: int) -> int {
    es[k]->Col_0 - n
}

pub fn check_cols(es: &Vec<EExpr>, n: usize, w: usize) -> (r: bool)
    ensures r ==> col_exprs(es@, n as nat, w as nat),
{
    let m = es.len();
    let mut k: usize = 0;
    while k < m
        invariant
            m == es@.len(),
            k <= m,
            forall|x: int| 0 <= x < k ==> (#[trigger] es@[x]) is Col && n <= es@[x]->Col_0 < n + w,
        decreases m - k,
    {
        match &es[k] {
            EExpr::Col(i) => {
                if *i < n || *i - n >= w {
                    return false;
                }
            },
            _ => { return false; },
        }
        k = k + 1;
    }
    true
}

pub proof fn lemma_eval_cols(db: Database, ctx: Row, r: Row, es: Seq<EExpr>, out: Row)
    requires
        col_exprs(es, ctx.len(), r.len()),
        out.len() == es.len(),
        forall|k: int| 0 <= k < es.len() ==> #[trigger] out[k] == r[col_of(es, ctx.len(), k)],
    ensures
        eval_exprs(db, ctx + r, view_exprs(es)) == Ok::<Row, SqlError>(out),
{
    hide(eval_query);
    let ges = view_exprs(es);
    crate::exec::ast::lemma_view_exprs_index(es);
    let env = ctx + r;
    let rs = expr_results(db, env, ges);
    assert forall|k: int| 0 <= k < rs.len() implies #[trigger] rs[k] == Ok::<Val, SqlError>(out[k]) by {
        assert(ges[k] == view_expr(es[k]));
        let i = es[k]->Col_0;
        assert(ges[k] == Expr::Col(i as nat));
        assert(env[i as int] == r[i - ctx.len()]);
    }
    lemma_collect_all(rs, out);
}

/// A projection of columns of a materialized relation: its columns moved (a column used once) or copied (`m` is the
/// input's rows; `n` the context width).
pub fn project_cols<'a>(m: MRel<'a>, es: &Vec<EExpr>, n: usize, Ghost(db): Ghost<Database>, Ghost(ctx): Ghost<Row>,
    Ghost(input): Ghost<Query>) -> (r: MRel<'a>)
    requires
        mrel_wf(&m),
        ctx.len() == n,
        col_exprs(es@, n as nat, m.width as nat),
        bag_ok(db, ctx, input, mrel_rows(&m)),
    ensures
        mrel_wf(&r),
        r.width == es@.len(),
        bag_ok(db, ctx, Query::Project { exprs: view_exprs(es@), input: Box::new(input) }, mrel_rows(&r)),
{
    let ghost m0 = m;
    let w = m.width;
    let len = m.len;
    let ne = es.len();
    let mut src = m;
    let mut cols: Vec<Vec<SVal<'a>>> = Vec::with_capacity(ne);
    let mut k: usize = 0;
    while k < ne
        invariant
            ne == es@.len(),
            k <= ne,
            w == m0.width,
            len == m0.len,
            mrel_wf(&m0),
            src.width == w,
            src.len == len,
            src.cols@.len() == w,
            col_exprs(es@, n as nat, w as nat),
            // the columns used at or after position k are intact
            forall|y: int| k <= y < ne ==> #[trigger] src.cols@[col_of(es@, n as nat, y)] == m0.cols@[col_of(es@, n as nat, y)],
            cols@.len() == k,
            forall|y: int| 0 <= y < k ==> (#[trigger] cols@[y])@ == m0.cols@[col_of(es@, n as nat, y)]@,
        decreases ne - k,
    {
        let ci = match &es[k] { EExpr::Col(i) => *i - n, _ => 0 };
        proof {
            assert(es@[k as int] is Col);
            assert(ci as int == col_of(es@, n as nat, k as int));
            assert(src.cols@[ci as int] == m0.cols@[ci as int]);
        }
        // a later use of the same column?
        let mut later = false;
        let mut y: usize = k + 1;
        while y < ne
            invariant
                ne == es@.len(),
                k < y <= ne,
                col_exprs(es@, n as nat, w as nat),
                ci as int == col_of(es@, n as nat, k as int),
                !later ==> forall|z: int| k < z < y ==> col_of(es@, n as nat, z) != ci,
            decreases ne - y,
        {
            match &es[y] {
                EExpr::Col(i) => {
                    proof {
                        assert(es@[y as int] is Col);
                    }
                    if *i - n == ci {
                        later = true;
                    }
                },
                _ => {},
            }
            y = y + 1;
        }
        if !later {
            // the column's last use: moved
            let mut taken: Vec<SVal<'a>> = Vec::new();
            let ghost before = src.cols@;
            core::mem::swap(&mut src.cols[ci], &mut taken);
            proof {
                assert(taken@ == m0.cols@[ci as int]@);
                assert forall|y2: int| k + 1 <= y2 < ne implies #[trigger] src.cols@[col_of(es@, n as nat, y2)]
                    == m0.cols@[col_of(es@, n as nat, y2)] by {
                    assert(col_of(es@, n as nat, y2) != ci);
                    assert(src.cols@[col_of(es@, n as nat, y2)] == before[col_of(es@, n as nat, y2)]);
                }
            }
            cols.push(taken);
        } else {
            let from = &src.cols[ci];
            let mut cp: Vec<SVal<'a>> = Vec::with_capacity(len);
            let mut i: usize = 0;
            while i < len
                invariant
                    i <= len,
                    len == from@.len(),
                    cp@.len() == i,
                    forall|z: int| 0 <= z < i ==> #[trigger] cp@[z] == from@[z],
                decreases len - i,
            {
                cp.push(from[i]);
                i = i + 1;
            }
            proof {
                assert(cp@ =~= from@);
            }
            cols.push(cp);
        }
        k = k + 1;
    }
    let out = MRel { width: ne, len, cols };
    proof {
        assert forall|y: int, i: int| 0 <= y < ne && 0 <= i < len implies sval_ok(#[trigger] out.cols@[y]@[i]) by {
            let c2 = col_of(es@, n as nat, y);
            assert(out.cols@[y]@ == m0.cols@[c2]@);
            assert(sval_ok(m0.cols@[c2]@[i]));
        }
        let srows = mrel_rows(&m0);
        let outs = mrel_rows(&out);
        assert forall|i: int| 0 <= i < srows.len() implies eval_exprs(db, ctx + srows[i], view_exprs(es@))
            == Ok::<Row, SqlError>(#[trigger] outs[i]) by {
            assert(srows[i].len() == w);
            assert forall|y: int| 0 <= y < es@.len() implies #[trigger] outs[i][y] == srows[i][col_of(es@, n as nat, y)] by {
                assert(out.cols@[y]@ == m0.cols@[col_of(es@, n as nat, y)]@);
            }
            lemma_eval_cols(db, ctx, srows[i], es@, outs[i]);
        }
        lemma_project_link(db, ctx, input, srows, view_exprs(es@), outs);
    }
    out
}

/// The rows of a FROM block (or of any other query, as a one-input source).
pub fn eval_src<'a>(fuel: u64, q: &'a EQuery, ctx: &Vec<SVal<'a>>, tabs: &Tables, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>) -> (r: Option<Src<'a>>)
    requires
        1 <= workers <= MAX_WORKERS,
        tables_ok(tabs, db),
        svals_ok(ctx@),
    ensures
        r matches Some(s) ==> src_ok(db, tabs, ctx@, &s, view_query(*q))
            && s.posmap@.len() == query_arity(db.schema, view_query(*q)),
    decreases fuel, 1nat,
{
    if fuel == 0 {
        return None;
    }
    let (pred_opt, tree): (Option<&'a EPred>, &'a EQuery) = match q {
        EQuery::Filter { pred, input } => (Some(pred), &**input),
        _ => (None, q),
    };
    let is_block = match tree {
        EQuery::Product { .. } => true,
        EQuery::Table(_) => true,
        _ => false,
    };
    // WHERE over a LEFT JOIN of two tables on dictionary-coded keys in the anti-join shape (anti_join)
    match q {
        EQuery::Filter { pred, input } => match &**input {
            EQuery::LeftJoin { left, right, on } => {
                if fuel >= 2 {
                    match crate::agent::joins::anti::anti_join::filter_left_join(fuel - 1, pred, left, right, on, ctx, tabs, workers, dispatch,
                        Ghost(db)) {
                        Some(s) => {
                            proof {
                                assert(view_query(**input) == Query::LeftJoin { left: Box::new(view_query(**left)),
                                    right: Box::new(view_query(**right)), on: view_pred(*on) });
                                assert(view_query(*q) == Query::Filter { pred: view_pred(*pred), input: Box::new(view_query(**input)) });
                                assert(query_arity(db.schema, view_query(*q)) == query_arity(db.schema, view_query(**input)));
                                assert(query_arity(db.schema, view_query(**input))
                                    == query_arity(db.schema, view_query(**left)) + query_arity(db.schema, view_query(**right)));
                                assert(src_ok(db, tabs, ctx@, &s, view_query(*q)));
                            }
                            return Some(s);
                        },
                        None => {},
                    }
                }
            },
            _ => {},
        },
        _ => {},
    }
    // LEFT JOIN: a tuple list over both sides' inputs.
    match q {
        EQuery::LeftJoin { left, right, on } => {
            if fuel < 2 {
                return None;
            }
            let s = eval_left_join(fuel - 1, left, right, on, ctx, tabs, workers, dispatch, Ghost(db))?;
            return Some(s);
        },
        _ => {},
    }
    // A projection of every column, in order (`SELECT *` over a derived table): the input's rows themselves.
    match q {
        EQuery::Project { exprs, input } => {
            if is_identity(exprs, ctx.len()) {
                let s = eval_src(fuel - 1, input, ctx, tabs, workers, dispatch, Ghost(db))?;
                if s.posmap.len() != exprs.len() {
                    return None;
                }
                proof {
                    lemma_identity_project(db, svals_view(ctx@), exprs@, view_query(**input), s.inputs@, &s.rs);
                }
                return Some(s);
            }
        },
        _ => {},
    }
    // HAVING with a comparison against a value: decided on the dense groups (fused_having)
    match q {
        EQuery::Filter { input, .. } => {
            match &**input {
                EQuery::GroupBy { .. } => {
                    match crate::agent::aggregation::fused_having::having_group(fuel - 1, q, ctx, tabs, workers, dispatch, Ghost(db)) {
                        Some(m) => {
                            let s = mat_src(m, Ghost(db), Ghost(svals_view(ctx@)), Ghost(view_query(*q)));
                            return Some(s);
                        },
                        None => {},
                    }
                },
                _ => {},
            }
        },
        _ => {},
    }
    // Inner JOIN .. ON trees (conditions nested on the left spine of the products): one FROM block (join_tree_flattening).
    match crate::agent::joins::join_tree_flattening::eval_flat(fuel, q, ctx, tabs, workers, dispatch, Ghost(db)) {
        Some(s) => {
            return Some(s);
        },
        None => {},
    }
    // JOIN ... ON chains (conditions nested on the left spine of the products): one block over the flat tree.
    if crate::agent::joins::join_chain_flattening::chain_shape(q) {
        match eval_chain(fuel, q, ctx, tabs, workers, dispatch, Ghost(db)) {
            Some(s) => { return Some(s); },
            None => {},
        }
    }
    if !is_block && pred_opt.is_none() {
        // Not a FROM block: evaluate it as one materialized input.
        let m = eval_q(fuel - 1, q, ctx, tabs, workers, dispatch, Ghost(db))?;
        let s = mat_src(m, Ghost(db), Ghost(svals_view(ctx@)), Ghost(view_query(*q)));
        return Some(s);
    }
    let mut conjs: Vec<&'a EPred> = Vec::new();
    match pred_opt {
        Some(p) => {
            collect_conjs(p, &mut conjs);
            proof {
                assert(conj_views(Seq::<&'a EPred>::empty()) =~= Seq::<Pred>::empty());
                assert(conj_views(conjs@) =~= and_conjs(view_pred(*p)));
            }
        },
        None => {},
    }
    proof {
        lemma_arity_filter(db.schema, view_query(*q), view_query(*tree));
    }
    eval_block_q(fuel, tree, conjs, ctx, tabs, workers, dispatch, Ghost(db), Ghost(view_query(*q)))
}

/// A chain of inner joins written with `JOIN ... ON` (`join_chain_flattening`): the block `Filter(and_all(conjuncts), ch_tree(q))`
/// over the leaves of the flat product tree, when every input has a row and the ON conditions read their left
/// sides only; its rows are the chain's (`join_chain_flattening::lemma_chain_flat`).
fn eval_chain<'a>(fuel: u64, q: &'a EQuery, ctx: &Vec<SVal<'a>>, tabs: &Tables, workers: usize, dispatch: &mut Dispatch,
    Ghost(db): Ghost<Database>) -> (r: Option<Src<'a>>)
    requires
        1 <= workers <= MAX_WORKERS,
        tables_ok(tabs, db),
        svals_ok(ctx@),
        fuel > 0,
    ensures
        r matches Some(s) ==> src_ok(db, tabs, ctx@, &s, view_query(*q))
            && s.posmap@.len() == query_arity(db.schema, view_query(*q)),
    decreases fuel, 0nat, 1nat,
{
    let ghost cq = view_query(*q);
    if !crate::agent::joins::join_chain_flattening::ch_ok_exec(tabs, ctx.len(), q, Ghost(db)) {
        return None;
    }
    let mut leaves: Vec<&'a EQuery> = Vec::new();
    let mut conjs: Vec<&'a EPred> = Vec::new();
    crate::agent::joins::join_chain_flattening::collect_chain(q, &mut leaves, &mut conjs);
    proof {
        assert(qviews(Seq::<&'a EQuery>::empty()) =~= Seq::<Query>::empty());
        assert(conj_views(Seq::<&'a EPred>::empty()) =~= Seq::<Pred>::empty());
        assert(qviews(leaves@) =~= crate::agent::relations::inputs_and_tuples::prod_leaves(crate::agent::joins::join_chain_flattening::ch_tree(cq)));
        assert(conj_views(conjs@) =~= crate::agent::joins::join_chain_flattening::ch_conjs(cq));
    }
    if conjs.len() == 0 {
        return None;
    }
    let ghost cs = conj_views(conjs@);
    let ghost tree = crate::agent::joins::join_chain_flattening::ch_tree(cq);
    let ghost qspec = Query::Filter { pred: crate::agent::joins::left::left_side_conditions::and_all_left(cs), input: Box::new(tree) };
    proof {
        crate::agent::joins::join_chain_flattening::lemma_ch_atoms(cq);
        crate::agent::joins::left::left_side_conditions::lemma_and_all_left(cs);
        assert(block_spec(qspec, tree, cs));
    }
    let s = eval_block_lv(fuel, leaves, conjs, ctx, tabs, workers, dispatch, Ghost(db), Ghost(tree), Ghost(qspec), true)?;
    proof {
        let c = svals_view(ctx@);
        assert(c.len() == ctx@.len());
        crate::agent::joins::join_chain_flattening::lemma_leaves_good(db, c, tree, s.inputs@);
        crate::agent::joins::join_chain_flattening::lemma_chain_flat(db, c, cq, qspec);
        crate::agent::joins::join_chain_flattening::lemma_ch_arity(db.schema, cq);
    }
    Some(s)
}

proof fn lemma_arity_filter(schema: crate::spec::types::Schema, q: Query, tree: Query)
    requires q matches Query::Filter { pred, input } ==> *input == tree,
    ensures q matches Query::Filter { pred, input } ==> query_arity(schema, q) == query_arity(schema, tree),
{
}

pub proof fn lemma_prefix_arity<'a>(schema: crate::spec::types::Schema, inputs: Seq<Input<'a>>, ls: Seq<Query>, k: nat)
    requires
        k <= inputs.len(),
        inputs.len() == ls.len(),
        forall|j: int| 0 <= j < inputs.len() ==> input_width(#[trigger] &inputs[j]) == query_arity(schema, ls[j]),
    ensures prefix_width(inputs, k) == leaves_arity(schema, ls.take(k as int)),
    decreases k,
{
    if k > 0 {
        lemma_prefix_arity(schema, inputs, ls, (k - 1) as nat);
        assert(ls.take(k as int).drop_last() =~= ls.take(k - 1));
        assert(ls.take(k as int).last() == ls[k - 1]);
    } else {
        assert(ls.take(0) =~= Seq::<Query>::empty());
    }
}

pub open spec fn leaves_inputs_ok<'a>(db: Database, ctx: Row, lv: Seq<Query>, inputs: Seq<Input<'a>>) -> bool {
    &&& inputs.len() == lv.len()
    &&& inputs_wf(db, inputs)
    &&& forall|j: int| 0 <= j < inputs.len() ==> leaf_ok(db, ctx, lv[j], #[trigger] &inputs[j])
    &&& forall|j: int| 0 <= j < inputs.len() ==> input_width(#[trigger] &inputs[j]) == query_arity(db.schema, lv[j])
}

pub open spec fn block_done<'a, 'b>(db: Database, env: &Env<'a, 'b>, conjs: Seq<Pred>, rs: &RowSet) -> bool {
    &&& rowset_wf(db, env.inputs@, rs)
    &&& block_exact(db, env, conjs, rs)
    &&& conjs_total(db, env, conjs)
}

/// The inputs of the leaves of a FROM block, in order (`sf`: the fuel of the leaves' evaluation).
pub fn eval_leaves<'a>(sf: u64, leaves: &Vec<&'a EQuery>, ctx: &Vec<SVal<'a>>, tabs: &Tables, workers: usize,
    dispatch: &mut Dispatch, Ghost(db): Ghost<Database>) -> (r: Option<Vec<Input<'a>>>)
    requires
        1 <= workers <= MAX_WORKERS,
        tables_ok(tabs, db),
        svals_ok(ctx@),
    ensures
        r matches Some(inputs) ==> leaves_inputs_ok(db, svals_view(ctx@), qviews(leaves@), inputs@),
    decreases sf, 3nat,
{
    let nl = leaves.len();
    let mut inputs: Vec<Input<'a>> = Vec::new();
    let mut k: usize = 0;
    while k < nl
        invariant
            1 <= workers <= MAX_WORKERS,
            tables_ok(tabs, db),
            svals_ok(ctx@),
            nl == leaves@.len(),
            k <= nl,
            inputs@.len() == k,
            inputs_wf(db, inputs@),
            forall|j: int| 0 <= j < k ==> leaf_ok(db, svals_view(ctx@), view_query(*leaves@[j]), #[trigger] &inputs@[j]),
            forall|j: int| 0 <= j < k ==> input_width(#[trigger] &inputs@[j]) == query_arity(db.schema, view_query(*leaves@[j])),
            db.schema == schema_spec(),
        decreases nl - k,
    {
        let leaf = leaves[k];
        let inp: Input<'a> = match leaf {
            EQuery::Table(t) => {
                if *t < TABLE_COUNT && tabs.rows[*t] < NULL_ID as usize {
                    proof {
                        assert(table_ok(tabs, db, *t as int));
                        assert(view_query(*leaf) == Query::Table(*t as nat));
                    }
                    Input::Base(*t)
                } else {
                    return None;
                }
            },
            _ => {
                let m = eval_q(sf, leaf, ctx, tabs, workers, dispatch, Ghost(db))?;
                Input::Mat(m)
            },
        };
        let ghost before = inputs@;
        inputs.push(inp);
        proof {
            assert forall|j: int| 0 <= j < k + 1 implies leaf_ok(db, svals_view(ctx@), view_query(*leaves@[j]), #[trigger] &inputs@[j]) by {
                if j < k { assert(inputs@[j] == before[j]); }
            }
            assert forall|j: int| 0 <= j < k + 1 implies input_width(#[trigger] &inputs@[j]) == query_arity(db.schema, view_query(*leaves@[j])) by {
                if j < k { assert(inputs@[j] == before[j]); }
            }
            assert forall|j: int| 0 <= j < inputs@.len() implies input_wf(db, #[trigger] &inputs@[j]) by {
                if j < k { assert(inputs@[j] == before[j]); }
            }
        }
        k = k + 1;
    }
    proof {
        let lv = qviews(leaves@);
        assert forall|j: int| 0 <= j < inputs@.len() implies leaf_ok(db, svals_view(ctx@), lv[j], #[trigger] &inputs@[j]) by {
            assert(lv[j] == view_query(*leaves@[j]));
        }
        assert forall|j: int| 0 <= j < inputs@.len() implies input_width(#[trigger] &inputs@[j]) == query_arity(db.schema, lv[j]) by {
            assert(lv[j] == view_query(*leaves@[j]));
        }
    }
    Some(inputs)
}

/// The tuples of a FROM block over evaluated inputs (`leaves` their queries, `conjs` the block's conjuncts): the
/// implied conjuncts added, the subqueries planned, the totality of every conjunct checked, the block evaluated.
/// (`sf`: the fuel of the subqueries' evaluation.)
pub fn block_rows<'a>(sf: u64, leaves: &Vec<&'a EQuery>, inputs: &Vec<Input<'a>>, posmap: &Vec<(usize, usize)>,
    conjs: &Vec<&'a EPred>, ctx: &Vec<SVal<'a>>, tabs: &Tables, workers: usize, dispatch: &mut Dispatch,
    Ghost(db): Ghost<Database>) -> (r: Option<RowSet>)
    requires
        1 <= workers <= MAX_WORKERS,
        tables_ok(tabs, db),
        svals_ok(ctx@),
        inputs_wf(db, inputs@),
        posmap_ok(posmap@, inputs@),
        inputs@.len() >= 1,
        leaves@.len() == inputs@.len(),
        forall|j: int| 0 <= j < inputs@.len() ==> leaf_ok(db, svals_view(ctx@), view_query(*leaves@[j]), #[trigger] &inputs@[j]),
    ensures
        r matches Some(rs) ==> block_done(db, &Env { ctx, tabs, inputs, posmap }, conj_views(conjs@), &rs),
    decreases sf, 5nat,
{

    // Implied single-input disjunctions: per input, the OR over the branches of an OR conjunct of each branch's atoms
    // on that input (filters inside OR branches pushed down to the input). Owned here; `all` borrows them.
    let nc = conjs.len();
    let nctx = ctx.len();
    let ninputs = inputs.len();
    let mut implied_ors: Vec<EPred> = Vec::new();
    let mut j: usize = 0;
    while j < nc && implied_ors.len() < MAX_IMPLIED_ORS
        invariant
            nc == conjs@.len(),
            j <= nc,
            implied_ors@.len() <= MAX_IMPLIED_ORS,
            forall|i: int| 0 <= i < implied_ors@.len() ==> #[trigger] implied_view_by_some(conjs@, view_pred(implied_ors@[i])),
        decreases nc - j,
    {
        let mut found = or_input_filters(conjs[j], nctx, posmap, ninputs, MAX_IMPLIED_ORS - implied_ors.len());
        while found.len() > 0
            invariant
                nc == conjs@.len(),
                j < nc,
                implied_ors@.len() + found@.len() <= MAX_IMPLIED_ORS,
                forall|i: int| 0 <= i < found@.len() ==> implies_pred(view_pred(*conjs@[j as int]), view_pred(#[trigger] found@[i])),
                forall|i: int| 0 <= i < implied_ors@.len() ==> #[trigger] implied_view_by_some(conjs@, view_pred(implied_ors@[i])),
            decreases found@.len(),
        {
            let ghost before = implied_ors@;
            let ghost fb = found@;
            let q = match found.pop() {
                Some(q) => q,
                None => { break; },
            };
            proof { assert(q == fb[fb.len() - 1]); }
            implied_ors.push(q);
            proof {
                assert forall|i: int| 0 <= i < implied_ors@.len() implies #[trigger] implied_view_by_some(conjs@, view_pred(implied_ors@[i])) by {
                    if i < before.len() {
                        assert(implied_ors@[i] == before[i]);
                    } else {
                        assert(implies_pred(view_pred(*conjs@[j as int]), view_pred(implied_ors@[i])));
                    }
                }
                assert forall|i: int| 0 <= i < found@.len() implies implies_pred(view_pred(*conjs@[j as int]), view_pred(#[trigger] found@[i])) by {
                    assert(found@[i] == fb[i]);
                }
            }
        }
        j = j + 1;
    }
    // Implied column equalities through a shared column (`a = b` and `b = c` give `a = c`).
    let ghost before_chains = implied_ors@;
    eq_chains(conjs, nctx, posmap, &mut implied_ors);
    proof {
        assert forall|i: int| 0 <= i < implied_ors@.len() implies #[trigger] implied_view_by_some(conjs@, view_pred(implied_ors@[i])) by {
            if i < before_chains.len() { assert(implied_ors@[i] == before_chains[i]); }
        }
    }
    // Implied conjuncts: the conjuncts, then the atoms every branch of an OR conjunct implies (join keys and filters
    // inside OR branches), then the implied single-input disjunctions.
    let mut all: Vec<&EPred> = Vec::new();
    let mut j: usize = 0;
    while j < nc
        invariant
            1 <= workers <= MAX_WORKERS,
            nc == conjs@.len(),
            j <= nc,
            all@ == conjs@.subrange(0, j as int),
        decreases nc - j,
    {
        all.push(conjs[j]);
        proof { assert(all@ =~= conjs@.subrange(0, j as int + 1)); }
        j = j + 1;
    }
    proof { assert(conjs@.subrange(0, nc as int) =~= conjs@); }
    let mut j: usize = 0;
    while j < nc
        invariant
            1 <= workers <= MAX_WORKERS,
            nc == conjs@.len(),
            j <= nc,
            all@.len() >= nc,
            all@.subrange(0, nc as int) == conjs@,
            forall|x: int| nc <= x < all@.len() ==> #[trigger] implied_by_some(conjs@, all@[x]),
        decreases nc - j,
    {
        let extra = or_common_atoms(conjs[j]);
        let ne = extra.len();
        let mut e: usize = 0;
        while e < ne
            invariant
                1 <= workers <= MAX_WORKERS,
                nc == conjs@.len(),
                j < nc,
                ne == extra@.len(),
                e <= ne,
                all@.len() >= nc,
                all@.subrange(0, nc as int) == conjs@,
                forall|i: int| 0 <= i < ne ==> implies_atom(view_pred(*conjs@[j as int]), view_pred(*#[trigger] extra@[i])),
                forall|x: int| nc <= x < all@.len() ==> #[trigger] implied_by_some(conjs@, all@[x]),
            decreases ne - e,
        {
            let ghost before = all@;
            all.push(extra[e]);
            proof {
                assert(all@.subrange(0, nc as int) =~= before.subrange(0, nc as int));
                assert forall|x: int| nc <= x < all@.len() implies #[trigger] implied_by_some(conjs@, all@[x]) by {
                    if x < before.len() {
                        assert(all@[x] == before[x]);
                    } else {
                        assert(all@[x] == extra@[e as int]);
                        assert(implies_atom(view_pred(*conjs@[j as int]), view_pred(*all@[x])));
                        lemma_atom_implies_pred(view_pred(*conjs@[j as int]), view_pred(*all@[x]));
                    }
                }
            }
            e = e + 1;
        }
        j = j + 1;
    }
    let ni = implied_ors.len();
    let mut i: usize = 0;
    while i < ni
        invariant
            1 <= workers <= MAX_WORKERS,
            nc == conjs@.len(),
            ni == implied_ors@.len(),
            i <= ni,
            all@.len() >= nc,
            all@.subrange(0, nc as int) == conjs@,
            forall|x: int| nc <= x < all@.len() ==> #[trigger] implied_by_some(conjs@, all@[x]),
            forall|y: int| 0 <= y < implied_ors@.len() ==> #[trigger] implied_view_by_some(conjs@, view_pred(implied_ors@[y])),
        decreases ni - i,
    {
        let ghost before = all@;
        all.push(&implied_ors[i]);
        proof {
            assert(all@.subrange(0, nc as int) =~= before.subrange(0, nc as int));
            assert forall|x: int| nc <= x < all@.len() implies #[trigger] implied_by_some(conjs@, all@[x]) by {
                if x < before.len() {
                    assert(all@[x] == before[x]);
                } else {
                    assert(*all@[x] == implied_ors@[i as int]);
                    assert(implied_view_by_some(conjs@, view_pred(implied_ors@[i as int])));
                }
            }
        }
        i = i + 1;
    }
    let env = Env { ctx, tabs, inputs, posmap };
    let cls = env_classes(&env, Ghost(db))?;
    proof {
        assert forall|k: int| 0 <= k < leaves@.len() implies
            leaf_ok(db, svals_view(env.ctx@), view_query(*leaves@[k]), #[trigger] &env.inputs@[k]) by {}
    }
    let subs = crate::agent::subqueries::subquery_plans::plan_subs_l(sf, &env, workers, dispatch, &all, &cls, leaves, Ghost(db));
    if !check_total(&env, &all, &subs, &cls, Ghost(db)) {
        return None;
    }
    let rs = crate::agent::subqueries::batched::deferred_exists::eval_block_d(&env, &all, subs, workers, dispatch, Ghost(db))?;
    proof {
        lemma_exact_drop_implied(db, &env, conjs@, all@, &rs);
        lemma_conjs_total_prefix(db, &env, conjs@, all@);
    }
    Some(rs)
}

/// The tuples of a FROM block: `tree` is a product tree, `conjs` the block's conjuncts and `qspec` the block query.
pub fn eval_block_q<'a>(fuel: u64, tree: &'a EQuery, conjs: Vec<&'a EPred>, ctx: &Vec<SVal<'a>>, tabs: &Tables,
    workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>, Ghost(qspec): Ghost<Query>) -> (r: Option<Src<'a>>)
    requires
        1 <= workers <= MAX_WORKERS,
        tables_ok(tabs, db),
        svals_ok(ctx@),
        fuel > 0,
        block_spec(qspec, view_query(*tree), conj_views(conjs@)),
    ensures
        r matches Some(s) ==> src_ok(db, tabs, ctx@, &s, qspec)
            && s.posmap@.len() == query_arity(db.schema, view_query(*tree)),
    decreases fuel, 0nat,
{
    let mut leaves: Vec<&'a EQuery> = Vec::new();
    collect_leaves(tree, &mut leaves);
    proof {
        assert(qviews(Seq::<&'a EQuery>::empty()) =~= Seq::<Query>::empty());
        assert(qviews(leaves@) =~= prod_leaves(view_query(*tree)));
    }
    let inputs = eval_leaves(fuel - 1, &leaves, ctx, tabs, workers, dispatch, Ghost(db))?;
    let posmap = make_posmap(&inputs, tabs, Ghost(db));
    if inputs.len() == 0 {
        return None;
    }
    let ghost lv = qviews(leaves@);
    proof {
        assert forall|j: int| 0 <= j < inputs@.len() implies leaf_ok(db, svals_view(ctx@), view_query(*leaves@[j]), #[trigger] &inputs@[j]) by {
            assert(lv[j] == view_query(*leaves@[j]));
        }
    }
    let rs = block_rows(fuel - 1, &leaves, &inputs, &posmap, &conjs, ctx, tabs, workers, dispatch, Ghost(db))?;
    proof {
        let env = Env { ctx, tabs, inputs: &inputs, posmap: &posmap };
        lemma_block_query(db, svals_view(ctx@), qspec, view_query(*tree), inputs@, lv, conj_views(conjs@));
        lemma_block_bag(db, &env, qspec, conj_views(conjs@), &rs);
        lemma_prefix_arity(db.schema, inputs@, lv, inputs@.len());
        assert(lv.take(inputs@.len() as int) =~= lv);
        lemma_tree_arity(db.schema, view_query(*tree));
    }
    Some(Src { inputs, posmap, rs })
}

/// The tuples of a FROM block given the leaves of its product tree `tree` (`qspec`: the block query). With
/// `need_rows`, `None` unless every input has a row. On success every input is its leaf's (of the leaf's arity).
pub fn eval_block_lv<'a>(fuel: u64, leaves: Vec<&'a EQuery>, conjs: Vec<&'a EPred>, ctx: &Vec<SVal<'a>>, tabs: &Tables,
    workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>, Ghost(tree): Ghost<Query>, Ghost(qspec): Ghost<Query>,
    need_rows: bool) -> (r: Option<Src<'a>>)
    requires
        1 <= workers <= MAX_WORKERS,
        tables_ok(tabs, db),
        svals_ok(ctx@),
        fuel > 0,
        qviews(leaves@) == prod_leaves(tree),
        block_spec(qspec, tree, conj_views(conjs@)),
    ensures
        r matches Some(s) ==> src_ok(db, tabs, ctx@, &s, qspec)
            && s.posmap@.len() == query_arity(db.schema, tree),
        r matches Some(s) ==> s.inputs@.len() == prod_leaves(tree).len()
            && (forall|k: int| 0 <= k < s.inputs@.len() ==> leaf_ok(db, svals_view(ctx@), #[trigger] prod_leaves(tree)[k], &s.inputs@[k]))
            && (forall|k: int| 0 <= k < s.inputs@.len() ==> input_width(#[trigger] &s.inputs@[k]) == query_arity(db.schema, prod_leaves(tree)[k]))
            && (need_rows ==> forall|k: int| 0 <= k < s.inputs@.len() ==> input_len(db, #[trigger] &s.inputs@[k]) > 0),
    decreases fuel, 0nat, 0nat,
{
    let inputs = eval_leaves(fuel - 1, &leaves, ctx, tabs, workers, dispatch, Ghost(db))?;
    let posmap = make_posmap(&inputs, tabs, Ghost(db));
    if inputs.len() == 0 {
        return None;
    }
    if need_rows {
        let env0 = Env { ctx, tabs, inputs: &inputs, posmap: &posmap };
        if !crate::agent::relations::tuple_lists::inputs_nonempty(&env0, Ghost(db)) {
            return None;
        }
    }
    let ghost lv = qviews(leaves@);
    proof {
        assert forall|j: int| 0 <= j < inputs@.len() implies leaf_ok(db, svals_view(ctx@), view_query(*leaves@[j]), #[trigger] &inputs@[j]) by {
            assert(lv[j] == view_query(*leaves@[j]));
        }
    }
    let rs = block_rows(fuel - 1, &leaves, &inputs, &posmap, &conjs, ctx, tabs, workers, dispatch, Ghost(db))?;
    proof {
        let env = Env { ctx, tabs, inputs: &inputs, posmap: &posmap };
        lemma_block_query(db, svals_view(ctx@), qspec, tree, inputs@, lv, conj_views(conjs@));
        lemma_block_bag(db, &env, qspec, conj_views(conjs@), &rs);
        lemma_prefix_arity(db.schema, inputs@, lv, inputs@.len());
        assert(lv.take(inputs@.len() as int) =~= lv);
        lemma_tree_arity(db.schema, tree);
        assert forall|k: int| 0 <= k < inputs@.len() implies leaf_ok(db, svals_view(ctx@), #[trigger] prod_leaves(tree)[k], &inputs@[k]) by {
            assert(lv[k] == view_query(*leaves@[k]));
        }
        assert forall|k: int| 0 <= k < inputs@.len() implies input_width(#[trigger] &inputs@[k]) == query_arity(db.schema, prod_leaves(tree)[k]) by {
            assert(lv[k] == view_query(*leaves@[k]));
        }
    }
    Some(Src { inputs, posmap, rs })
}

/// GROUP BY `keys` / `aggs` over `GROUP BY ik / ia` of `iin` when the one outer key is an aggregate column of the
/// inner GROUP BY and every outer aggregate is COUNT(*): the inner groups' values of that aggregate (no inner
/// relation, `dense_group_by::par_group_vals_own`), counted per value (`derived_table_counts::vals_count_group`). `None`: not this shape,
/// an input the fused scans take (a base table, a filtered base table or a projection), or a fast path that does not
/// apply (the caller then evaluates the query generally).
fn group_of_group<'a>(fuel: u64, keys: &'a Vec<EExpr>, aggs: &'a Vec<EAgg>, ik: &'a Vec<EExpr>, ia: &'a Vec<EAgg>,
    iin: &'a EQuery, ctx: &Vec<SVal<'a>>, tabs: &Tables, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>)
    -> (r: Option<MRel<'a>>)
    requires
        1 <= workers <= MAX_WORKERS,
        tables_ok(tabs, db),
        svals_ok(ctx@),
    ensures
        r matches Some(m) ==> {
            let iq = Query::GroupBy { keys: view_exprs(ik@), aggs: view_aggs(ia@), input: Box::new(view_query(*iin)) };
            &&& mrel_wf(&m)
            &&& m.width == keys@.len() + aggs@.len()
            &&& bag_ok(db, svals_view(ctx@), Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@), input: Box::new(iq) },
                    mrel_rows(&m))
        },
    decreases fuel, 2nat,
{
    if fuel == 0 {
        return None;
    }
    match iin {
        EQuery::Table(_) | EQuery::Project { .. } => {
            return None;
        },
        EQuery::Filter { input: t, .. } => match &**t {
            EQuery::Table(_) => {
                return None;
            },
            _ => {},
        },
        _ => {},
    }
    // the outer key: environment position nc + nk + jsel, aggregate jsel of the inner
    let nc = ctx.len();
    let nk = ik.len();
    if keys.len() != 1 || nk >= 0x1_0000 || nc >= 0x1_0000 {
        return None;
    }
    let i = match &keys[0] {
        EExpr::Col(i) => *i,
        _ => {
            return None;
        },
    };
    if i < nc + nk || i - nc - nk >= ia.len() {
        return None;
    }
    let jsel = i - nc - nk;
    let p = nk + jsel;
    if !crate::agent::aggregation::derived_table_counts::vals_shape(keys, aggs, nc, p) {
        return None;
    }
    let ghost iq = Query::GroupBy { keys: view_exprs(ik@), aggs: view_aggs(ia@), input: Box::new(view_query(*iin)) };
    proof {
        assert(svals_view(ctx@).len() == nc);
    }
    // the inner GROUP BY on the left key of an index LEFT JOIN: counted per left row, no pair list
    match iin {
        EQuery::LeftJoin { left, right, on } => {
            let ls = eval_src(fuel, left, ctx, tabs, workers, dispatch, Ghost(db))?;
            match crate::agent::aggregation::left_join_match_counts::lj_count_vals(ls, left, right, on, ik, ia, jsel, ctx, tabs, workers, dispatch,
                Ghost(db)) {
                Some(pair) => {
                    let (vals, g) = pair;
                    return crate::agent::aggregation::derived_table_counts::vals_count_group(nc, p, &vals, keys, aggs, Ghost(db), Ghost(svals_view(ctx@)),
                        Ghost(g@), Ghost(iq));
                },
                None => {},
            }
        },
        _ => {},
    }
    let s = eval_src(fuel, iin, ctx, tabs, workers, dispatch, Ghost(db))?;
    let Src { inputs, posmap, rs } = s;
    let env = Env { ctx, tabs, inputs: &inputs, posmap: &posmap };
    let (vals, Ghost(rows)) = crate::agent::aggregation::dense::dense_group_by::par_group_vals_own(&env, rs, ik, ia, jsel, workers, dispatch, Ghost(db),
        Ghost(view_query(*iin)))?;
    crate::agent::aggregation::derived_table_counts::vals_count_group(nc, p, &vals, keys, aggs, Ghost(db), Ghost(svals_view(ctx@)), Ghost(rows),
        Ghost(iq))
}

pub fn eval_q<'a>(fuel: u64, q: &'a EQuery, ctx: &Vec<SVal<'a>>, tabs: &Tables, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>) -> (r: Option<MRel<'a>>)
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
    match q {
        EQuery::Project { exprs, input } => {
            // columns of a grouped / aggregated input: its columns moved instead of evaluated per row
            let grouped = match &**input {
                EQuery::GroupBy { .. } | EQuery::Aggregate { .. } => true,
                _ => false,
            };
            if grouped {
                let m = eval_q(fuel - 1, input, ctx, tabs, workers, dispatch, Ghost(db))?;
                if check_cols(exprs, ctx.len(), m.width) {
                    let out = project_cols(m, exprs, ctx.len(), Ghost(db), Ghost(svals_view(ctx@)), Ghost(view_query(**input)));
                    return Some(out);
                }
                let s = mat_src(m, Ghost(db), Ghost(svals_view(ctx@)), Ghost(view_query(**input)));
                let env = Env { ctx, tabs, inputs: &s.inputs, posmap: &s.posmap };
                let m2 = project_src(&env, &s.rs, exprs, workers, dispatch, Ghost(db), Ghost(view_query(**input)))?;
                proof { crate::exec::ast::lemma_view_exprs_index(exprs@); }
                return Some(m2);
            }
            let s = eval_src(fuel - 1, input, ctx, tabs, workers, dispatch, Ghost(db))?;
            let env = Env { ctx, tabs, inputs: &s.inputs, posmap: &s.posmap };
            let m = project_src(&env, &s.rs, exprs, workers, dispatch, Ghost(db), Ghost(view_query(**input)))?;
            proof { crate::exec::ast::lemma_view_exprs_index(exprs@); }
            Some(m)
        },
        EQuery::GroupBy { keys, aggs, input } => {
            proof {
                crate::exec::ast::lemma_view_exprs_index(keys@);
                crate::exec::ast::lemma_view_aggs_index(aggs@);
            }
            // a base table with an optional WHERE: one fused scan (fused_scan_aggregation; on one worker only for many groups)
            match crate::agent::aggregation::scan::fused_scan_aggregation::fscan(&**input, ctx, tabs, Some(keys), aggs, workers, dispatch, Ghost(db)) {
                Some(m) => { return Some(m); },
                None => {},
            }
            // GROUP BY over a GROUP BY's aggregate column: the inner groups' values counted, no inner relation
            match &**input {
                EQuery::GroupBy { keys: ik, aggs: ia, input: iin } => {
                    match group_of_group(fuel - 1, keys, aggs, ik, ia, iin, ctx, tabs, workers, dispatch, Ghost(db)) {
                        Some(m) => { return Some(m); },
                        None => {},
                    }
                },
                _ => {},
            }
            // GROUP BY over a SELECT list: composed through the projection when possible
            match &**input {
                EQuery::Project { exprs, input: inner } => {
                    if !is_identity(exprs, ctx.len()) {
                        let s = eval_src(fuel - 1, inner, ctx, tabs, workers, dispatch, Ghost(db))?;
                        let m = crate::agent::aggregation::aggregation_routing::group_proj(s, ctx, tabs, Some(keys), aggs, exprs, workers, dispatch,
                            Ghost(db), Ghost(view_query(**inner)))?;
                        return Some(m);
                    }
                },
                _ => {},
            }
            // a two-input block whose GROUP BY keys are of its small input: eagerly aggregated in the fused scan
            match crate::agent::aggregation::eager_aggregation::ea_block(fuel - 1, input, keys, ctx, tabs, workers, dispatch, Ghost(db)) {
                Some(eb) => {
                    let env = Env { ctx, tabs, inputs: &eb.inputs, posmap: &eb.posmap };
                    match crate::agent::aggregation::eager_aggregation::ea_group(&env, &eb, keys, aggs, workers, dispatch, Ghost(db), Ghost(view_query(**input))) {
                        Some(m) => { return Some(m); },
                        None => {},
                    }
                },
                None => {},
            }
            let s = eval_src(fuel - 1, input, ctx, tabs, workers, dispatch, Ghost(db))?;
            let Src { inputs, posmap, rs } = s;
            let env = Env { ctx, tabs, inputs: &inputs, posmap: &posmap };
            let m = match crate::agent::aggregation::dense::dense_group_by::par_group_by_own(&env, rs, keys, aggs, workers, dispatch, Ghost(db),
                Ghost(view_query(**input))) {
                Ok(m) => m,
                Err(rs) => match crate::agent::aggregation::aggregation_routing::dgroup_block_own(&env, rs, Some(keys), aggs, workers, dispatch,
                    Ghost(db), Ghost(view_query(**input))) {
                    Ok(m) => m,
                    Err(rs) => eval_group_by(&env, &rs, keys, aggs, Ghost(db), Ghost(view_query(**input)))?,
                },
            };
            proof {
                crate::exec::ast::lemma_view_exprs_index(keys@);
                crate::exec::ast::lemma_view_aggs_index(aggs@);
            }
            Some(m)
        },
        EQuery::Aggregate { aggs, input } => {
            proof { crate::exec::ast::lemma_view_aggs_index(aggs@); }
            match crate::agent::aggregation::scan::fused_scan_aggregation::fscan(&**input, ctx, tabs, None, aggs, workers, dispatch, Ghost(db)) {
                Some(m) => { return Some(m); },
                None => {},
            }
            match &**input {
                EQuery::Project { exprs, input: inner } => {
                    if !is_identity(exprs, ctx.len()) {
                        let s = eval_src(fuel - 1, inner, ctx, tabs, workers, dispatch, Ghost(db))?;
                        let m = crate::agent::aggregation::aggregation_routing::group_proj(s, ctx, tabs, None, aggs, exprs, workers, dispatch,
                            Ghost(db), Ghost(view_query(**inner)))?;
                        return Some(m);
                    }
                },
                _ => {},
            }
            let s = eval_src(fuel - 1, input, ctx, tabs, workers, dispatch, Ghost(db))?;
            let Src { inputs, posmap, rs } = s;
            let env = Env { ctx, tabs, inputs: &inputs, posmap: &posmap };
            let m = match crate::agent::aggregation::dense::dense_group_by::par_aggregate_own(&env, rs, aggs, workers, dispatch, Ghost(db),
                Ghost(view_query(**input))) {
                Ok(m) => m,
                Err(rs) => match crate::agent::aggregation::aggregation_routing::dgroup_block_own(&env, rs, None, aggs, workers, dispatch, Ghost(db),
                    Ghost(view_query(**input))) {
                    Ok(m) => m,
                    Err(rs) => eval_aggregate(&env, &rs, aggs, Ghost(db), Ghost(view_query(**input)))?,
                },
            };
            proof { crate::exec::ast::lemma_view_aggs_index(aggs@); }
            Some(m)
        },
        EQuery::Distinct(input) => {
            let s = eval_src(fuel - 1, input, ctx, tabs, workers, dispatch, Ghost(db))?;
            let env = Env { ctx, tabs, inputs: &s.inputs, posmap: &s.posmap };
            let m = eval_distinct(&env, &s.rs, Ghost(db), Ghost(view_query(**input)))?;
            if m.width != s.posmap.len() {
                return None;
            }
            Some(m)
        },
        EQuery::Filter { .. } | EQuery::Product { .. } | EQuery::Table(_) | EQuery::LeftJoin { .. } => {
            let s = eval_src(fuel - 1, q, ctx, tabs, workers, dispatch, Ghost(db))?;
            let env = Env { ctx, tabs, inputs: &s.inputs, posmap: &s.posmap };
            materialize_src(&env, &s.rs, Ghost(db))
        },
    }
}

} // verus!
