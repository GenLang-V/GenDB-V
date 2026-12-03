//! Routing of GROUP BY and aggregation to the parallel computed-key path (`computed_key_group_by`): over the tuple list of a FROM
//! block, or through a SELECT list over one (`GroupBy(keys, aggs, Project(exprs, block))`) without materializing the
//! projection. Composition through the SELECT list needs every projected expression to have a compiled leaf
//! (`compiled_expressions::compile_leaf`) that exists on every full tuple (outer constants, stored columns, `EXTRACT(YEAR ..)` of a
//! stored date) or whose existence is checked per tuple by `computed_key_group_by` (compiled integer / numeric values): then every
//! projected expression evaluates without error on every tuple the path accepts, so the projection's outcome is the
//! rows the path aggregates. Otherwise the projection is materialized and the generic paths answer.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::exec::ast::*;
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS};
use crate::agent::values::sql_values::*;
use crate::agent::storage_access::base_tables::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::expressions::compiled_expressions::{
    NExpr, nx_spec, VLeaf, vl_val, vl_wf, nx_wf, nx_clone, leaves_ok, env_dom, env_rowf, gleaf_ok, compile_leaf,
    env_leaves
};
use crate::agent::aggregation::dense::computed_key_group_by::{dgroup, dagg};
use crate::agent::aggregation::count_distinct::count_distinct_by_sorting::cdgroup;
use crate::agent::aggregation::general_group_by::{eval_group_by, eval_aggregate};
use crate::agent::relations::tuple_lists::{ids_tuple, ids_len_ok, ids_same, copy_id_lists};
use crate::agent::relations::sources::{Src, src_ok, lemma_exprs_each, mat_src};
use crate::agent::expressions::projection::{lemma_project_link, project_src};

verus! {

/// The GROUP BY (`keys` given) or aggregation (no keys) of `av` over `input`.
pub open spec fn group_query(keys: Option<Seq<Expr>>, av: Seq<Agg>, input: Query) -> Query {
    match keys {
        Some(kv) => Query::GroupBy { keys: kv, aggs: av, input: Box::new(input) },
        None => Query::Aggregate { aggs: av, input: Box::new(input) },
    }
}

pub open spec fn kviews<'q>(keys: Option<&'q Vec<EExpr>>) -> Option<Seq<Expr>> {
    match keys {
        Some(k) => Some(view_exprs(k@)),
        None => None,
    }
}

pub open spec fn klen<'q>(keys: Option<&'q Vec<EExpr>>) -> nat {
    match keys {
        Some(k) => k@.len(),
        None => 0,
    }
}

// ------------------------------------------------------------------------------------------- SELECT-list rows

/// A full tuple with a value of every check is in the domain of the SELECT list's rows.
pub open spec fn checks_imply<'a, 'b>(db: Database, env: &Env<'a, 'b>, ges: Seq<Expr>, checks: Seq<NExpr>) -> bool {
    forall|t: Seq<u32>| #![trigger proj_dom(db, env, ges)(t)] full_tuple(db, env.inputs@, t)
        && (forall|x: int| 0 <= x < checks.len() ==> #[trigger] nx_spec(checks[x], t) is Some) ==> proj_dom(db, env, ges)(t)
}

pub open spec fn proj_vals<'a, 'b>(db: Database, env: &Env<'a, 'b>, ges: Seq<Expr>, t: Seq<u32>) -> Row {
    Seq::new(ges.len(), |j: int| eval_expr(db, env_row(db, env, t), ges[j])->Ok_0)
}

pub open spec fn proj_dom<'a, 'b>(db: Database, env: &Env<'a, 'b>, ges: Seq<Expr>) -> spec_fn(Seq<u32>) -> bool {
    |t: Seq<u32>| full_tuple(db, env.inputs@, t)
        && forall|j: int| 0 <= j < ges.len() ==> (#[trigger] eval_expr(db, env_row(db, env, t), ges[j])) is Ok
}

/// The rows a GROUP BY over the SELECT list reads: the outer context, then the projected values.
pub open spec fn proj_rowf<'a, 'b>(db: Database, env: &Env<'a, 'b>, ges: Seq<Expr>) -> spec_fn(Seq<u32>) -> Row {
    |t: Seq<u32>| svals_view(env.ctx@) + proj_vals(db, env, ges, t)
}

fn input_has_len<'a, 'b>(env: &Env<'a, 'b>, k: usize, len: usize, Ghost(db): Ghost<Database>) -> (b: bool)
    requires env_ok(env, db),
    ensures b ==> k < env.inputs@.len() && input_len(db, &env.inputs@[k as int]) == len,
{
    if k >= env.inputs.len() {
        return false;
    }
    proof {
        assert(input_wf(db, &env.inputs@[k as int]));
    }
    match &env.inputs[k] {
        Input::Base(t) => {
            proof {
                assert(table_ok(env.tabs, db, *t as int));
            }
            env.tabs.rows[*t] == len
        },
        Input::Mat(m) => m.len == len,
    }
}

pub open spec fn leaf_exists<'a>(db: Database, inputs: Seq<Input<'a>>, l: VLeaf<'a>, ne: NExpr) -> bool {
    forall|t: Seq<u32>| full_tuple(db, inputs, t) && #[trigger] nx_spec(ne, t) is Some ==> vl_val(l, t) is Some
}

proof fn lemma_col_exists<'a>(db: Database, inputs: Seq<Input<'a>>, l: VLeaf<'a>, k: usize, len: usize)
    requires
        k < inputs.len(),
        input_len(db, &inputs[k as int]) == len,
        (l matches VLeaf::Col { k: k2, col, len: l2 } && k2 == k && l2 == len)
            || (l matches VLeaf::Year { k: k2, col, len: l2 } && k2 == k && l2 == len)
            || (l matches VLeaf::Sub { k: k2, len: l2, .. } && k2 == k && l2 == len),
    ensures leaf_exists(db, inputs, l, NExpr::Const(0)),
{
    assert forall|t: Seq<u32>| full_tuple(db, inputs, t) && #[trigger] nx_spec(NExpr::Const(0), t) is Some implies
        vl_val(l, t) is Some by {
        assert(t[k as int] < input_len(db, &inputs[k as int]));
    }
}

/// The check that makes a leaf exist on a full tuple: a constant (none needed) or the leaf's compiled value
/// (`None`: the leaf may not exist).
fn leaf_check<'a, 'b>(env: &Env<'a, 'b>, l: &VLeaf<'a>, Ghost(db): Ghost<Database>) -> (r: Option<NExpr>)
    requires env_ok(env, db), vl_wf(*l),
    ensures
        r matches Some(ne) ==> nx_wf(ne),
        r matches Some(ne) ==> leaf_exists(db, env.inputs@, *l, ne),
{
    match l {
        VLeaf::No => None,
        VLeaf::Const(_) => {
            proof {
                assert forall|t: Seq<u32>| full_tuple(db, env.inputs@, t) && #[trigger] nx_spec(NExpr::Const(0), t) is Some
                    implies vl_val(*l, t) is Some by {}
            }
            assert(leaf_exists(db, env.inputs@, *l, NExpr::Const(0)));
            Some(NExpr::Const(0))
        },
        VLeaf::Col { k, col, len } => {
            if input_has_len(env, *k, *len, Ghost(db)) {
                proof { lemma_col_exists(db, env.inputs@, *l, *k, *len); }
                assert(leaf_exists(db, env.inputs@, *l, NExpr::Const(0)));
                assert(nx_wf(NExpr::Const(0)));
                Some(NExpr::Const(0))
            } else {
                None
            }
        },
        VLeaf::Year { k, col, len } => {
            if input_has_len(env, *k, *len, Ghost(db)) {
                proof { lemma_col_exists(db, env.inputs@, *l, *k, *len); }
                assert(leaf_exists(db, env.inputs@, *l, NExpr::Const(0)));
                assert(nx_wf(NExpr::Const(0)));
                Some(NExpr::Const(0))
            } else {
                None
            }
        },
        VLeaf::Sub { k, len, .. } => {
            if input_has_len(env, *k, *len, Ghost(db)) {
                proof { lemma_col_exists(db, env.inputs@, *l, *k, *len); }
                assert(leaf_exists(db, env.inputs@, *l, NExpr::Const(0)));
                assert(nx_wf(NExpr::Const(0)));
                Some(NExpr::Const(0))
            } else {
                None
            }
        },
        VLeaf::Num(ne, ty) => {
            let c = nx_clone(ne);
            proof {
                assert forall|t: Seq<u32>| full_tuple(db, env.inputs@, t) && #[trigger] nx_spec(c, t) is Some
                    implies vl_val(*l, t) is Some by {}
            }
            assert(leaf_exists(db, env.inputs@, *l, c));
            Some(c)
        },
    }
}

fn proj_leaf_one<'a, 'b>(env: &Env<'a, 'b>, e: &EExpr, base: &Vec<VLeaf<'a>>, Ghost(db): Ghost<Database>)
    -> (r: Option<(VLeaf<'a>, NExpr)>)
    requires env_ok(env, db), leaves_ok(env_dom(db, env), env_rowf(db, env), base@),
    ensures
        r matches Some((l, ck)) ==> vl_wf(l) && gleaf_ok(db, env_dom(db, env), env_rowf(db, env), view_expr(*e), l)
            && nx_wf(ck) && leaf_exists(db, env.inputs@, l, ck),
{
    let l = compile_leaf(e, base, Ghost(db), Ghost(env_dom(db, env)), Ghost(env_rowf(db, env)));
    let ck = leaf_check(env, &l, Ghost(db))?;
    Some((l, ck))
}

fn ctx_leaves<'a, 'b>(env: &Env<'a, 'b>) -> (lv: Vec<VLeaf<'a>>)
    ensures
        lv@.len() == env.ctx@.len(),
        forall|q: int| 0 <= q < env.ctx@.len() ==> #[trigger] lv@[q] == VLeaf::Const(env.ctx@[q]),
{
    let nc = env.ctx.len();
    let mut lv: Vec<VLeaf<'a>> = Vec::new();
    let mut i: usize = 0;
    while i < nc
        invariant
            nc == env.ctx@.len(),
            i <= nc,
            lv@.len() == i,
            forall|q: int| 0 <= q < i ==> #[trigger] lv@[q] == VLeaf::Const(env.ctx@[q]),
        decreases nc - i,
    {
        lv.push(VLeaf::Const(env.ctx[i]));
        i = i + 1;
    }
    lv
}

fn proj_list<'a, 'b>(env: &Env<'a, 'b>, exprs: &Vec<EExpr>, base: &Vec<VLeaf<'a>>, Ghost(db): Ghost<Database>)
    -> (r: Option<(Vec<VLeaf<'a>>, Vec<NExpr>)>)
    requires env_ok(env, db), leaves_ok(env_dom(db, env), env_rowf(db, env), base@),
    ensures
        r matches Some((pl, checks)) ==> {
            &&& pl@.len() == exprs@.len()
            &&& checks@.len() == exprs@.len()
            &&& forall|q: int| 0 <= q < exprs@.len() ==> vl_wf(#[trigger] pl@[q])
                    && gleaf_ok(db, env_dom(db, env), env_rowf(db, env), view_expr(exprs@[q]), pl@[q])
            &&& forall|q: int| 0 <= q < exprs@.len() ==> nx_wf(#[trigger] checks@[q]) && leaf_exists(db, env.inputs@, pl@[q], checks@[q])
        },
{
    let w = exprs.len();
    let mut pl: Vec<VLeaf<'a>> = Vec::new();
    let mut checks: Vec<NExpr> = Vec::new();
    let mut j: usize = 0;
    while j < w
        invariant
            env_ok(env, db),
            leaves_ok(env_dom(db, env), env_rowf(db, env), base@),
            w == exprs@.len(),
            j <= w,
            pl@.len() == j,
            checks@.len() == j,
            forall|q: int| 0 <= q < j ==> vl_wf(#[trigger] pl@[q])
                && gleaf_ok(db, env_dom(db, env), env_rowf(db, env), view_expr(exprs@[q]), pl@[q]),
            forall|q: int| 0 <= q < j ==> nx_wf(#[trigger] checks@[q]) && leaf_exists(db, env.inputs@, pl@[q], checks@[q]),
        decreases w - j,
    {
        let (l, ck) = match proj_leaf_one(env, &exprs[j], base, Ghost(db)) {
            Some(x) => x,
            None => { return None; },
        };
        pl.push(l);
        checks.push(ck);
        j = j + 1;
    }
    Some((pl, checks))
}

/// The leaves of the rows of a SELECT list over a block's tuples (the outer context, then one leaf per projected
/// expression) and one check per projected expression (`None`: some projected expression has no leaf).
#[verifier::spinoff_prover]
pub fn proj_leaves<'a, 'b>(env: &Env<'a, 'b>, exprs: &Vec<EExpr>, Ghost(db): Ghost<Database>)
    -> (r: Option<(Vec<VLeaf<'a>>, Vec<NExpr>)>)
    requires env_ok(env, db),
    ensures
        r matches Some((lv, checks)) ==> leaves_ok(proj_dom(db, env, view_exprs(exprs@)), proj_rowf(db, env, view_exprs(exprs@)), lv@),
        r matches Some((lv, checks)) ==> forall|c: int| 0 <= c < checks@.len() ==> nx_wf(#[trigger] checks@[c]),
        r matches Some((lv, checks)) ==> checks_imply(db, env, view_exprs(exprs@), checks@),
{
    hide(eval_expr);
    hide(leaves_ok);
    hide(gleaf_ok);
    hide(leaf_exists);
    let ghost ges = view_exprs(exprs@);
    proof {
        lemma_view_exprs_index(exprs@);
    }
    let base = env_leaves(env, Ghost(db));
    let (mut pl, checks) = proj_list(env, exprs, &base, Ghost(db))?;
    let mut lv = ctx_leaves(env);
    let ghost nc = env.ctx@.len() as int;
    let ghost lc = lv@;
    let ghost pv = pl@;
    lv.append(&mut pl);
    proof {
        assert(lv@ == lc + pv);
        assert forall|q: int| 0 <= q < nc implies #[trigger] lv@[q] == VLeaf::Const(env.ctx@[q]) by {
            assert(lv@[q] == lc[q]);
        }
        assert forall|q: int| 0 <= q < ges.len() implies vl_wf(#[trigger] lv@[nc + q])
            && gleaf_ok(db, env_dom(db, env), env_rowf(db, env), ges[q], lv@[nc + q]) by {
            assert(lv@[nc + q] == pv[q]);
        }
        assert forall|q: int| 0 <= q < ges.len() implies #[trigger] leaf_exists(db, env.inputs@, lv@[nc + q], checks@[q]) by {
            assert(lv@[nc + q] == pv[q]);
        }
        assert forall|q: int| 0 <= q < ges.len() implies #[trigger] gleaf_ok(db, env_dom(db, env), env_rowf(db, env), ges[q], lv@[nc + q]) by {
            assert(lv@[nc + q] == pv[q]);
        }
        lemma_proj_leaves_ok(db, env, ges, base@, lv@, nc);
        lemma_proj_checks(db, env, ges, lv@, checks@, nc);
    }
    Some((lv, checks))
}

proof fn lemma_proj_leaves_ok<'a, 'b>(db: Database, env: &Env<'a, 'b>, ges: Seq<Expr>, base: Seq<VLeaf<'a>>, lv: Seq<VLeaf<'a>>,
    nc: int)
    requires
        svals_ok(env.ctx@),
        nc == env.ctx@.len(),
        lv.len() == nc + ges.len(),
        forall|q: int| 0 <= q < nc ==> #[trigger] lv[q] == VLeaf::Const(env.ctx@[q]),
        forall|q: int| 0 <= q < ges.len() ==> vl_wf(#[trigger] lv[nc + q])
            && gleaf_ok(db, env_dom(db, env), env_rowf(db, env), ges[q], lv[nc + q]),
    ensures
        leaves_ok(proj_dom(db, env, ges), proj_rowf(db, env, ges), lv),
{
    hide(eval_expr);
    let c = svals_view(env.ctx@);
    let dom = proj_dom(db, env, ges);
    let rowf = proj_rowf(db, env, ges);
    let edom = env_dom(db, env);
    let erowf = env_rowf(db, env);
    assert forall|q: int| 0 <= q < lv.len() implies vl_wf(#[trigger] lv[q]) by {
        if q < nc {
            assert(svals_ok(env.ctx@));
        } else {
            assert(lv[nc + (q - nc)] == lv[q]);
        }
    }
    assert forall|q: int, t: Seq<u32>| 0 <= q < lv.len() && dom(t) && (#[trigger] vl_val(lv[q], t)) is Some implies
        q < rowf(t).len() && rowf(t)[q] == vl_val(lv[q], t)->Some_0 by {
        assert(rowf(t) == c + proj_vals(db, env, ges, t));
        if q < nc {
            assert(c[q] == env.ctx@[q]@);
        } else {
            let x = q - nc;
            assert(lv[nc + x] == lv[q]);
            assert(gleaf_ok(db, edom, erowf, ges[x], lv[nc + x]));
            assert(edom(t));
            assert(erowf(t) == env_row(db, env, t));
            assert(eval_expr(db, env_row(db, env, t), ges[x]) == Ok::<Val, SqlError>(vl_val(lv[q], t)->Some_0));
            assert(proj_vals(db, env, ges, t)[x] == vl_val(lv[q], t)->Some_0);
        }
    }
}

proof fn lemma_proj_checks<'a, 'b>(db: Database, env: &Env<'a, 'b>, ges: Seq<Expr>, lv: Seq<VLeaf<'a>>, checks: Seq<NExpr>, nc: int)
    requires
        checks.len() == ges.len(),
        lv.len() == nc + ges.len(),
        forall|q: int| 0 <= q < ges.len() ==> #[trigger] gleaf_ok(db, env_dom(db, env), env_rowf(db, env), ges[q], lv[nc + q]),
        forall|q: int| 0 <= q < ges.len() ==> #[trigger] leaf_exists(db, env.inputs@, lv[nc + q], checks[q]),
    ensures checks_imply(db, env, ges, checks),
{
    hide(eval_expr);
    let edom = env_dom(db, env);
    let erowf = env_rowf(db, env);
    assert forall|t: Seq<u32>| #![trigger proj_dom(db, env, ges)(t)] full_tuple(db, env.inputs@, t)
        && (forall|x: int| 0 <= x < checks.len() ==> #[trigger] nx_spec(checks[x], t) is Some) implies proj_dom(db, env, ges)(t) by {
        assert forall|x: int| 0 <= x < ges.len() implies (#[trigger] eval_expr(db, env_row(db, env, t), ges[x])) is Ok by {
            assert(nx_spec(checks[x], t) is Some);
            assert(leaf_exists(db, env.inputs@, lv[nc + x], checks[x]));
            assert(vl_val(lv[nc + x], t) is Some);
            assert(gleaf_ok(db, edom, erowf, ges[x], lv[nc + x]));
            assert(edom(t));
        }
    }
}

// ------------------------------------------------------------------------------------------- the routes

/// The aggregates are one `COUNT(DISTINCT ..)` (the `count_distinct_by_sorting` path).
fn one_count_distinct(aggs: &Vec<EAgg>) -> bool {
    if aggs.len() != 1 {
        return false;
    }
    match &aggs[0] {
        EAgg::DistinctAgg(inner) => match &**inner {
            EAgg::Count(_) => true,
            _ => false,
        },
        _ => false,
    }
}

/// Some aggregate is a `DISTINCT` one (the `count_distinct_with_aggregates` path when it is not the only aggregate).
fn some_distinct(aggs: &Vec<EAgg>) -> bool {
    let na = aggs.len();
    let mut j: usize = 0;
    while j < na
        invariant na == aggs@.len(), j <= na,
        decreases na - j,
    {
        match &aggs[j] {
            EAgg::DistinctAgg(_) => { return true; },
            _ => {},
        }
        j = j + 1;
    }
    false
}

proof fn lemma_ids_tuples<'a>(db: Database, inputs: Seq<Input<'a>>, rs: &RowSet, iv: Seq<Vec<u32>>)
    requires rowset_wf(db, inputs, rs), ids_same(iv, rs.ids@),
    ensures
        ids_len_ok(iv, rs.n as int),
        iv.len() == inputs.len(),
        forall|q: int| 0 <= q < rs.n ==> #[trigger] ids_tuple(iv, q) == src_tuple(rs, q),
{
    assert forall|k: int| 0 <= k < iv.len() implies (#[trigger] iv[k])@.len() == rs.n as int by {
        assert(iv[k]@ == rs.ids@[k]@);
    }
    assert forall|q: int| 0 <= q < rs.n implies #[trigger] ids_tuple(iv, q) == src_tuple(rs, q) by {
        assert forall|k: int| 0 <= k < iv.len() implies ids_tuple(iv, q)[k] == src_tuple(rs, q)[k] by {
            assert(iv[k]@ == rs.ids@[k]@);
        }
        assert(ids_tuple(iv, q) =~= src_tuple(rs, q));
    }
}

proof fn lemma_same_rowset<'a>(db: Database, inputs: Seq<Input<'a>>, rs: &RowSet, r2: &RowSet)
    requires rowset_wf(db, inputs, rs), ids_same(r2.ids@, rs.ids@), r2.n == rs.n,
    ensures rowset_wf(db, inputs, r2), src_rows(db, inputs, r2) == src_rows(db, inputs, rs),
{
    assert forall|q: int| 0 <= q < rs.n implies #[trigger] src_tuple(r2, q) == src_tuple(rs, q) by {
        assert forall|k: int| 0 <= k < r2.ids@.len() implies src_tuple(r2, q)[k] == src_tuple(rs, q)[k] by {
            assert(r2.ids@[k]@ == rs.ids@[k]@);
        }
        assert(src_tuple(r2, q) =~= src_tuple(rs, q));
    }
    assert forall|k: int| 0 <= k < inputs.len() implies (#[trigger] r2.ids@[k])@.len() == r2.n by {
        assert(r2.ids@[k]@ == rs.ids@[k]@);
    }
    assert(src_rows(db, inputs, r2) =~= src_rows(db, inputs, rs));
}

/// GROUP BY / aggregation over a block's tuple list through `computed_key_group_by` (`None`: not this path).
pub fn dgroup_block<'a, 'b>(env: &Env<'a, 'b>, rs: &RowSet, keys: Option<&'a Vec<EExpr>>, aggs: &'a Vec<EAgg>,
    workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>, Ghost(input): Ghost<Query>) -> (r: Option<MRel<'a>>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, rs),
        bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, rs)),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(m) ==> mrel_wf(&m) && m.width == klen(keys) + aggs@.len()
            && bag_ok(db, svals_view(env.ctx@), group_query(kviews(keys), view_aggs(aggs@), input), mrel_rows(&m)),
{
    let n = rs.n;
    if n == 0 || n >= NULL_ID as usize {
        return None;
    }
    let ghost c = svals_view(env.ctx@);
    let ghost rows = src_rows(db, env.inputs@, rs);
    let ghost dom = env_dom(db, env);
    let ghost rowf = env_rowf(db, env);
    let lv = env_leaves(env, Ghost(db));
    let ids = Arc::new(copy_id_lists(&rs.ids));
    let ghost iv = (*ids)@;
    let checks: Vec<NExpr> = Vec::new();
    proof {
        lemma_ids_tuples(db, env.inputs@, rs, iv);
        assert forall|q: int| 0 <= q < n implies c + rows[q] == rowf(#[trigger] ids_tuple(iv, q)) by {
            assert(ids_tuple(iv, q) == src_tuple(rs, q));
        }
        assert forall|q: int| 0 <= q < n implies tuple_ok(db, env.inputs@, #[trigger] ids_tuple(iv, q)) by {
            assert(ids_tuple(iv, q) == src_tuple(rs, q));
        }
        assert forall|t: Seq<u32>| #![trigger dom(t)] full_tuple(db, env.inputs@, t)
            && (forall|x: int| 0 <= x < checks@.len() ==> #[trigger] nx_spec(checks@[x], t) is Some) implies dom(t) by {}
    }
    match keys {
        Some(ks) => {
            if one_count_distinct(aggs) {
                cdgroup(env, n, &ids, ks, aggs, &lv, checks, workers, dispatch, Ghost(db), Ghost(dom), Ghost(rowf),
                    Ghost(rows), Ghost(input))
            } else if some_distinct(aggs) {
                crate::agent::aggregation::count_distinct::count_distinct_with_aggregates::cdmix(env, n, &ids, ks, aggs, &lv, checks, workers, dispatch, Ghost(db), Ghost(dom),
                    Ghost(rowf), Ghost(rows), Ghost(input))
            } else {
                dgroup(env, n, &ids, ks, aggs, &lv, checks, workers, dispatch, Ghost(db), Ghost(dom), Ghost(rowf),
                    Ghost(rows), Ghost(input))
            }
        },
        None => if some_distinct(aggs) {
            crate::agent::aggregation::count_distinct::count_distinct_with_aggregates::cdmix_agg(env, n, &ids, aggs, &lv, checks, workers, dispatch, Ghost(db), Ghost(dom),
                Ghost(rowf), Ghost(rows), Ghost(input))
        } else {
            dagg(env, n, &ids, aggs, &lv, checks, workers, dispatch, Ghost(db), Ghost(dom), Ghost(rowf), Ghost(rows),
                Ghost(input))
        },
    }
}

/// `dgroup_block` over an owned tuple list: its id lists move to the workers without a copy (`Err`: not this path,
/// the same tuple list back).
pub fn dgroup_block_own<'a, 'b>(env: &Env<'a, 'b>, rs: RowSet, keys: Option<&'a Vec<EExpr>>, aggs: &'a Vec<EAgg>,
    workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>, Ghost(input): Ghost<Query>)
    -> (r: Result<MRel<'a>, RowSet>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, &rs),
        bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, &rs)),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Ok(m) ==> mrel_wf(&m) && m.width == klen(keys) + aggs@.len()
            && bag_ok(db, svals_view(env.ctx@), group_query(kviews(keys), view_aggs(aggs@), input), mrel_rows(&m)),
        r matches Err(r2) ==> rowset_wf(db, env.inputs@, &r2)
            && bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, &r2)),
{
    let n = rs.n;
    if n == 0 || n >= NULL_ID as usize {
        return Err(rs);
    }
    let ghost c = svals_view(env.ctx@);
    let ghost rows = src_rows(db, env.inputs@, &rs);
    let ghost dom = env_dom(db, env);
    let ghost rowf = env_rowf(db, env);
    let lv = env_leaves(env, Ghost(db));
    let ghost oids = rs.ids@;
    let ids = Arc::new(rs.ids);
    let ghost iv = (*ids)@;
    let checks: Vec<NExpr> = Vec::new();
    proof {
        assert(ids_same(iv, oids));
        lemma_ids_tuples(db, env.inputs@, &rs, iv);
        assert forall|q: int| 0 <= q < n implies c + rows[q] == rowf(#[trigger] ids_tuple(iv, q)) by {
            assert(ids_tuple(iv, q) == src_tuple(&rs, q));
        }
        assert forall|q: int| 0 <= q < n implies tuple_ok(db, env.inputs@, #[trigger] ids_tuple(iv, q)) by {
            assert(ids_tuple(iv, q) == src_tuple(&rs, q));
        }
        assert forall|t: Seq<u32>| #![trigger dom(t)] full_tuple(db, env.inputs@, t)
            && (forall|x: int| 0 <= x < checks@.len() ==> #[trigger] nx_spec(checks@[x], t) is Some) implies dom(t) by {}
    }
    let res = match keys {
        Some(ks) => {
            if one_count_distinct(aggs) {
                cdgroup(env, n, &ids, ks, aggs, &lv, checks, workers, dispatch, Ghost(db), Ghost(dom), Ghost(rowf),
                    Ghost(rows), Ghost(input))
            } else if some_distinct(aggs) {
                crate::agent::aggregation::count_distinct::count_distinct_with_aggregates::cdmix(env, n, &ids, ks, aggs, &lv, checks, workers, dispatch, Ghost(db), Ghost(dom),
                    Ghost(rowf), Ghost(rows), Ghost(input))
            } else {
                dgroup(env, n, &ids, ks, aggs, &lv, checks, workers, dispatch, Ghost(db), Ghost(dom), Ghost(rowf),
                    Ghost(rows), Ghost(input))
            }
        },
        None => if some_distinct(aggs) {
            crate::agent::aggregation::count_distinct::count_distinct_with_aggregates::cdmix_agg(env, n, &ids, aggs, &lv, checks, workers, dispatch, Ghost(db), Ghost(dom),
                Ghost(rowf), Ghost(rows), Ghost(input))
        } else {
            dagg(env, n, &ids, aggs, &lv, checks, workers, dispatch, Ghost(db), Ghost(dom), Ghost(rowf), Ghost(rows),
                Ghost(input))
        },
    };
    match res {
        Some(m) => Ok(m),
        None => {
            let r2 = RowSet { n, ids: copy_id_lists(&*ids) };
            proof {
                lemma_same_rowset(db, env.inputs@, &rs, &r2);
            }
            Err(r2)
        },
    }
}

/// GROUP BY / aggregation over a SELECT list over a source (`Project(exprs, inner)`): through `computed_key_group_by` without
/// materializing the projection when its expressions compile to leaves, else over the materialized projection
/// (`None`: not handled here).
pub fn group_proj<'a>(src: Src<'a>, ctx: &Vec<SVal<'a>>, tabs: &Tables, keys: Option<&'a Vec<EExpr>>, aggs: &'a Vec<EAgg>,
    exprs: &'a Vec<EExpr>, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>, Ghost(inner): Ghost<Query>)
    -> (r: Option<MRel<'a>>)
    requires
        src_ok(db, tabs, ctx@, &src, inner),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(m) ==> mrel_wf(&m) && m.width == klen(keys) + aggs@.len()
            && bag_ok(db, svals_view(ctx@), group_query(kviews(keys), view_aggs(aggs@),
                Query::Project { exprs: view_exprs(exprs@), input: Box::new(inner) }), mrel_rows(&m)),
{
    let ghost c = svals_view(ctx@);
    let ghost ges = view_exprs(exprs@);
    let ghost pq = Query::Project { exprs: ges, input: Box::new(inner) };
    let Src { inputs, posmap, rs } = src;
    let env = Env { ctx, tabs, inputs: &inputs, posmap: &posmap };
    let ghost srows = src_rows(db, inputs@, &rs);
    let n = rs.n;
    proof {
        lemma_view_exprs_index(exprs@);
    }
    if n > 0 && n < NULL_ID as usize {
        match proj_leaves(&env, exprs, Ghost(db)) {
            Some((lv, checks)) => {
                let ghost dom = proj_dom(db, &env, ges);
                let ghost rowf = proj_rowf(db, &env, ges);
                let ghost rows = Seq::new(n as nat, |q: int| proj_vals(db, &env, ges, src_tuple(&rs, q)));
                let ghost oids = rs.ids@;
                let ids = Arc::new(rs.ids);
                let ghost iv = (*ids)@;
                proof {
                    assert(ids_same(iv, oids));
                    lemma_ids_tuples(db, inputs@, &rs, iv);
                    assert forall|q: int| 0 <= q < n implies c + rows[q] == rowf(#[trigger] ids_tuple(iv, q)) by {
                        assert(ids_tuple(iv, q) == src_tuple(&rs, q));
                    }
                    assert forall|q: int| 0 <= q < n implies tuple_ok(db, inputs@, #[trigger] ids_tuple(iv, q)) by {
                        assert(ids_tuple(iv, q) == src_tuple(&rs, q));
                    }
                }
                let res = match keys {
                    Some(ks) => {
                        if one_count_distinct(aggs) {
                            cdgroup(&env, n, &ids, ks, aggs, &lv, checks, workers, dispatch, Ghost(db), Ghost(dom),
                                Ghost(rowf), Ghost(rows), Ghost(pq))
                        } else if some_distinct(aggs) {
                            crate::agent::aggregation::count_distinct::count_distinct_with_aggregates::cdmix(&env, n, &ids, ks, aggs, &lv, checks, workers, dispatch, Ghost(db),
                                Ghost(dom), Ghost(rowf), Ghost(rows), Ghost(pq))
                        } else {
                            dgroup(&env, n, &ids, ks, aggs, &lv, checks, workers, dispatch, Ghost(db), Ghost(dom),
                                Ghost(rowf), Ghost(rows), Ghost(pq))
                        }
                    },
                    None => if some_distinct(aggs) {
                        crate::agent::aggregation::count_distinct::count_distinct_with_aggregates::cdmix_agg(&env, n, &ids, aggs, &lv, checks, workers, dispatch, Ghost(db),
                            Ghost(dom), Ghost(rowf), Ghost(rows), Ghost(pq))
                    } else {
                        dagg(&env, n, &ids, aggs, &lv, checks, workers, dispatch, Ghost(db), Ghost(dom), Ghost(rowf),
                            Ghost(rows), Ghost(pq))
                    },
                };
                match res {
                    Some(m) => {
                        proof {
                            // every tuple has every projected value: the projection's rows are `rows`
                            assert forall|q: int| 0 <= q < srows.len() implies
                                eval_exprs(db, c + srows[q], ges) == Ok::<Row, SqlError>(#[trigger] rows[q]) by {
                                let t = src_tuple(&rs, q);
                                assert(ids_tuple(iv, q) == t);
                                assert(dom(t));
                                assert(env_row(db, &env, t) == c + srows[q]);
                                assert forall|x: int| 0 <= x < ges.len() implies
                                    #[trigger] eval_expr(db, c + srows[q], ges[x]) == Ok::<Val, SqlError>(rows[q][x]) by {
                                    assert(eval_expr(db, env_row(db, &env, t), ges[x]) is Ok);
                                }
                                lemma_exprs_each(db, c + srows[q], ges, rows[q]);
                            }
                            lemma_project_link(db, c, inner, srows, ges, rows);
                        }
                        return Some(m);
                    },
                    None => {},
                }
                // not this path: the generic paths over the materialized projection
                let r2 = RowSet { n, ids: copy_id_lists(&*ids) };
                proof {
                    lemma_same_rowset(db, inputs@, &rs, &r2);
                }
                return group_mat(&env, &r2, keys, aggs, exprs, workers, dispatch, Ghost(db), Ghost(inner));
            },
            None => {},
        }
    }
    group_mat(&env, &rs, keys, aggs, exprs, workers, dispatch, Ghost(db), Ghost(inner))
}

fn group_mat<'a, 'b>(env: &Env<'a, 'b>, rs: &RowSet, keys: Option<&'a Vec<EExpr>>, aggs: &'a Vec<EAgg>,
    exprs: &'a Vec<EExpr>, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>, Ghost(inner): Ghost<Query>)
    -> (r: Option<MRel<'a>>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, rs),
        bag_ok(db, svals_view(env.ctx@), inner, src_rows(db, env.inputs@, rs)),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(m) ==> mrel_wf(&m) && m.width == klen(keys) + aggs@.len()
            && bag_ok(db, svals_view(env.ctx@), group_query(kviews(keys), view_aggs(aggs@),
                Query::Project { exprs: view_exprs(exprs@), input: Box::new(inner) }), mrel_rows(&m)),
{
    let ghost c = svals_view(env.ctx@);
    let ghost pq = Query::Project { exprs: view_exprs(exprs@), input: Box::new(inner) };
    let pm = project_src(env, rs, exprs, workers, dispatch, Ghost(db), Ghost(inner))?;
    let s = mat_src(pm, Ghost(db), Ghost(c), Ghost(pq));
    let env2 = Env { ctx: env.ctx, tabs: env.tabs, inputs: &s.inputs, posmap: &s.posmap };
    proof {
        lemma_view_aggs_index(aggs@);
    }
    match keys {
        Some(ks) => {
            proof {
                lemma_view_exprs_index(ks@);
            }
            match crate::agent::aggregation::dense::dense_group_by::par_group_by(&env2, &s.rs, ks, aggs, workers, dispatch, Ghost(db), Ghost(pq)) {
                Some(m) => Some(m),
                None => eval_group_by(&env2, &s.rs, ks, aggs, Ghost(db), Ghost(pq)),
            }
        },
        None => {
            match crate::agent::aggregation::dense::dense_group_by::par_aggregate(&env2, &s.rs, aggs, workers, dispatch, Ghost(db), Ghost(pq)) {
                Some(m) => Some(m),
                None => eval_aggregate(&env2, &s.rs, aggs, Ghost(db), Ghost(pq)),
            }
        },
    }
}

} // verus!
