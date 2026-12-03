//! Conjuncts with subqueries: per-conjunct precomputed answers (`Subs`, whose plan kinds are in
//! `planning/subquery_conjunct_plans`) and the conjunct evaluator `ev_conj` used by
//! FROM blocks. A plain conjunct is evaluated by `row_evaluation::ev_pred`; a precomputed one (an uncorrelated subquery
//! evaluated once, or a correlated one decorrelated into a lookup) answers every full tuple of the block.
//!
//! Plans (`plan_subs`), for a block with outer context length `c` and row width `W`:
//! - an uncorrelated subquery (no column reference in `[c, c + W)`, `column_references::query_avoids`) is evaluated once in the
//!   context `ctx ++ W NULLs` (locality, `engine_link::locality`): EXISTS / NOT EXISTS become a constant, `e IN (q)` /
//!   `e NOT IN (q)` of an integer `e` a dense integer set probed per tuple, `a op (q)` a comparison with a constant;
//! - a correlated `[NOT] EXISTS ([SELECT cols] WHERE inner = outer AND rest)` evaluates the inner block once with
//!   the rest and probes the outer key in the set of inner keys (`InSet`);
//! - with further comparisons of an inner and an outer column (residuals), the inner rows are indexed by key and
//!   each tuple walks the rows of its key checking the residuals (`Semi`);
//! - `a op (SELECT [e(]aggs[)] WHERE inner keys = outer keys AND rest)` groups the inner block on its keys once and
//!   looks the outer keys up (an absent key gets the aggregate over no rows) (`Lookup`);
//! - lazy plans, tried first, when the inner FROM is one base table whose key column of the (first) correlation
//!   equality has a key index (`Tables::ix`): nothing is precomputed; per tuple the rows of the outer key's index
//!   bucket are walked in table order, checking the residual comparisons of inner and outer columns and the
//!   uncorrelated conjuncts (`IxSemi` for `[NOT] EXISTS`, `IxAgg` for `a op (SELECT [k *] agg ...)` with one
//!   aggregate whose argument class bounds its value, so the comparison is total).
//!   Lazy scans have a typed form when their residual columns and rest are integer-family columns and constants
//!   (`TyScan`, `typed_column_reads`). After planning, `candidate_row_answers::add_pres` precomputes the answers of typed lazy plans for the
//!   candidate rows of the one base input their outer values come from (EXISTS on worker tasks when `workers > 1`,
//!   COUNT / SUM / AVG on worker tasks, MIN / MAX serially), stored in the plan's `pre`; other rows stay lazy.
//! - `a op (SELECT [k *] agg ...)` with one aggregate over a multi-table inner block and one correlation equality: the
//!   inner block is materialized once and indexed by its key; per tuple the rows of the outer key are aggregated
//!   (`MAgg`, `indexed_correlated_aggregates`), instead of a GROUP BY over the whole inner block (`Lookup`, still the fallback).
//! Every plan is proved to give the conjunct's SQL outcome (`spec::eval::eval_pred`) on every full tuple, and to be
//! total there; anything else stays `Plain`.
use std::sync::Arc;
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::scalar::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::exec::ast::*;
use crate::agent::values::sql_values::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::expressions::row_evaluation::*;
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS};
use crate::agent::execution::query_evaluator::eval_q;
use crate::agent::planning::column_references::{query_avoids, pred_avoids, skip_range};
use crate::agent::relations::from_block_shape::{block_spec, collect_conjs};
use crate::engine_link::classes::{VClass, VKind, Errs, ExprInfo, row_in, in_class, expr_info, comparable, const_class};
use crate::engine_link::classes_exec::expr_info_exec;
use crate::engine_link::classes_exec_ops::{const_class_exec, comparable_exec};
use crate::engine_link::classes_values::{lemma_const_class, lemma_comparable};
use crate::engine_link::classes_sound::lemma_expr_sound;
use crate::engine_link::locality::{Reads, env_agree, db_agree, col_read_ok, query_reads, pred_reads, expr_reads, lemma_query_local};
use crate::engine_link::bag::lemma_bag_contains;
use crate::engine_link::decorrelate::{lemma_in_semi, lemma_in_exact, in_match, in_rows_ok};
use crate::bridge::equality::same_exact_type;
use crate::gendb_entry::schema_exec::schema_exec;
use crate::link::join::keep;
use crate::spec::relation::{agg_value, agg_row, group_members, collect};
use crate::agent::storage_access::key_indexes::*;
use crate::agent::storage_access::base_tables::{tables_ok, table_ok, cell, table_width};
use crate::flat_tables::TABLE_COUNT;
use crate::schema::schema_spec;
use crate::spec::numeric::{pow10, abs, sign, max_nat, num_add_coeff, num_in_range, lemma_pow10_positive, lemma_pow10_monotone, lemma_num_in_range_small};
use crate::spec::limits::numeric_int_digits_max;
use crate::spec::int::{IntKind, int_in_range};
use crate::spec::relation::{count_non_null, int_sum, num_sum};
use crate::agent::storage_access::typed_column_reads::*;
use crate::agent::aggregation::general_group_by::{inc_i64, sum_step, ext_step};
use crate::agent::planning::subquery_conjunct_plans::{
    AggPre, IntSet, IxAggPlan, IxScan, KeyIndex, Lookup, NONE_IX, Resid, SemiPre, SubEntry, Subs, TyScan, agg_pre_ok,
    args_of_rows, build_set, cmp3, cmp_const_ok, conjs_true, entry_total, group_hit, in_chain, in_set_ok, ix_args,
    ix_has, ixagg_ok, ixagg_scalar, ixsemi_ok, key_is, key_resid, key_val, kix_wf, lookup_ok, lookup_wf, mul_scalar,
    res_wf, resid_cmps_true, rest_true, scan_match, scan_row_ok, scan_wf, semi_good, semi_has, semi_match, semi_ok,
    semi_pre_ok, set_has, sub_entry_ok, subs_ok, ty_ok, ty_parts_ok, vals_has
};
use crate::agent::aggregation::dense::dense_group_by::having_view;
use crate::agent::aggregation::having_recognition::{having_cmp, scalar_of};

verus! {

// ------------------------------------------------------------------------------------------- integer sets

/// Largest key range of a chained key index (four bytes per value of the range).
pub const KIX_RANGE_MAX: i128 = 0x1000_0000;

pub fn set_contains(s: &IntSet, x: i64) -> (r: bool)
    ensures r == set_has(*s, x as int),
{
    if x < s.lo {
        return false;
    }
    let d: i128 = x as i128 - s.lo as i128;
    let b: &Vec<bool> = &*s.bits;
    if d >= b.len() as i128 {
        return false;
    }
    b[d as usize]
}

// ------------------------------------------------------------------------------------------- plans

// ------------------------------------------------------------------------------------------- locality

/// The context of an uncorrelated evaluation: the outer context, then NULL for every position of the block's row.
pub open spec fn null_ctx_ok<'a, 'b>(env: &Env<'a, 'b>, ctx2: Seq<SVal<'a>>) -> bool {
    &&& ctx2.len() == env.ctx@.len() + env.posmap@.len()
    &&& svals_ok(ctx2)
    &&& forall|i: int| 0 <= i < env.ctx@.len() ==> ctx2[i] == env.ctx@[i]
    &&& forall|i: int| env.ctx@.len() <= i < ctx2.len() ==> (#[trigger] ctx2[i]) is Null
}

pub open spec fn outer_reads<'a, 'b>(env: &Env<'a, 'b>) -> Reads {
    skip_range(env.ctx@.len() as nat, (env.ctx@.len() + env.posmap@.len()) as nat)
}

pub fn null_ctx<'a, 'b>(env: &Env<'a, 'b>) -> (r: Vec<SVal<'a>>)
    requires svals_ok(env.ctx@),
    ensures null_ctx_ok(env, r@),
{
    let c = env.ctx.len();
    let w = env.posmap.len();
    let mut r: Vec<SVal<'a>> = Vec::new();
    let mut i: usize = 0;
    while i < c
        invariant
            c == env.ctx@.len(),
            svals_ok(env.ctx@),
            i <= c,
            r@.len() == i,
            forall|j: int| 0 <= j < i ==> r@[j] == env.ctx@[j],
        decreases c - i,
    {
        r.push(env.ctx[i]);
        i = i + 1;
    }
    let mut k: usize = 0;
    while k < w
        invariant
            c == env.ctx@.len(),
            w == env.posmap@.len(),
            k <= w,
            r@.len() == c + k,
            forall|j: int| 0 <= j < c ==> r@[j] == env.ctx@[j],
            forall|j: int| c <= j < r@.len() ==> (#[trigger] r@[j]) is Null,
        decreases w - k,
    {
        r.push(SVal::Null);
        k = k + 1;
    }
    proof {
        assert forall|j: int| 0 <= j < r@.len() implies sval_ok(#[trigger] r@[j]) by {
            if j < c {
                assert(sval_ok(env.ctx@[j]));
            }
        }
    }
    r
}

proof fn lemma_full_ok<'a>(db: Database, inputs: Seq<Input<'a>>, tup: Seq<u32>)
    requires full_tuple(db, inputs, tup),
    ensures tuple_ok(db, inputs, tup),
{
    assert forall|k: int| 0 <= k < inputs.len() implies (#[trigger] tup[k] == NULL_ID || tup[k] < input_len(db, &inputs[k])) by {
        assert(tup[k] < input_len(db, &inputs[k]));
    }
}

pub proof fn lemma_row_agree<'a, 'b>(db: Database, env: &Env<'a, 'b>, tup: Seq<u32>, ctx2: Seq<SVal<'a>>)
    requires
        env_ok(env, db),
        full_tuple(db, env.inputs@, tup),
        null_ctx_ok(env, ctx2),
    ensures
        env_row(db, env, tup).len() == ctx2.len(),
        env_agree(env_row(db, env, tup), svals_view(ctx2), outer_reads(env)),
        db_agree(db, db, outer_reads(env)),
{
    lemma_full_ok(db, env.inputs@, tup);
    lemma_tuple_row_k(db, env.inputs@, tup, env.inputs@.len());
    let row = env_row(db, env, tup);
    let r = outer_reads(env);
    let c = env.ctx@.len();
    assert forall|i: int| 0 <= i < row.len() && col_read_ok(i as nat, r) implies #[trigger] row[i] == svals_view(ctx2)[i] by {
        assert(i < c);
        assert(row[i] == svals_view(env.ctx@)[i]);
        assert(ctx2[i] == env.ctx@[i]);
    }
}

pub proof fn lemma_once<'a, 'b>(db: Database, env: &Env<'a, 'b>, tup: Seq<u32>, ctx2: Seq<SVal<'a>>, q: Query)
    requires
        env_ok(env, db),
        full_tuple(db, env.inputs@, tup),
        null_ctx_ok(env, ctx2),
        query_reads(q, outer_reads(env)),
    ensures
        eval_query(db, env_row(db, env, tup), q) == eval_query(db, svals_view(ctx2), q),
{
    lemma_row_agree(db, env, tup, ctx2);
    lemma_query_local(db, db, env_row(db, env, tup), svals_view(ctx2), q, outer_reads(env));
}

// ------------------------------------------------------------------------------------------- uncorrelated subqueries

pub open spec fn exists_view(q: Query, neg: bool) -> Pred {
    if neg { Pred::Not(Box::new(Pred::Exists(Box::new(q)))) } else { Pred::Exists(Box::new(q)) }
}

pub open spec fn in_view(e: Expr, q: Query, neg: bool) -> Pred {
    let p = Pred::AnyCmp { op: CmpOp::Eq, e, q: Box::new(q) };
    if neg { Pred::Not(Box::new(p)) } else { p }
}

pub open spec fn cmp_view(op: CmpOp, a: Expr, q: Query, flip: bool) -> Pred {
    if flip {
        Pred::Cmp { op, a: Expr::Subquery(Box::new(q)), b: a }
    } else {
        Pred::Cmp { op, a, b: Expr::Subquery(Box::new(q)) }
    }
}

/// An uncorrelated EXISTS / NOT EXISTS: one evaluation, a constant.
fn plan_exists_once<'a, 'b>(fuel: u64, env: &Env<'a, 'b>, workers: usize, dispatch: &mut Dispatch, q: &'a EQuery, neg: bool, ctx2: &Vec<SVal<'a>>,
    Ghost(db): Ghost<Database>, Ghost(p): Ghost<Pred>) -> (e: SubEntry<'a>)
    requires
        1 <= workers <= MAX_WORKERS,
        env_ok(env, db),
        null_ctx_ok(env, ctx2@),
        query_reads(view_query(*q), outer_reads(env)),
        p == exists_view(view_query(*q), neg),
    ensures
        sub_entry_ok(db, env, p, e),
        entry_total(db, env, p, e),
    decreases fuel, 0nat,
{
    if fuel == 0 {
        return SubEntry::Plain;
    }
    let m = match eval_q(fuel - 1, q, ctx2, env.tabs, workers, dispatch, Ghost(db)) {
        Some(m) => m,
        None => { return SubEntry::Plain; },
    };
    let has = m.len > 0;
    let t = if has != neg { Truth::True } else { Truth::False };
    proof {
        let rows = eval_query(db, svals_view(ctx2@), view_query(*q))->Ok_0;
        rows.to_multiset_ensures();
        mrel_rows(&m).to_multiset_ensures();
        assert(rows.len() == m.len);
        assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) implies
            #[trigger] eval_pred(db, env_row(db, env, tup), p) == Ok::<Truth, SqlError>(t) by {
            lemma_once(db, env, tup, ctx2@, view_query(*q));
            let ex = Pred::Exists(Box::new(view_query(*q)));
            assert(eval_pred(db, env_row(db, env, tup), ex) == Ok::<Truth, SqlError>(truth_of(has)));
        }
    }
    SubEntry::Const(t)
}

fn int_column<'a>(m: &MRel<'a>) -> (r: Option<Vec<i64>>)
    requires mrel_wf(m), m.width >= 1,
    ensures
        r matches Some(vals) ==> vals@.len() == m.len
            && forall|k: int| 0 <= k < m.len ==> (#[trigger] m.cols@[0]@[k])@ == Val::Int(vals@[k] as int),
{
    let n = m.len;
    let mut vals: Vec<i64> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            mrel_wf(m),
            m.width >= 1,
            n == m.len,
            i <= n,
            vals@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] m.cols@[0]@[k])@ == Val::Int(vals@[k] as int),
        decreases n - i,
    {
        proof { assert(m.cols@[0]@.len() == m.len); }
        match m.cols[0][i] {
            SVal::Int(x) => { vals.push(x); },
            _ => { return None; },
        }
        i = i + 1;
    }
    Some(vals)
}

fn int_total<'a>(cls: &Vec<VClass>, e: &'a EExpr) -> (r: Option<ExprInfo>)
    ensures
        r matches Some(info) ==> expr_info(crate::schema::schema_spec(), cls@, view_expr(*e)) == Some(info)
            && info.errs is Never && info.cls.kind is Int && !info.cls.nullable,
{
    let sch = schema_exec();
    let info = expr_info_exec(&sch, cls, e)?;
    let ok = match (info.errs, info.cls.kind) {
        (Errs::Never, VKind::Int { .. }) => !info.cls.nullable,
        _ => false,
    };
    if ok { Some(info) } else { None }
}

pub fn total_info<'a>(cls: &Vec<VClass>, e: &'a EExpr) -> (r: Option<ExprInfo>)
    ensures
        r matches Some(info) ==> expr_info(crate::schema::schema_spec(), cls@, view_expr(*e)) == Some(info)
            && info.errs is Never,
{
    let sch = schema_exec();
    let info = expr_info_exec(&sch, cls, e)?;
    match info.errs {
        Errs::Never => Some(info),
        _ => None,
    }
}

proof fn lemma_in_tuple<'a, 'b>(db: Database, env: &Env<'a, 'b>, tup: Seq<u32>, ctx2: Seq<SVal<'a>>, cls: Seq<VClass>,
    e: EExpr, q: Query, neg: bool, info: ExprInfo, m: &MRel<'a>, vals: Seq<i64>, set: IntSet)
    requires
        env_ok(env, db),
        full_tuple(db, env.inputs@, tup),
        null_ctx_ok(env, ctx2),
        query_reads(q, outer_reads(env)),
        row_in(env_row(db, env, tup), cls),
        expr_info(db.schema, cls, view_expr(e)) == Some(info),
        info.errs is Never, info.cls.kind is Int, !info.cls.nullable,
        mrel_wf(m), m.width >= 1,
        bag_ok(db, svals_view(ctx2), q, mrel_rows(m)),
        vals.len() == m.len,
        forall|k: int| 0 <= k < m.len ==> (#[trigger] m.cols@[0]@[k])@ == Val::Int(vals[k] as int),
        forall|x: int| set_has(set, x) == vals_has(vals, vals.len() as int, x),
    ensures
        in_set_ok(db, env_row(db, env, tup), in_view(view_expr(e), q, neg), e, set, neg),
{
    let row = env_row(db, env, tup);
    lemma_once(db, env, tup, ctx2, q);
    let rows = eval_query(db, row, q)->Ok_0;
    let mrows = mrel_rows(m);
    lemma_expr_sound(db, row, cls, view_expr(e));
    let v = eval_expr(db, row, view_expr(e))->Ok_0;
    assert(in_class(v, info.cls));
    let x = v->Int_0;
    assert forall|j: int| 0 <= j < rows.len() implies (#[trigger] rows[j]).len() >= 1 && !(rows[j][0] is Null)
        && compare(v, rows[j][0]) is Some && same_exact_type(v, rows[j][0]) by {
        let i = lemma_bag_contains(mrows, rows, j);
        assert(mrows[i] == mrel_row(m, i));
        assert(mrel_row(m, i)[0] == m.cols@[0]@[i]@);
    }
    assert(in_rows_ok(v, rows));
    lemma_in_semi(db, row, view_expr(e), q, v, rows);
    assert forall|j: int| 0 <= j < rows.len() implies same_exact_type(v, #[trigger] rows[j][0]) by {}
    lemma_in_exact(v, rows);
    if vals_has(vals, vals.len() as int, x) {
        let i = choose|i: int| 0 <= i < vals.len() as int && #[trigger] vals[i] as int == x;
        let j = lemma_bag_contains(rows, mrows, i);
        assert(mrows[i] == mrel_row(m, i));
        assert(mrel_row(m, i)[0] == m.cols@[0]@[i]@);
        assert(rows[j][0] == v);
    }
    if exists|j: int| 0 <= j < rows.len() && #[trigger] rows[j][0] == v {
        let j = choose|j: int| 0 <= j < rows.len() && #[trigger] rows[j][0] == v;
        let i = lemma_bag_contains(mrows, rows, j);
        assert(mrows[i] == mrel_row(m, i));
        assert(mrel_row(m, i)[0] == m.cols@[0]@[i]@);
        assert(vals[i] as int == x);
    }
    assert(in_match(v, rows) == vals_has(vals, vals.len() as int, x));
}

/// An uncorrelated `e IN (q)` / `e NOT IN (q)` of an integer `e`: the subquery's values as a dense set.
fn plan_in_once<'a, 'b>(fuel: u64, env: &Env<'a, 'b>, workers: usize, dispatch: &mut Dispatch, e: &'a EExpr, q: &'a EQuery, neg: bool, ctx2: &Vec<SVal<'a>>,
    cls: &Vec<VClass>, Ghost(db): Ghost<Database>, Ghost(p): Ghost<Pred>) -> (r: SubEntry<'a>)
    requires
        1 <= workers <= MAX_WORKERS,
        env_ok(env, db),
        null_ctx_ok(env, ctx2@),
        query_reads(view_query(*q), outer_reads(env)),
        forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==> #[trigger] row_in(env_row(db, env, tup), cls@),
        p == in_view(view_expr(*e), view_query(*q), neg),
    ensures
        sub_entry_ok(db, env, p, r),
        entry_total(db, env, p, r),
    decreases fuel, 0nat,
{
    if fuel == 0 {
        return SubEntry::Plain;
    }
    let info = match int_total(cls, e) {
        Some(i) => i,
        None => { return SubEntry::Plain; },
    };
    match grouped_in_set(fuel - 1, q, ctx2, env.tabs, workers, dispatch, Ghost(db)) {
        Some(set) => {
            proof {
                assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) implies
                    #[trigger] in_set_ok(db, env_row(db, env, tup), p, *e, set, neg) by {
                    lemma_in_rows(db, env, tup, ctx2@, cls@, *e, view_query(*q), neg, info, set);
                }
                assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) implies
                    #[trigger] eval_pred(db, env_row(db, env, tup), p) is Ok by {
                    assert(in_set_ok(db, env_row(db, env, tup), p, *e, set, neg));
                }
            }
            return SubEntry::InSet { key: e, set, neg };
        },
        None => {},
    }
    // A projected integer column of a FROM source: its cells at the source's rows (`in_subquery_sets`).
    match crate::agent::subqueries::in_subquery_sets::block_in_set(fuel - 1, q, ctx2, env.tabs, workers, dispatch, Ghost(db)) {
        Some(set) => {
            proof {
                assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) implies
                    #[trigger] in_set_ok(db, env_row(db, env, tup), p, *e, set, neg) by {
                    lemma_in_rows(db, env, tup, ctx2@, cls@, *e, view_query(*q), neg, info, set);
                }
                assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) implies
                    #[trigger] eval_pred(db, env_row(db, env, tup), p) is Ok by {
                    assert(in_set_ok(db, env_row(db, env, tup), p, *e, set, neg));
                }
            }
            return SubEntry::InSet { key: e, set, neg };
        },
        None => {},
    }
    let m = match eval_q(fuel - 1, q, ctx2, env.tabs, workers, dispatch, Ghost(db)) {
        Some(m) => m,
        None => { return SubEntry::Plain; },
    };
    if m.width < 1 {
        return SubEntry::Plain;
    }
    let vals = match int_column(&m) {
        Some(v) => v,
        None => { return SubEntry::Plain; },
    };
    let set = match build_set(&vals) {
        Some(s) => s,
        None => { return SubEntry::Plain; },
    };
    proof {
        assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) implies
            #[trigger] in_set_ok(db, env_row(db, env, tup), p, *e, set, neg) by {
            lemma_in_tuple(db, env, tup, ctx2@, cls@, *e, view_query(*q), neg, info, &m, vals@, set);
        }
        assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) implies
            #[trigger] eval_pred(db, env_row(db, env, tup), p) is Ok by {
            assert(in_set_ok(db, env_row(db, env, tup), p, *e, set, neg));
        }
    }
    SubEntry::InSet { key: e, set, neg }
}

// ------------------------------------------------------------------------------------------- IN over a grouped subquery

/// The rows of an `IN` subquery have an integer first column whose values are exactly the set's members.
pub open spec fn rows_set_ok(rows: Seq<Row>, set: IntSet) -> bool {
    &&& forall|j: int| 0 <= j < rows.len() ==> (#[trigger] rows[j]).len() >= 1 && rows[j][0] is Int
    &&& forall|x: int| set_has(set, x) == exists|j: int| 0 <= j < rows.len() && #[trigger] rows[j][0] == Val::Int(x)
}

proof fn lemma_in_rows<'a, 'b>(db: Database, env: &Env<'a, 'b>, tup: Seq<u32>, ctx2: Seq<SVal<'a>>, cls: Seq<VClass>,
    e: EExpr, q: Query, neg: bool, info: ExprInfo, set: IntSet)
    requires
        env_ok(env, db),
        full_tuple(db, env.inputs@, tup),
        null_ctx_ok(env, ctx2),
        query_reads(q, outer_reads(env)),
        row_in(env_row(db, env, tup), cls),
        expr_info(db.schema, cls, view_expr(e)) == Some(info),
        info.errs is Never, info.cls.kind is Int, !info.cls.nullable,
        eval_query(db, svals_view(ctx2), q) is Ok,
        rows_set_ok(eval_query(db, svals_view(ctx2), q)->Ok_0, set),
    ensures
        in_set_ok(db, env_row(db, env, tup), in_view(view_expr(e), q, neg), e, set, neg),
{
    let row = env_row(db, env, tup);
    lemma_once(db, env, tup, ctx2, q);
    let rows = eval_query(db, row, q)->Ok_0;
    lemma_expr_sound(db, row, cls, view_expr(e));
    let v = eval_expr(db, row, view_expr(e))->Ok_0;
    assert(in_class(v, info.cls));
    let x = v->Int_0;
    assert forall|j: int| 0 <= j < rows.len() implies (#[trigger] rows[j]).len() >= 1 && !(rows[j][0] is Null)
        && compare(v, rows[j][0]) is Some && same_exact_type(v, rows[j][0]) by {
    }
    assert(in_rows_ok(v, rows));
    lemma_in_semi(db, row, view_expr(e), q, v, rows);
    assert forall|j: int| 0 <= j < rows.len() implies same_exact_type(v, #[trigger] rows[j][0]) by {}
    lemma_in_exact(v, rows);
    assert(v == Val::Int(x));
    assert(in_match(v, rows) == set_has(set, x));
}

proof fn lemma_key_project(db: Database, c: Row, krows: Seq<Row>, kc: nat, p: int, w: int)
    requires
        kc == c.len() + p,
        0 <= p < w,
        forall|j: int| 0 <= j < krows.len() ==> (#[trigger] krows[j]).len() == w,
    ensures
        collect(crate::exec::relational::domain::project_results(db, c, krows, seq![Expr::Col(kc)]))
            == Ok::<Relation, SqlError>(Seq::new(krows.len(), |j: int| seq![krows[j][p]])),
{
    let es = seq![Expr::Col(kc)];
    let rs = crate::exec::relational::domain::project_results(db, c, krows, es);
    let outs = Seq::new(krows.len(), |j: int| seq![krows[j][p]]);
    assert forall|j: int| 0 <= j < rs.len() implies #[trigger] rs[j] == Ok::<Row, SqlError>(outs[j]) by {
        let env = c + krows[j];
        let er = expr_results(db, env, es);
        lemma_expr_results_index(db, env, es);
        assert(env[kc as int] == krows[j][p]);
        assert(er[0] == Ok::<Val, SqlError>(krows[j][p]));
        crate::bridge::collect::lemma_collect_all(er, seq![krows[j][p]]);
    }
    crate::bridge::collect::lemma_collect_all(rs, outs);
}

proof fn lemma_grouped_set<'c>(grows: Seq<Row>, krows: Seq<Row>, w: int, nk: int, p: int,
    hv: Option<crate::agent::aggregation::dense::dense_group_by::HavingCmp<'c>>, vals: Seq<i64>, set: IntSet)
    requires
        0 <= p < nk <= w,
        crate::agent::aggregation::dense::dense_group_by::key_set_ok(grows, w, nk, p, hv, vals),
        forall|j: int| 0 <= j < krows.len() ==> grows.contains(#[trigger] krows[j])
            && crate::agent::aggregation::dense::dense_group_by::hv_pass(hv, nk, krows[j]) == Ok::<Truth, SqlError>(Truth::True),
        forall|g: int| 0 <= g < grows.len() && crate::agent::aggregation::dense::dense_group_by::hv_pass(hv, nk, #[trigger] grows[g]) == Ok::<Truth, SqlError>(Truth::True)
            ==> krows.contains(grows[g]),
        forall|x: int| set_has(set, x) == vals_has(vals, vals.len() as int, x),
    ensures
        rows_set_ok(Seq::new(krows.len(), |j: int| seq![krows[j][p]]), set),
{
    let prows = Seq::new(krows.len(), |j: int| seq![krows[j][p]]);
    assert forall|j: int| 0 <= j < prows.len() implies (#[trigger] prows[j]).len() >= 1 && prows[j][0] is Int by {
        let g = choose|g: int| 0 <= g < grows.len() && grows[g] == krows[j];
        assert(crate::agent::aggregation::dense::dense_group_by::hv_pass(hv, nk, grows[g]) == Ok::<Truth, SqlError>(Truth::True));
    }
    assert forall|x: int| set_has(set, x) == exists|j: int| 0 <= j < prows.len() && #[trigger] prows[j][0] == Val::Int(x) by {
        if vals_has(vals, vals.len() as int, x) {
            let i = choose|i: int| 0 <= i < vals.len() as int && #[trigger] vals[i] as int == x;
            assert(crate::agent::aggregation::dense::dense_group_by::some_passes(grows, nk, p, hv, vals[i] as int));
            let g = choose|g: int| #[trigger] crate::agent::aggregation::dense::dense_group_by::row_passes(grows, nk, p, hv, g, vals[i] as int);
            assert(krows.contains(grows[g]));
            let j = choose|j: int| 0 <= j < krows.len() && krows[j] == grows[g];
            assert(prows[j][0] == Val::Int(x));
        }
        if exists|j: int| 0 <= j < prows.len() && #[trigger] prows[j][0] == Val::Int(x) {
            let j = choose|j: int| 0 <= j < prows.len() && #[trigger] prows[j][0] == Val::Int(x);
            let g = choose|g: int| 0 <= g < grows.len() && grows[g] == krows[j];
            assert(crate::agent::aggregation::dense::dense_group_by::hv_pass(hv, nk, grows[g]) == Ok::<Truth, SqlError>(Truth::True));
            assert(crate::agent::aggregation::dense::dense_group_by::key_has(vals, grows[g][p]->Int_0));
            let i = choose|i: int| 0 <= i < vals.len() && #[trigger] vals[i] as int == grows[g][p]->Int_0;
            assert(vals_has(vals, vals.len() as int, x));
        }
    }
}

/// `e IN (SELECT k FROM .. GROUP BY keys [HAVING agg op c])` with `k` a key column and `c` over the context: the
/// values of `k` of the passing groups, from the parallel dense groups (`dense_group_by::par_having_keys_own`), as a dense set
/// (`None`: another subquery shape, or a case the direct plan does not handle).
fn grouped_in_set<'a>(fuel: u64, q: &'a EQuery, ctx2: &Vec<SVal<'a>>, tabs: &crate::agent::storage_access::base_tables::Tables, workers: usize,
    dispatch: &mut Dispatch, Ghost(db): Ghost<Database>) -> (r: Option<IntSet>)
    requires
        1 <= workers <= MAX_WORKERS,
        tables_ok(tabs, db),
        svals_ok(ctx2@),
    ensures
        r matches Some(set) ==> eval_query(db, svals_view(ctx2@), view_query(*q)) is Ok
            && rows_set_ok(eval_query(db, svals_view(ctx2@), view_query(*q))->Ok_0, set),
    decreases fuel, 2nat,
{
    let cl = ctx2.len();
    let (exprs, input): (&'a Vec<EExpr>, &'a EQuery) = match q {
        EQuery::Project { exprs, input } => (exprs, &**input),
        _ => { return None; },
    };
    if exprs.len() != 1 {
        return None;
    }
    let kc = match &exprs[0] {
        EExpr::Col(i) => *i,
        _ => { return None; },
    };
    let (hp, gq): (Option<&'a EPred>, &'a EQuery) = match input {
        EQuery::Filter { pred, input: gi } => (Some(pred), &**gi),
        _ => (None, input),
    };
    let (keys, aggs, inner): (&'a Vec<EExpr>, &'a Vec<EAgg>, &'a EQuery) = match gq {
        EQuery::GroupBy { keys, aggs, input } => (keys, aggs, &**input),
        _ => { return None; },
    };
    let nk = keys.len();
    let na = aggs.len();
    if kc < cl || kc - cl >= nk {
        return None;
    }
    let p = kc - cl;
    let hv: Option<crate::agent::aggregation::dense::dense_group_by::HavingCmp<'a>> = match hp {
        None => None,
        Some(pr) => {
            let h = having_cmp(pr, ctx2, nk, na, Ghost(db))?;
            Some(h)
        },
    };
    // an unfiltered base table: its rows as the identity tuple list (no list of ids)
    let vals = match crate::agent::aggregation::dense::dense_group_by::having_keys_table(inner, ctx2, tabs, keys, aggs, p, hv, workers, dispatch, Ghost(db)) {
        Some(v) => v,
        None => {
            let s = crate::agent::execution::query_evaluator::eval_src(fuel, inner, ctx2, tabs, workers, dispatch, Ghost(db))?;
            let crate::agent::relations::sources::Src { inputs, posmap, rs } = s;
            let env = Env { ctx: ctx2, tabs, inputs: &inputs, posmap: &posmap };
            crate::agent::aggregation::dense::dense_group_by::par_having_keys_own(&env, rs, keys, aggs, p, hv, workers, dispatch, Ghost(db),
                Ghost(view_query(*inner)))?
        },
    };
    let set = build_set(&vals)?;
    proof {
        let c = svals_view(ctx2@);
        let gqv = view_query(*gq);
        let grows = eval_query(db, c, gqv)->Ok_0;
        let w = (nk + na) as int;
        let ghost_es = view_exprs(exprs@);
        lemma_view_exprs_index(exprs@);
        assert(ghost_es =~= seq![Expr::Col(kc as nat)]);
        let f = |r: Row| crate::agent::aggregation::dense::dense_group_by::hv_pass(hv, nk as int, r) == Ok::<Truth, SqlError>(Truth::True);
        let krows = match hp {
            Some(pr) => crate::link::join::keep(grows, f),
            None => grows,
        };
        match hp {
            Some(pr) => {
                let h = hv->Some_0;
                let pv = view_pred(*pr);
                assert(having_view(db, c, pv, nk as int, w, h));
                assert forall|i: int| 0 <= i < grows.len() implies {
                    &&& #[trigger] eval_pred(db, c + grows[i], pv) is Ok
                    &&& (eval_pred(db, c + grows[i], pv)->Ok_0 is True) == f(grows[i])
                } by {
                    assert(grows[i].len() == w);
                    assert(eval_pred(db, c + grows[i], pv) == crate::agent::aggregation::dense::dense_group_by::hv_truth(h, grows[i][nk + h.j]));
                }
                crate::engine_link::ops::lemma_filter_keeps(db, c, grows, pv, f);
                lemma_filter_unfold(db, c, pv, gqv);
                assert(view_query(*input) == Query::Filter { pred: pv, input: Box::new(gqv) });
                assert(eval_query(db, c, view_query(*input)) == Ok::<Relation, SqlError>(krows));
                crate::link::join::lemma_keep_members(grows, f);
                assert forall|g: int| 0 <= g < grows.len() && crate::agent::aggregation::dense::dense_group_by::hv_pass(hv, nk as int, #[trigger] grows[g])
                    == Ok::<Truth, SqlError>(Truth::True) implies krows.contains(grows[g]) by {
                    lemma_keep_contains(grows, f, g);
                }
            },
            None => {
                assert(input == gq);
                assert forall|j: int| 0 <= j < krows.len() implies grows.contains(#[trigger] krows[j]) by {
                    assert(krows[j] == grows[j]);
                }
                assert forall|g: int| 0 <= g < grows.len() && crate::agent::aggregation::dense::dense_group_by::hv_pass(hv, nk as int, #[trigger] grows[g])
                    == Ok::<Truth, SqlError>(Truth::True) implies krows.contains(grows[g]) by {
                    assert(krows[g] == grows[g]);
                }
            },
        }
        assert forall|j: int| 0 <= j < krows.len() implies (#[trigger] krows[j]).len() == w by {
            assert(grows.contains(krows[j]));
            let g = choose|g: int| 0 <= g < grows.len() && grows[g] == krows[j];
            assert(grows[g].len() == w);
        }
        crate::exec::relational::domain::lemma_eval_project(db, c, ghost_es, Box::new(view_query(*input)));
        lemma_key_project(db, c, krows, kc as nat, p as int, w);
        lemma_grouped_set(grows, krows, w, nk as int, p as int, hv, vals@, set);
    }
    Some(set)
}

proof fn lemma_scalar_tuple<'a, 'b>(db: Database, env: &Env<'a, 'b>, tup: Seq<u32>, ctx2: Seq<SVal<'a>>, q: Query,
    m: &MRel<'a>, c: SVal<'a>)
    requires
        env_ok(env, db),
        full_tuple(db, env.inputs@, tup),
        null_ctx_ok(env, ctx2),
        query_reads(q, outer_reads(env)),
        mrel_wf(m),
        bag_ok(db, svals_view(ctx2), q, mrel_rows(m)),
        m.len == 0 && c is Null || m.len == 1 && m.width >= 1 && c == m.cols@[0]@[0],
    ensures
        eval_expr(db, env_row(db, env, tup), Expr::Subquery(Box::new(q))) == Ok::<Val, SqlError>(c@),
{
    let row = env_row(db, env, tup);
    lemma_once(db, env, tup, ctx2, q);
    let rows = eval_query(db, row, q)->Ok_0;
    let mrows = mrel_rows(m);
    rows.to_multiset_ensures();
    mrows.to_multiset_ensures();
    assert(rows.len() == m.len);
    if m.len == 1 {
        let j = lemma_bag_contains(rows, mrows, 0);
        assert(j == 0);
        assert(mrows[0] == mrel_row(m, 0));
        assert(rows[0][0] == m.cols@[0]@[0]@);
    }
}

pub proof fn lemma_cmp_tuple<'a>(db: Database, row: Row, cls: Seq<VClass>, op: CmpOp, a: EExpr, q: Query, flip: bool,
    info: ExprInfo, c: SVal<'a>, cc: VClass)
    requires
        crate::spec::typing::db_wf(db),
        row_in(row, cls),
        expr_info(db.schema, cls, view_expr(a)) == Some(info),
        info.errs is Never,
        in_class(c@, cc),
        if flip { comparable(cc.kind, info.cls.kind) } else { comparable(info.cls.kind, cc.kind) },
        eval_expr(db, row, Expr::Subquery(Box::new(q))) == Ok::<Val, SqlError>(c@),
    ensures
        cmp_const_ok(db, row, cmp_view(op, view_expr(a), q, flip), op, a, c, flip),
        eval_pred(db, row, cmp_view(op, view_expr(a), q, flip)) is Ok,
{
    reveal(cmp_const_ok);
    lemma_expr_sound(db, row, cls, view_expr(a));
    let va = eval_expr(db, row, view_expr(a))->Ok_0;
    if flip {
        lemma_comparable(op, c@, cc, va, info.cls);
    } else {
        lemma_comparable(op, va, info.cls, c@, cc);
    }
}

pub proof fn lemma_cmp_plan<'a, 'b>(db: Database, env: &Env<'a, 'b>, ctx2: Seq<SVal<'a>>, cls: Seq<VClass>, op: CmpOp,
    a: &'a EExpr, q: Query, flip: bool, info: ExprInfo, m: &MRel<'a>, c: SVal<'a>, cc: VClass)
    requires
        env_ok(env, db),
        null_ctx_ok(env, ctx2),
        query_reads(q, outer_reads(env)),
        forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==> #[trigger] row_in(env_row(db, env, tup), cls),
        expr_info(db.schema, cls, view_expr(*a)) == Some(info),
        info.errs is Never,
        in_class(c@, cc),
        if flip { comparable(cc.kind, info.cls.kind) } else { comparable(info.cls.kind, cc.kind) },
        mrel_wf(m),
        bag_ok(db, svals_view(ctx2), q, mrel_rows(m)),
        m.len == 0 && c is Null || m.len == 1 && m.width >= 1 && c == m.cols@[0]@[0],
    ensures
        sub_entry_ok(db, env, cmp_view(op, view_expr(*a), q, flip), SubEntry::CmpConst { op, e: a, c, flip }),
        entry_total(db, env, cmp_view(op, view_expr(*a), q, flip), SubEntry::CmpConst { op, e: a, c, flip }),
{
    let p = cmp_view(op, view_expr(*a), q, flip);
    assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) implies
        #[trigger] cmp_const_ok(db, env_row(db, env, tup), p, op, *a, c, flip) by {
        lemma_cmp_full(db, env, tup, ctx2, cls, op, *a, q, flip, info, m, c, cc);
    }
    assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) implies
        #[trigger] eval_pred(db, env_row(db, env, tup), p) is Ok by {
        lemma_cmp_full(db, env, tup, ctx2, cls, op, *a, q, flip, info, m, c, cc);
    }
}

proof fn lemma_cmp_full<'a, 'b>(db: Database, env: &Env<'a, 'b>, tup: Seq<u32>, ctx2: Seq<SVal<'a>>, cls: Seq<VClass>,
    op: CmpOp, a: EExpr, q: Query, flip: bool, info: ExprInfo, m: &MRel<'a>, c: SVal<'a>, cc: VClass)
    requires
        env_ok(env, db),
        full_tuple(db, env.inputs@, tup),
        null_ctx_ok(env, ctx2),
        query_reads(q, outer_reads(env)),
        row_in(env_row(db, env, tup), cls),
        expr_info(db.schema, cls, view_expr(a)) == Some(info),
        info.errs is Never,
        in_class(c@, cc),
        if flip { comparable(cc.kind, info.cls.kind) } else { comparable(info.cls.kind, cc.kind) },
        mrel_wf(m),
        bag_ok(db, svals_view(ctx2), q, mrel_rows(m)),
        m.len == 0 && c is Null || m.len == 1 && m.width >= 1 && c == m.cols@[0]@[0],
    ensures
        cmp_const_ok(db, env_row(db, env, tup), cmp_view(op, view_expr(a), q, flip), op, a, c, flip),
        eval_pred(db, env_row(db, env, tup), cmp_view(op, view_expr(a), q, flip)) is Ok,
{
    lemma_scalar_tuple(db, env, tup, ctx2, q, m, c);
    lemma_cmp_tuple(db, env_row(db, env, tup), cls, op, a, q, flip, info, c, cc);
}

/// An uncorrelated comparison with a scalar subquery: the subquery's value once, a comparison per tuple.
fn plan_cmp_once<'a, 'b>(fuel: u64, env: &Env<'a, 'b>, workers: usize, dispatch: &mut Dispatch, op: CmpOp, a: &'a EExpr, q: &'a EQuery, flip: bool,
    ctx2: &Vec<SVal<'a>>, cls: &Vec<VClass>, Ghost(db): Ghost<Database>, Ghost(p): Ghost<Pred>) -> (r: SubEntry<'a>)
    requires
        1 <= workers <= MAX_WORKERS,
        env_ok(env, db),
        null_ctx_ok(env, ctx2@),
        query_reads(view_query(*q), outer_reads(env)),
        forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==> #[trigger] row_in(env_row(db, env, tup), cls@),
        p == cmp_view(op, view_expr(*a), view_query(*q), flip),
    ensures
        sub_entry_ok(db, env, p, r),
        entry_total(db, env, p, r),
    decreases fuel, 0nat,
{
    if fuel == 0 {
        return SubEntry::Plain;
    }
    let info = match total_info(cls, a) {
        Some(i) => i,
        None => { return SubEntry::Plain; },
    };
    let m = match eval_q(fuel - 1, q, ctx2, env.tabs, workers, dispatch, Ghost(db)) {
        Some(m) => m,
        None => { return SubEntry::Plain; },
    };
    let c = match scalar_of(&m) {
        Some(c) => c,
        None => { return SubEntry::Plain; },
    };
    let cc = match const_class_exec(&to_eval(c)) {
        Some(cc) => cc,
        None => { return SubEntry::Plain; },
    };
    let okc = if flip { comparable_exec(cc.kind, info.cls.kind) } else { comparable_exec(info.cls.kind, cc.kind) };
    if !okc {
        return SubEntry::Plain;
    }
    proof {
        lemma_const_class(c@);
        lemma_cmp_plan(db, env, ctx2@, cls@, op, a, view_query(*q), flip, info, &m, c, cc);
    }
    SubEntry::CmpConst { op, e: a, c, flip }
}

// ------------------------------------------------------------------------------------------- conjunct lists

/// The right-nested AND of a non-empty list of conditions.
pub open spec fn and_all_right(cs: Seq<Pred>) -> Pred
    decreases cs.len(),
{
    if cs.len() <= 1 {
        cs[0]
    } else {
        Pred::And(Box::new(cs[0]), Box::new(and_all_right(cs.subrange(1, cs.len() as int))))
    }
}

/// The block query of a product tree under a list of conjuncts (no conjunct: the tree itself).
pub open spec fn block_query(tree: Query, cs: Seq<Pred>) -> Query {
    if cs.len() == 0 { tree } else { Query::Filter { pred: and_all_right(cs), input: Box::new(tree) } }
}

pub open spec fn conjs_ok(db: Database, env: Row, cs: Seq<Pred>) -> bool {
    forall|k: int| 0 <= k < cs.len() ==> #[trigger] eval_pred(db, env, cs[k]) is Ok
}

pub proof fn lemma_and_all_right(cs: Seq<Pred>)
    requires
        cs.len() >= 1,
        forall|k: int| 0 <= k < cs.len() ==> !(#[trigger] cs[k] is And),
    ensures and_conjs(and_all_right(cs)) == cs,
    decreases cs.len(),
{
    assert(!(cs[0] is And));
    if cs.len() == 1 {
        assert(and_conjs(cs[0]) == seq![cs[0]]);
        assert(seq![cs[0]] =~= cs);
    } else {
        let sub = cs.subrange(1, cs.len() as int);
        assert forall|k: int| 0 <= k < sub.len() implies !(#[trigger] sub[k] is And) by {
            assert(sub[k] == cs[k + 1]);
        }
        lemma_and_all_right(sub);
        assert(and_conjs(cs[0]) == seq![cs[0]]);
        assert(seq![cs[0]] + sub =~= cs);
    }
}

proof fn lemma_and_conjs_eval(db: Database, env: Row, p: Pred)
    ensures
        (eval_pred(db, env, p) is Ok) == conjs_ok(db, env, and_conjs(p)),
        eval_pred(db, env, p) is Ok ==> ((eval_pred(db, env, p)->Ok_0 is True) == conjs_true(db, env, and_conjs(p))),
    decreases p,
{
    match p {
        Pred::And(a, b) => {
            lemma_and_conjs_eval(db, env, *a);
            lemma_and_conjs_eval(db, env, *b);
            let (x, y) = (and_conjs(*a), and_conjs(*b));
            let xy = and_conjs(p);
            assert(xy == x + y);
            assert(conjs_ok(db, env, xy) == (conjs_ok(db, env, x) && conjs_ok(db, env, y))) by {
                if conjs_ok(db, env, xy) {
                    assert forall|k: int| 0 <= k < x.len() implies #[trigger] eval_pred(db, env, x[k]) is Ok by {
                        assert(xy[k] == x[k]);
                    }
                    assert forall|k: int| 0 <= k < y.len() implies #[trigger] eval_pred(db, env, y[k]) is Ok by {
                        assert(xy[k + x.len()] == y[k]);
                    }
                }
                if conjs_ok(db, env, x) && conjs_ok(db, env, y) {
                    assert forall|k: int| 0 <= k < xy.len() implies #[trigger] eval_pred(db, env, xy[k]) is Ok by {
                        if k < x.len() { assert(xy[k] == x[k]); } else { assert(xy[k] == y[k - x.len()]); }
                    }
                }
            }
            assert(conjs_true(db, env, xy) == (conjs_true(db, env, x) && conjs_true(db, env, y))) by {
                if conjs_true(db, env, xy) {
                    assert forall|k: int| 0 <= k < x.len() implies #[trigger] eval_pred(db, env, x[k]) == Ok::<Truth, SqlError>(Truth::True) by {
                        assert(xy[k] == x[k]);
                    }
                    assert forall|k: int| 0 <= k < y.len() implies #[trigger] eval_pred(db, env, y[k]) == Ok::<Truth, SqlError>(Truth::True) by {
                        assert(xy[k + x.len()] == y[k]);
                    }
                }
                if conjs_true(db, env, x) && conjs_true(db, env, y) {
                    assert forall|k: int| 0 <= k < xy.len() implies #[trigger] eval_pred(db, env, xy[k]) == Ok::<Truth, SqlError>(Truth::True) by {
                        if k < x.len() { assert(xy[k] == x[k]); } else { assert(xy[k] == y[k - x.len()]); }
                    }
                }
            }
        },
        _ => {
            assert(and_conjs(p) == seq![p]);
            if eval_pred(db, env, p) is Ok {
                assert(eval_pred(db, env, seq![p][0]) is Ok);
            }
            if conjs_ok(db, env, seq![p]) {
                assert(eval_pred(db, env, seq![p][0]) is Ok);
            }
            if conjs_true(db, env, seq![p]) {
                assert(eval_pred(db, env, seq![p][0]) == Ok::<Truth, SqlError>(Truth::True));
            }
        },
    }
}

fn remove_at<'a>(cs: &Vec<&'a EPred>, e: usize) -> (r: Vec<&'a EPred>)
    requires e < cs@.len(),
    ensures conj_views(r@) == conj_views(cs@).remove(e as int),
{
    let n = cs.len();
    let mut r: Vec<&'a EPred> = Vec::new();
    let mut k: usize = 0;
    while k < n
        invariant
            n == cs@.len(),
            e < n,
            k <= n,
            r@.len() == if k <= e { k as int } else { k - 1 },
            forall|x: int| 0 <= x < r@.len() ==> #[trigger] r@[x] == cs@[if x < e { x } else { x + 1 }],
        decreases n - k,
    {
        if k != e {
            r.push(cs[k]);
        }
        k = k + 1;
    }
    proof {
        let a = conj_views(r@);
        let b = conj_views(cs@).remove(e as int);
        assert(a.len() == b.len());
        assert forall|x: int| 0 <= x < a.len() implies a[x] == b[x] by {
            assert(r@[x] == cs@[if x < e { x } else { x + 1 }]);
        }
        assert(a =~= b);
    }
    r
}

// ------------------------------------------------------------------------------------------- correlated EXISTS

pub open spec fn corr_eq_view(p: Pred, i: nat, o: nat) -> bool {
    p == Pred::Cmp { op: CmpOp::Eq, a: Expr::Col(i), b: Expr::Col(o) }
        || p == Pred::Cmp { op: CmpOp::Eq, a: Expr::Col(o), b: Expr::Col(i) }
}

/// A correlation equality `Col(i) = Col(o)` (either order) of an outer position `c <= o < hi` and an inner position
/// `i >= hi`; also the outer column expression.
fn corr_eq<'a>(p: &'a EPred, c: usize, hi: usize) -> (r: Option<(usize, usize, &'a EExpr)>)
    ensures
        r matches Some((i, o, key)) ==> c <= o < hi <= i && corr_eq_view(view_pred(*p), i as nat, o as nat)
            && view_expr(*key) == Expr::Col(o as nat),
{
    match p {
        EPred::Cmp { op: CmpOp::Eq, a, b } => match (a, b) {
            (EExpr::Col(x), EExpr::Col(y)) => {
                proof {
                    assert(view_expr(*a) == Expr::Col(*x as nat));
                    assert(view_expr(*b) == Expr::Col(*y as nat));
                    assert(view_pred(*p) == Pred::Cmp { op: CmpOp::Eq, a: Expr::Col(*x as nat), b: Expr::Col(*y as nat) });
                }
                if c <= *y && *y < hi && *x >= hi {
                    Some((*x, *y, b))
                } else if c <= *x && *x < hi && *y >= hi {
                    Some((*y, *x, a))
                } else {
                    None
                }
            },
            _ => None,
        },
        _ => None,
    }
}

pub proof fn lemma_rest_filter(db: Database, ctx: Row, tree: Query, rv: Seq<Pred>)
    requires
        eval_query(db, ctx, block_query(tree, rv)) is Ok,
        forall|k: int| 0 <= k < rv.len() ==> !(#[trigger] rv[k] is And),
    ensures
        eval_query(db, ctx, tree) is Ok,
        forall|j: int| 0 <= j < eval_query(db, ctx, tree)->Ok_0.len() ==>
            #[trigger] conjs_ok(db, ctx + eval_query(db, ctx, tree)->Ok_0[j], rv),
        eval_query(db, ctx, block_query(tree, rv))->Ok_0 == keep(eval_query(db, ctx, tree)->Ok_0, rest_true(db, ctx, rv)),
{
    if rv.len() == 0 {
        let t = eval_query(db, ctx, tree)->Ok_0;
        assert forall|j: int| 0 <= j < t.len() implies rest_true(db, ctx, rv)(#[trigger] t[j]) by {}
        crate::link::join::lemma_keep_all(t, rest_true(db, ctx, rv));
    } else {
        let ra = and_all_right(rv);
        lemma_and_all_right(rv);
        lemma_filter_unfold(db, ctx, ra, tree);
        let t = eval_query(db, ctx, tree)->Ok_0;
        let rs = crate::exec::relational::domain::filter_results(db, ctx, t, ra);
        crate::bridge::collect::lemma_collect_ok(rs);
        assert forall|j: int| 0 <= j < t.len() implies #[trigger] conjs_ok(db, ctx + t[j], rv) by {
            assert(rs[j] is Ok);
            lemma_and_conjs_eval(db, ctx + t[j], ra);
        }
        assert forall|j: int| 0 <= j < t.len() implies #[trigger] eval_pred(db, ctx + t[j], ra) is Ok
            && (eval_pred(db, ctx + t[j], ra)->Ok_0 is True) == rest_true(db, ctx, rv)(t[j]) by {
            assert(rs[j] is Ok);
            lemma_and_conjs_eval(db, ctx + t[j], ra);
        }
        crate::engine_link::ops::lemma_filter_keeps(db, ctx, t, ra, rest_true(db, ctx, rv));
    }
}

proof fn lemma_pair(db: Database, row: Row, ctx2: Row, r: Row, p: Pred, e: int, i: nat, o: nat, x: int, rd: Reads)
    requires
        0 <= e < and_conjs(p).len(),
        corr_eq_view(and_conjs(p)[e], i, o),
        row.len() == ctx2.len(),
        o < row.len() <= i < row.len() + r.len(),
        row[o as int] == Val::Int(x),
        r[i - row.len()] is Null || r[i - row.len()] is Int,
        env_agree(row, ctx2, rd),
        db_agree(db, db, rd),
        forall|k: int| 0 <= k < and_conjs(p).remove(e).len() ==> pred_reads(#[trigger] and_conjs(p).remove(e)[k], rd),
        conjs_ok(db, ctx2 + r, and_conjs(p).remove(e)),
    ensures
        eval_pred(db, row + r, p) is Ok,
        (eval_pred(db, row + r, p)->Ok_0 is True)
            == (rest_true(db, ctx2, and_conjs(p).remove(e))(r) && r[i - row.len()] == Val::Int(x)),
{
    let pc = and_conjs(p);
    let rv = pc.remove(e);
    let env = row + r;
    let hi = row.len();
    crate::engine_link::locality::lemma_env_agree_push(row, ctx2, r, rd);
    assert forall|k: int| 0 <= k < rv.len() implies #[trigger] eval_pred(db, env, rv[k]) == eval_pred(db, ctx2 + r, rv[k]) by {
        crate::engine_link::locality::lemma_pred_local(db, db, env, ctx2 + r, rv[k], rd);
    }
    let u = r[i - hi];
    assert(env[i as int] == u);
    assert(env[o as int] == Val::Int(x));
    let te = eval_pred(db, env, pc[e]);
    assert(te is Ok && (te->Ok_0 is True) == (u == Val::Int(x))) by {
        assert(eval_expr(db, env, Expr::Col(i)) == Ok::<Val, SqlError>(u));
        assert(eval_expr(db, env, Expr::Col(o)) == Ok::<Val, SqlError>(Val::Int(x)));
        if u is Int {
            assert(compare(u, Val::Int(x)) == Some(crate::spec::numeric::sign(u->Int_0 - x)));
            assert(compare(Val::Int(x), u) == Some(crate::spec::numeric::sign(x - u->Int_0)));
        }
        if pc[e] == (Pred::Cmp { op: CmpOp::Eq, a: Expr::Col(i), b: Expr::Col(o) }) {
            assert(te == cmp_truth(CmpOp::Eq, u, Val::Int(x)));
        } else {
            assert(te == cmp_truth(CmpOp::Eq, Val::Int(x), u));
        }
    }
    assert forall|k: int| 0 <= k < pc.len() && k != e implies #[trigger] pc[k] == rv[if k < e { k } else { k - 1 }] by {}
    assert(conjs_ok(db, env, pc)) by {
        assert forall|k: int| 0 <= k < pc.len() implies #[trigger] eval_pred(db, env, pc[k]) is Ok by {
            if k != e {
                let kk = if k < e { k } else { k - 1 };
                assert(pc[k] == rv[kk]);
                assert(eval_pred(db, ctx2 + r, rv[kk]) is Ok);
            }
        }
    }
    lemma_and_conjs_eval(db, env, p);
    let want = rest_true(db, ctx2, rv)(r) && u == Val::Int(x);
    if conjs_true(db, env, pc) {
        assert forall|k: int| 0 <= k < rv.len() implies #[trigger] eval_pred(db, ctx2 + r, rv[k]) == Ok::<Truth, SqlError>(Truth::True) by {
            let kk = if k < e { k } else { k + 1 };
            assert(rv[k] == pc[kk]);
            assert(eval_pred(db, env, pc[kk]) == Ok::<Truth, SqlError>(Truth::True));
        }
        assert(eval_pred(db, env, pc[e]) == Ok::<Truth, SqlError>(Truth::True));
    }
    if want {
        assert forall|k: int| 0 <= k < pc.len() implies #[trigger] eval_pred(db, env, pc[k]) == Ok::<Truth, SqlError>(Truth::True) by {
            if k != e {
                let kk = if k < e { k } else { k - 1 };
                assert(pc[k] == rv[kk]);
                assert(eval_pred(db, ctx2 + r, rv[kk]) == Ok::<Truth, SqlError>(Truth::True));
            }
        }
    }
}

pub proof fn lemma_keep_contains(rows: Seq<Row>, f: spec_fn(Row) -> bool, j: int)
    requires 0 <= j < rows.len(), f(rows[j]),
    ensures crate::link::join::keep(rows, f).contains(rows[j]),
    decreases rows.len(),
{
    let k = crate::link::join::keep(rows, f);
    if j == rows.len() - 1 {
        assert(k == crate::link::join::keep(rows.drop_last(), f).push(rows.last()));
        assert(k[k.len() - 1] == rows[j]);
    } else {
        lemma_keep_contains(rows.drop_last(), f, j);
        let k0 = crate::link::join::keep(rows.drop_last(), f);
        assert(rows.drop_last()[j] == rows[j]);
        let m = choose|m: int| 0 <= m < k0.len() && k0[m] == rows[j];
        if f(rows.last()) {
            assert(k == k0.push(rows.last()));
            assert(k[m] == rows[j]);
        } else {
            assert(k == k0);
        }
    }
}

proof fn lemma_keep_nonempty(rows: Seq<Row>, f: spec_fn(Row) -> bool)
    ensures (crate::link::join::keep(rows, f).len() > 0) == (exists|j: int| 0 <= j < rows.len() && f(#[trigger] rows[j])),
{
    let k = crate::link::join::keep(rows, f);
    crate::link::join::lemma_keep_members(rows, f);
    if k.len() > 0 {
        assert(rows.contains(k[0]) && f(k[0]));
        let j = choose|j: int| 0 <= j < rows.len() && rows[j] == k[0];
        assert(f(rows[j]));
    }
    if exists|j: int| 0 <= j < rows.len() && f(#[trigger] rows[j]) {
        let j = choose|j: int| 0 <= j < rows.len() && f(#[trigger] rows[j]);
        lemma_keep_contains(rows, f, j);
    }
}

/// The inner key values: the value at environment position `i` of every tuple of the list, all non-NULL integers.
pub fn key_values<'a, 'b>(ienv: &Env<'a, 'b>, rs: &RowSet, i: usize, Ghost(db): Ghost<Database>) -> (r: Option<Vec<i64>>)
    requires
        env_ok(ienv, db),
        rowset_wf(db, ienv.inputs@, rs),
    ensures
        r matches Some(vals) ==> vals@.len() == rs.n && forall|k: int| 0 <= k < rs.n ==>
            i < env_row(db, ienv, #[trigger] src_tuple(rs, k)).len()
            && env_row(db, ienv, src_tuple(rs, k))[i as int] == Val::Int(vals@[k] as int),
{
    let n = rs.n;
    let m = rs.ids.len();
    let mut buf: Vec<u32> = Vec::with_capacity(m);
    let mut k: usize = 0;
    while k < m
        invariant k <= m, buf@.len() == k,
        decreases m - k,
    {
        buf.push(0);
        k = k + 1;
    }
    let mut vals: Vec<i64> = Vec::with_capacity(n);
    let mut r: usize = 0;
    while r < n
        invariant
            env_ok(ienv, db),
            rowset_wf(db, ienv.inputs@, rs),
            n == rs.n,
            m == rs.ids@.len(),
            buf@.len() == m,
            r <= n,
            vals@.len() == r,
            forall|k: int| 0 <= k < r ==> i < env_row(db, ienv, #[trigger] src_tuple(rs, k)).len()
                && env_row(db, ienv, src_tuple(rs, k))[i as int] == Val::Int(vals@[k] as int),
        decreases n - r,
    {
        let mut x: usize = 0;
        while x < m
            invariant
                m == rs.ids@.len(),
                rowset_wf(db, ienv.inputs@, rs),
                r < rs.n,
                x <= m,
                buf@.len() == m,
                forall|y: int| 0 <= y < x ==> buf@[y] == #[trigger] rs.ids@[y]@[r as int],
            decreases m - x,
        {
            proof { assert(rs.ids@[x as int]@.len() == rs.n); }
            let id = rs.ids[x][r];
            buf.set(x, id);
            x = x + 1;
        }
        proof {
            assert(buf@ =~= src_tuple(rs, r as int));
            assert(tuple_ok(db, ienv.inputs@, src_tuple(rs, r as int)));
        }
        match read_col(ienv, &buf, i, Ghost(db)) {
            Some(SVal::Int(v)) => { vals.push(v); },
            _ => { return None; },
        }
        r = r + 1;
    }
    Some(vals)
}

/// The static facts of a correlated EXISTS plan (`neg`: NOT EXISTS) over the block `env`: the subquery is
/// `[Project(cols)] Filter(p, tree)`, conjunct `e` of `p` is the correlation equality of inner position `i` and outer
/// position `o`, the other conjuncts `rv` and `tree` read no outer position, and the inner block's rows `srows` in
/// the null context `ctx2` (outer context then NULLs) are, as a bag, the outcome of `tree` under `rv`.
pub open spec fn corr_facts<'a, 'b>(db: Database, env: &Env<'a, 'b>, ctx2: Seq<SVal<'a>>, cls: Seq<VClass>, p: Pred,
    tree: Query, e: int, i: nat, o: nat, srows: Seq<Row>, vals: Seq<i64>, qi_cols: Seq<VClass>) -> bool {
    let pc = and_conjs(p);
    let rv = pc.remove(e);
    let hi = ctx2.len();
    &&& env_ok(env, db)
    &&& null_ctx_ok(env, ctx2)
    &&& forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==> #[trigger] row_in(env_row(db, env, tup), cls)
    &&& 0 <= e < pc.len()
    &&& corr_eq_view(pc[e], i, o)
    &&& o < hi <= i < hi + qi_cols.len()
    &&& o < cls.len()
    &&& cls[o as int].kind is Int && !cls[o as int].nullable
    &&& crate::engine_link::classes::query_info(db.schema, cls, tree) matches Some(qi) && qi.cols == qi_cols
    &&& qi_cols[i - hi].kind is Int
    &&& query_reads(tree, outer_reads(env))
    &&& forall|k: int| 0 <= k < rv.len() ==> pred_reads(#[trigger] rv[k], outer_reads(env))
    &&& bag_ok(db, svals_view(ctx2), block_query(tree, rv), srows)
    &&& vals.len() == srows.len()
    &&& forall|k: int| 0 <= k < srows.len() ==> i - hi < (#[trigger] srows[k]).len() && srows[k][i - hi] == Val::Int(vals[k] as int)
}

/// SELECT of column references below the row's width keeps the row count.
pub open spec fn cols_below(es: Seq<Expr>, w: nat) -> bool {
    forall|k: int| 0 <= k < es.len() ==> (#[trigger] es[k]) is Col && es[k]->Col_0 < w
}

proof fn lemma_project_cols(db: Database, ctx: Row, rows: Seq<Row>, es: Seq<Expr>, w: nat)
    requires
        cols_below(es, w),
        forall|j: int| 0 <= j < rows.len() ==> ctx.len() + (#[trigger] rows[j]).len() == w,
    ensures
        crate::engine_link::ops::project_op(db, ctx, rows, es) is Ok,
        crate::engine_link::ops::project_op(db, ctx, rows, es)->Ok_0.len() == rows.len(),
{
    let rs = crate::exec::relational::domain::project_results(db, ctx, rows, es);
    assert forall|j: int| 0 <= j < rs.len() implies #[trigger] rs[j] is Ok by {
        let env = ctx + rows[j];
        let er = expr_results(db, env, es);
        lemma_expr_results_index(db, env, es);
        assert forall|k: int| 0 <= k < er.len() implies #[trigger] er[k] is Ok by {
            assert(er[k] == eval_expr(db, env, es[k]));
        }
        crate::bridge::collect::lemma_collect_ok(er);
    }
    crate::bridge::collect::lemma_collect_ok(rs);
}

pub open spec fn key_match(db: Database, ctx: Row, rv: Seq<Pred>, ip: int, x: int) -> spec_fn(Row) -> bool {
    |r: Row| rest_true(db, ctx, rv)(r) && r[ip] == Val::Int(x)
}

proof fn lemma_filter_unfold(db: Database, ctx: Row, pred: Pred, tree: Query)
    ensures
        eval_query(db, ctx, Query::Filter { pred, input: Box::new(tree) }) == match eval_query(db, ctx, tree) {
            Err(e) => Err(e),
            Ok(rows) => crate::engine_link::ops::filter_op(db, ctx, rows, pred),
        },
{
    crate::exec::relational::domain::lemma_eval_filter(db, ctx, pred, Box::new(tree));
}

proof fn lemma_corr_rows<'a, 'b>(db: Database, env: &Env<'a, 'b>, tup: Seq<u32>, ctx2: Seq<SVal<'a>>, cls: Seq<VClass>,
    p: Pred, tree: Query, e: int, i: nat, o: nat, srows: Seq<Row>, vals: Seq<i64>, qi_cols: Seq<VClass>)
    requires
        corr_facts(db, env, ctx2, cls, p, tree, e, i, o, srows, vals, qi_cols),
        full_tuple(db, env.inputs@, tup),
    ensures ({
        let row = env_row(db, env, tup);
        let t = eval_query(db, svals_view(ctx2), tree)->Ok_0;
        let x = row[o as int]->Int_0;
        &&& row[o as int] is Int
        &&& eval_query(db, svals_view(ctx2), tree) is Ok
        &&& forall|j: int| 0 <= j < t.len() ==> (#[trigger] t[j]).len() == qi_cols.len()
        &&& eval_query(db, row, Query::Filter { pred: p, input: Box::new(tree) })
            == Ok::<Relation, SqlError>(keep(t, key_match(db, svals_view(ctx2), and_conjs(p).remove(e), i - ctx2.len(), x)))
    }),
{
    let row = env_row(db, env, tup);
    let c2 = svals_view(ctx2);
    let hi = ctx2.len();
    let ip = i - hi;
    let pc = and_conjs(p);
    let rv = pc.remove(e);
    let rd = outer_reads(env);
    lemma_row_agree(db, env, tup, ctx2);
    assert(row_in(row, cls));
    assert(in_class(row[o as int], cls[o as int]));
    let x = row[o as int]->Int_0;
    lemma_conjs_atoms(p);
    assert forall|k: int| 0 <= k < rv.len() implies !(#[trigger] rv[k] is And) by {
        assert(rv[k] == pc[if k < e { k } else { k + 1 }]);
    }
    lemma_rest_filter(db, c2, tree, rv);
    lemma_once(db, env, tup, ctx2, tree);
    let t = eval_query(db, row, tree)->Ok_0;
    crate::engine_link::classes_sound::lemma_query_sound(db, row, cls, tree);
    let f = key_match(db, c2, rv, ip, x);
    assert forall|j: int| 0 <= j < t.len() implies {
        &&& #[trigger] eval_pred(db, row + t[j], p) is Ok
        &&& (eval_pred(db, row + t[j], p)->Ok_0 is True) == f(t[j])
    } by {
        lemma_corr_pair(db, row, c2, cls, t, j, p, e, i, o, x, rd, qi_cols);
    }
    assert forall|j: int| 0 <= j < t.len() implies (#[trigger] t[j]).len() == qi_cols.len() by {
        assert(row_in(t[j], qi_cols));
    }
    crate::engine_link::ops::lemma_filter_keeps(db, row, t, p, f);
    lemma_filter_unfold(db, row, p, tree);
}

proof fn lemma_corr_pair(db: Database, row: Row, c2: Row, cls: Seq<VClass>, t: Seq<Row>, j: int, p: Pred, e: int,
    i: nat, o: nat, x: int, rd: Reads, qi_cols: Seq<VClass>)
    requires
        0 <= j < t.len(),
        crate::engine_link::classes::rows_in(t, qi_cols),
        i - c2.len() < qi_cols.len(),
        qi_cols[i - c2.len()].kind is Int,
        0 <= e < and_conjs(p).len(),
        corr_eq_view(and_conjs(p)[e], i, o),
        row.len() == c2.len(),
        o < row.len() <= i,
        row[o as int] == Val::Int(x),
        env_agree(row, c2, rd),
        db_agree(db, db, rd),
        forall|k: int| 0 <= k < and_conjs(p).remove(e).len() ==> pred_reads(#[trigger] and_conjs(p).remove(e)[k], rd),
        conjs_ok(db, c2 + t[j], and_conjs(p).remove(e)),
    ensures
        eval_pred(db, row + t[j], p) is Ok,
        (eval_pred(db, row + t[j], p)->Ok_0 is True) == key_match(db, c2, and_conjs(p).remove(e), i - c2.len(), x)(t[j]),
{
    assert(row_in(t[j], qi_cols));
    assert(in_class(t[j][i - c2.len()], qi_cols[i - c2.len()]));
    lemma_pair(db, row, c2, t[j], p, e, i, o, x, rd);
}

proof fn lemma_corr_has(db: Database, ctx2: Row, tree: Query, rv: Seq<Pred>, ip: int, x: int, srows: Seq<Row>, vals: Seq<i64>)
    requires
        eval_query(db, ctx2, tree) is Ok,
        eval_query(db, ctx2, block_query(tree, rv)) is Ok,
        eval_query(db, ctx2, block_query(tree, rv))->Ok_0 == keep(eval_query(db, ctx2, tree)->Ok_0, rest_true(db, ctx2, rv)),
        eval_query(db, ctx2, block_query(tree, rv))->Ok_0.to_multiset() == srows.to_multiset(),
        vals.len() == srows.len(),
        forall|k: int| 0 <= k < srows.len() ==> ip < (#[trigger] srows[k]).len() && srows[k][ip] == Val::Int(vals[k] as int),
        0 <= ip,
    ensures
        (keep(eval_query(db, ctx2, tree)->Ok_0, key_match(db, ctx2, rv, ip, x)).len() > 0) == vals_has(vals, vals.len() as int, x),
{
    let t = eval_query(db, ctx2, tree)->Ok_0;
    let s0 = keep(t, rest_true(db, ctx2, rv));
    let g = key_is(ip, x);
    let f = key_match(db, ctx2, rv, ip, x);
    crate::link::join::lemma_keep_keep(t, rest_true(db, ctx2, rv), g);
    crate::link::join::lemma_keep_ext(t, |y: Row| rest_true(db, ctx2, rv)(y) && g(y), f);
    let kept = keep(t, f);
    assert(keep(s0, g) == kept);
    lemma_keep_nonempty(s0, g);
    let has = vals_has(vals, vals.len() as int, x);
    if kept.len() > 0 {
        let j = choose|j: int| 0 <= j < s0.len() && g(#[trigger] s0[j]);
        let k = lemma_bag_contains(srows, s0, j);
        assert(vals[k] as int == x);
    }
    if has {
        let k = choose|k: int| 0 <= k < vals.len() as int && #[trigger] vals[k] as int == x;
        let j = lemma_bag_contains(s0, srows, k);
        assert(g(s0[j]));
    }
}

proof fn lemma_exists_tuple<'a, 'b>(db: Database, env: &Env<'a, 'b>, tup: Seq<u32>, ctx2: Seq<SVal<'a>>, cls: Seq<VClass>,
    sq: Query, p: Pred, tree: Query, e: int, i: nat, o: nat, srows: Seq<Row>, vals: Seq<i64>, qi_cols: Seq<VClass>,
    key: EExpr, set: IntSet, neg: bool)
    requires
        corr_facts(db, env, ctx2, cls, p, tree, e, i, o, srows, vals, qi_cols),
        full_tuple(db, env.inputs@, tup),
        view_expr(key) == Expr::Col(o),
        forall|x: int| set_has(set, x) == vals_has(vals, vals.len() as int, x),
        sq == (Query::Filter { pred: p, input: Box::new(tree) }) || (sq matches Query::Project { exprs, input }
            && *input == (Query::Filter { pred: p, input: Box::new(tree) }) && cols_below(exprs, ctx2.len() + qi_cols.len())),
    ensures
        in_set_ok(db, env_row(db, env, tup), exists_view(sq, neg), key, set, neg),
{
    hide(eval_query);
    let row = env_row(db, env, tup);
    lemma_exists_core(db, env, tup, ctx2, cls, sq, p, tree, e, i, o, srows, vals, qi_cols);
    lemma_row_agree(db, env, tup, ctx2);
    let x = row[o as int]->Int_0;
    let has = vals_has(vals, vals.len() as int, x);
    assert(o < row.len());
    assert(eval_expr(db, row, view_expr(key)) == Ok::<Val, SqlError>(Val::Int(x)));
    assert(key_val(db, row, key) == x);
    assert(set_has(set, x) == has);
    lemma_exists_neg(db, row, sq, has, neg);
}

proof fn lemma_exists_core<'a, 'b>(db: Database, env: &Env<'a, 'b>, tup: Seq<u32>, ctx2: Seq<SVal<'a>>, cls: Seq<VClass>,
    sq: Query, p: Pred, tree: Query, e: int, i: nat, o: nat, srows: Seq<Row>, vals: Seq<i64>, qi_cols: Seq<VClass>)
    requires
        corr_facts(db, env, ctx2, cls, p, tree, e, i, o, srows, vals, qi_cols),
        full_tuple(db, env.inputs@, tup),
        sq == (Query::Filter { pred: p, input: Box::new(tree) }) || (sq matches Query::Project { exprs, input }
            && *input == (Query::Filter { pred: p, input: Box::new(tree) }) && cols_below(exprs, ctx2.len() + qi_cols.len())),
    ensures
        env_row(db, env, tup)[o as int] is Int,
        eval_pred(db, env_row(db, env, tup), Pred::Exists(Box::new(sq)))
            == Ok::<Truth, SqlError>(truth_of(vals_has(vals, vals.len() as int, env_row(db, env, tup)[o as int]->Int_0))),
{
    let row = env_row(db, env, tup);
    let c2 = svals_view(ctx2);
    let hi = ctx2.len();
    let ip = i - hi;
    let rv = and_conjs(p).remove(e);
    lemma_corr_rows(db, env, tup, ctx2, cls, p, tree, e, i, o, srows, vals, qi_cols);
    lemma_row_agree(db, env, tup, ctx2);
    let x = row[o as int]->Int_0;
    let t = eval_query(db, c2, tree)->Ok_0;
    let f = key_match(db, c2, rv, ip, x);
    let kept = keep(t, f);
    lemma_conjs_atoms(p);
    assert forall|k: int| 0 <= k < rv.len() implies !(#[trigger] rv[k] is And) by {
        assert(rv[k] == and_conjs(p)[if k < e { k } else { k + 1 }]);
    }
    lemma_rest_filter(db, c2, tree, rv);
    lemma_corr_has(db, c2, tree, rv, ip, x, srows, vals);
    let fq = Query::Filter { pred: p, input: Box::new(tree) };
    assert(eval_query(db, row, fq) == Ok::<Relation, SqlError>(kept));
    lemma_kept_lens(t, f, qi_cols.len());
    lemma_exists_rows(db, row, sq, fq, kept, hi + qi_cols.len());
}

proof fn lemma_kept_lens(t: Seq<Row>, f: spec_fn(Row) -> bool, w: nat)
    requires forall|j: int| 0 <= j < t.len() ==> (#[trigger] t[j]).len() == w,
    ensures forall|j: int| 0 <= j < keep(t, f).len() ==> (#[trigger] keep(t, f)[j]).len() == w,
{
    crate::link::join::lemma_keep_members(t, f);
    assert forall|j: int| 0 <= j < keep(t, f).len() implies (#[trigger] keep(t, f)[j]).len() == w by {
        assert(t.contains(keep(t, f)[j]));
    }
}

proof fn lemma_exists_rows(db: Database, row: Row, sq: Query, fq: Query, kept: Seq<Row>, w: nat)
    requires
        eval_query(db, row, fq) == Ok::<Relation, SqlError>(kept),
        sq == fq || (sq matches Query::Project { exprs, input } && *input == fq && cols_below(exprs, w)),
        forall|j: int| 0 <= j < kept.len() ==> row.len() + (#[trigger] kept[j]).len() == w,
    ensures
        eval_pred(db, row, Pred::Exists(Box::new(sq))) == Ok::<Truth, SqlError>(truth_of(kept.len() > 0)),
{
    if sq != fq {
        match sq {
            Query::Project { exprs, input } => {
                lemma_project_cols(db, row, kept, exprs, w);
                crate::engine_link::ops::lemma_eval_op(db, row, sq);
            },
            _ => {},
        }
    }
}

proof fn lemma_exists_neg(db: Database, row: Row, sq: Query, has: bool, neg: bool)
    requires eval_pred(db, row, Pred::Exists(Box::new(sq))) == Ok::<Truth, SqlError>(truth_of(has)),
    ensures eval_pred(db, row, exists_view(sq, neg)) == Ok::<Truth, SqlError>(truth_of(has != neg)),
{
}

fn cols_below_exec(es: &Vec<EExpr>, w: usize) -> (r: bool)
    ensures r ==> cols_below(view_exprs(es@), w as nat),
{
    proof { lemma_view_exprs_index(es@); }
    let n = es.len();
    let mut k: usize = 0;
    while k < n
        invariant
            n == es@.len(),
            k <= n,
            view_exprs(es@).len() == n,
            forall|x: int| 0 <= x < n ==> #[trigger] view_exprs(es@)[x] == view_expr(es@[x]),
            forall|x: int| 0 <= x < k ==> (#[trigger] view_exprs(es@)[x]) is Col && view_exprs(es@)[x]->Col_0 < w,
        decreases n - k,
    {
        match &es[k] {
            EExpr::Col(j) => {
                if *j >= w {
                    return false;
                }
            },
            _ => { return false; },
        }
        k = k + 1;
    }
    true
}

/// A correlated EXISTS / NOT EXISTS with one equality correlation: the inner block evaluated once (with its other
/// conjuncts), the inner key values as a dense set, the outer key probed per tuple.
fn plan_exists_corr<'a, 'b>(fuel: u64, env: &Env<'a, 'b>, workers: usize, dispatch: &mut Dispatch, sq: &'a EQuery, neg: bool, ctx2: &Vec<SVal<'a>>,
    cls: &Vec<VClass>, Ghost(db): Ghost<Database>, Ghost(pv): Ghost<Pred>) -> (r: SubEntry<'a>)
    requires
        1 <= workers <= MAX_WORKERS,
        env_ok(env, db),
        null_ctx_ok(env, ctx2@),
        forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==> #[trigger] row_in(env_row(db, env, tup), cls@),
        pv == exists_view(view_query(*sq), neg),
    ensures
        sub_entry_ok(db, env, pv, r),
        entry_total(db, env, pv, r),
    decreases fuel, 0nat,
{
    if fuel < 2 {
        return SubEntry::Plain;
    }
    let c = env.ctx.len();
    let hi = ctx2.len();
    let filt: &'a EQuery = match sq {
        EQuery::Project { input, .. } => &**input,
        _ => sq,
    };
    let (pred, tree): (&'a EPred, &'a EQuery) = match filt {
        EQuery::Filter { pred, input } => (pred, &**input),
        _ => { return SubEntry::Plain; },
    };
    proof {
        assert(view_query(*filt) == Query::Filter { pred: view_pred(*pred), input: Box::new(view_query(*tree)) });
        match sq {
            EQuery::Project { exprs, input } => {
                assert(view_query(*sq) == Query::Project { exprs: view_exprs(exprs@), input: Box::new(view_query(*filt)) });
            },
            _ => { assert(filt == sq); },
        }
    }
    let is_tree = match tree {
        EQuery::Product { .. } => true,
        EQuery::Table(_) => true,
        _ => false,
    };
    if !is_tree || !query_avoids(tree, c, hi) {
        return SubEntry::Plain;
    }
    let mut conjs: Vec<&'a EPred> = Vec::new();
    collect_conjs(pred, &mut conjs);
    let ghost pc = and_conjs(view_pred(*pred));
    proof {
        assert(conj_views(Seq::<&'a EPred>::empty()) =~= Seq::<Pred>::empty());
        assert(conj_views(conjs@) =~= pc);
    }
    // The one conjunct reading the outer row.
    let n = conjs.len();
    let mut e: usize = n;
    let mut k: usize = 0;
    while k < n
        invariant
            1 <= workers <= MAX_WORKERS,
            n == conjs@.len(),
            pc == conj_views(conjs@),
            k <= n,
            e == n || e < k,
            forall|x: int| 0 <= x < k && x != e ==> pred_reads(#[trigger] pc[x], skip_range(c as nat, hi as nat)),
        decreases n - k,
    {
        if !pred_avoids(conjs[k], c, hi) {
            if e < n {
                return SubEntry::Plain;
            }
            e = k;
        } else {
            proof { assert(pc[k as int] == view_pred(*conjs@[k as int])); }
        }
        k = k + 1;
    }
    if e >= n {
        return SubEntry::Plain;
    }
    let (i, o, key) = match corr_eq(conjs[e], c, hi) {
        Some(t) => t,
        None => { return SubEntry::Plain; },
    };
    proof { assert(pc[e as int] == view_pred(*conjs@[e as int])); }
    let rest = remove_at(&conjs, e);
    let ghost rv = conj_views(rest@);
    let ghost tv = view_query(*tree);
    let ghost qspec = block_query(tv, rv);
    proof {
        assert(rv == pc.remove(e as int));
        lemma_conjs_atoms(view_pred(*pred));
        assert forall|x: int| 0 <= x < rv.len() implies !(#[trigger] rv[x] is And)
            && pred_reads(rv[x], outer_reads(env)) by {
            let xx = if x < e { x } else { x + 1 };
            assert(rv[x] == pc[xx]);
        }
        if rv.len() > 0 {
            lemma_and_all_right(rv);
        }
        assert(block_spec(qspec, tv, conj_views(rest@)));
    }
    let s = match crate::agent::execution::query_evaluator::eval_block_q(fuel - 1, tree, rest, ctx2, env.tabs, workers, dispatch, Ghost(db), Ghost(qspec)) {
        Some(s) => s,
        None => { return SubEntry::Plain; },
    };
    let ienv = Env { ctx: ctx2, tabs: env.tabs, inputs: &s.inputs, posmap: &s.posmap };
    let vals = match key_values(&ienv, &s.rs, i, Ghost(db)) {
        Some(v) => v,
        None => { return SubEntry::Plain; },
    };
    let set = match build_set(&vals) {
        Some(st) => st,
        None => { return SubEntry::Plain; },
    };
    if o >= cls.len() {
        return SubEntry::Plain;
    }
    let ok_o = match cls[o] {
        VClass { kind: VKind::Int { .. }, nullable: false } => true,
        _ => false,
    };
    if !ok_o {
        return SubEntry::Plain;
    }
    let sch = schema_exec();
    let qi = match crate::engine_link::classes_exec::query_info_exec(&sch, cls, tree) {
        Some(q) => q,
        None => { return SubEntry::Plain; },
    };
    let ip = i - hi;
    if ip >= qi.cols.len() {
        return SubEntry::Plain;
    }
    let ok_i = match qi.cols[ip].kind {
        VKind::Int { .. } => true,
        _ => false,
    };
    if !ok_i || qi.cols.len() > usize::MAX - hi {
        return SubEntry::Plain;
    }
    let w = hi + qi.cols.len();
    match sq {
        EQuery::Project { exprs, input } => {
            if !cols_below_exec(exprs, w) {
                return SubEntry::Plain;
            }
        },
        _ => {},
    }
    proof {
        let srows = src_rows(db, s.inputs@, &s.rs);
        let c2 = svals_view(ctx2@);
        assert forall|x: int| 0 <= x < srows.len() implies ip < (#[trigger] srows[x]).len()
            && srows[x][ip as int] == Val::Int(vals@[x] as int) by {
            let tp = src_tuple(&s.rs, x);
            assert(env_row(db, &ienv, tp) == c2 + tuple_row(db, s.inputs@, tp));
            assert(srows[x] == tuple_row(db, s.inputs@, tp));
            assert(i < env_row(db, &ienv, tp).len());
            assert(c2.len() == hi);
        }
        assert(corr_facts(db, env, ctx2@, cls@, view_pred(*pred), tv, e as int, i as nat, o as nat, srows, vals@, qi.cols@));
        let fq = Query::Filter { pred: view_pred(*pred), input: Box::new(tv) };
        assert(view_query(*sq) == fq || (view_query(*sq) matches Query::Project { exprs, input }
            && *input == fq && cols_below(exprs, ctx2@.len() + qi.cols@.len())));
        assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) implies
            #[trigger] in_set_ok(db, env_row(db, env, tup), pv, *key, set, neg) by {
            lemma_exists_tuple(db, env, tup, ctx2@, cls@, view_query(*sq), view_pred(*pred), tv, e as int, i as nat,
                o as nat, srows, vals@, qi.cols@, *key, set, neg);
        }
        assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) implies
            #[trigger] eval_pred(db, env_row(db, env, tup), pv) is Ok by {
            assert(in_set_ok(db, env_row(db, env, tup), pv, *key, set, neg));
        }
    }
    SubEntry::InSet { key, set, neg }
}

// ------------------------------------------------------------------------------------------- grouped lookups

/// The group of the tuple's outer key values: `Some(Some(q))` group `q`, `Some(None)` no group, `None` undecided.
fn find_group<'a, 'b, 'c>(lk: &Lookup<'c>, env: &Env<'a, 'b>, tup: &Vec<u32>, Ghost(db): Ghost<Database>) -> (r: Option<Option<usize>>)
    requires
        env_ok(env, db),
        tuple_ok(db, env.inputs@, tup@),
        lookup_wf(*lk),
    ensures
        r matches Some(Some(q)) ==> q < lk.scal@.len() && group_hit(*lk, q as int, env_row(db, env, tup@)),
        r matches Some(None) ==> forall|q: int| 0 <= q < lk.scal@.len() ==> !#[trigger] group_hit(*lk, q, env_row(db, env, tup@)),
{
    let ghost row = env_row(db, env, tup@);
    let nk = lk.opos.len();
    let ix = &lk.ix;
    let x0 = match read_col(env, tup, lk.opos[0], Ghost(db)) {
        Some(SVal::Int(x)) => x,
        _ => { return None; },
    };
    if x0 < ix.lo || (x0 as i128 - ix.lo as i128) >= ix.head.len() as i128 {
        proof {
            assert forall|q: int| 0 <= q < lk.scal@.len() implies !#[trigger] group_hit(*lk, q, row) by {
                if group_hit(*lk, q, row) {
                    assert(row[lk.opos@[0] as int] == Val::Int(lk.gk@[0]@[q] as int));
                    assert(ix.lo as int <= ix.keys@[q] < ix.lo as int + ix.head@.len());
                }
            }
        }
        return Some(None);
    }
    let s = (x0 as i128 - ix.lo as i128) as usize;
    let start = ix.head[s];
    let mut cur = start;
    while cur != NONE_IX
        invariant
            env_ok(env, db),
            tuple_ok(db, env.inputs@, tup@),
            lookup_wf(*lk),
            *ix == lk.ix,
            row == env_row(db, env, tup@),
            nk == lk.opos@.len(),
            s < ix.head@.len(),
            s as int == x0 as int - ix.lo as int,
            row[lk.opos@[0] as int] == Val::Int(x0 as int),
            start == ix.head@[s as int],
            cur == NONE_IX || (cur as int) < ix.keys@.len(),
            cur == NONE_IX || in_chain(ix.next@, start, cur as int),
            forall|t: int| #[trigger] in_chain(ix.next@, start, t) && !in_chain(ix.next@, cur, t) ==> !group_hit(*lk, t, row),
            forall|t: int| in_chain(ix.next@, cur, t) ==> #[trigger] in_chain(ix.next@, start, t),
        decreases (if cur == NONE_IX { 0 } else { cur as int + 1 }),
    {
        let q = cur as usize;
        let mut m: usize = 0;
        let mut hit = true;
        while m < nk
            invariant
                env_ok(env, db),
                tuple_ok(db, env.inputs@, tup@),
                lookup_wf(*lk),
                row == env_row(db, env, tup@),
                nk == lk.opos@.len(),
                q < lk.scal@.len(),
                m <= nk,
                hit ==> forall|y: int| 0 <= y < m ==> row[#[trigger] lk.opos@[y] as int] == Val::Int(lk.gk@[y]@[q as int] as int),
                !hit ==> !group_hit(*lk, q as int, row),
            decreases nk - m,
        {
            if hit {
                proof { assert(lk.gk@[m as int]@.len() == lk.scal@.len()); }
                let want = lk.gk[m][q];
                match read_col(env, tup, lk.opos[m], Ghost(db)) {
                    Some(SVal::Int(x)) => {
                        if x != want {
                            hit = false;
                        }
                    },
                    _ => { return None; },
                }
            }
            m = m + 1;
        }
        if hit {
            return Some(Some(q));
        }
        let nx = ix.next[q];
        proof {
            assert(ix.next@[q as int] == NONE_IX || ix.next@[q as int] < q);
            assert forall|t: int| #[trigger] in_chain(ix.next@, cur, t) == (t == q as int || in_chain(ix.next@, nx, t)) by {}
            assert forall|t: int| #[trigger] in_chain(ix.next@, start, t) && !in_chain(ix.next@, nx, t) implies !group_hit(*lk, t, row) by {
                if in_chain(ix.next@, cur, t) {
                    assert(t == q as int);
                }
            }
            assert forall|t: int| in_chain(ix.next@, nx, t) implies #[trigger] in_chain(ix.next@, start, t) by {
                assert(in_chain(ix.next@, cur, t));
            }
            if nx != NONE_IX {
                assert(in_chain(ix.next@, nx, nx as int));
                assert(in_chain(ix.next@, start, nx as int));
            }
        }
        cur = nx;
    }
    proof {
        assert forall|q: int| 0 <= q < lk.scal@.len() implies !#[trigger] group_hit(*lk, q, row) by {
            if group_hit(*lk, q, row) {
                assert(row[lk.opos@[0] as int] == Val::Int(lk.gk@[0]@[q] as int));
                assert(ix.keys@[q] == lk.gk@[0]@[q]);
                assert(in_chain(ix.next@, ix.head@[ix.keys@[q] - ix.lo], q));
                assert(!in_chain(ix.next@, NONE_IX, q));
            }
        }
    }
    Some(None)
}

fn copy_ints(v: &Vec<i64>) -> (r: Vec<i64>)
    ensures r@ == v@,
{
    let n = v.len();
    let mut r: Vec<i64> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            n == v@.len(),
            i <= n,
            r@ == v@.subrange(0, i as int),
        decreases n - i,
    {
        r.push(v[i]);
        i = i + 1;
    }
    proof { assert(r@ =~= v@); }
    r
}

/// The key index of the groups' first keys (`None`: their range exceeds `KIX_RANGE_MAX`).
fn build_lookup<'a>(opos: Vec<usize>, gk: Vec<Vec<i64>>, scal: Vec<SVal<'a>>, dflt: SVal<'a>) -> (r: Option<Lookup<'a>>)
    requires
        opos@.len() >= 1,
        gk@.len() == opos@.len(),
        forall|m: int| 0 <= m < opos@.len() ==> (#[trigger] gk@[m])@.len() == scal@.len(),
    ensures
        r matches Some(lk) ==> lookup_wf(lk) && lk.opos@ == opos@ && lk.gk@ == gk@ && lk.scal@ == scal@ && lk.dflt == dflt,
{
    let k0 = copy_ints(&gk[0]);
    let ix = build_kix(k0)?;
    let lk = Lookup { opos, gk, scal, dflt, ix };
    Some(lk)
}

/// The value of an aggregate over no rows (COUNT 0, every other aggregate NULL).
fn empty_agg(a: &EAgg) -> (r: SVal<'static>)
    ensures agg_value(view_agg(*a), Seq::<Val>::empty()) == Ok::<Val, SqlError>(r@), sval_ok(r),
    decreases a,
{
    match a {
        EAgg::CountStar => SVal::Int(0),
        EAgg::Count(_) => SVal::Int(0),
        EAgg::DistinctAgg(inner) => {
            proof {
                assert(crate::spec::equality::distinct_vals(Seq::<Val>::empty()) == Seq::<Val>::empty());
            }
            empty_agg(inner)
        },
        EAgg::Sum { .. } => SVal::Null,
        EAgg::Min(_) => SVal::Null,
        EAgg::Max(_) => SVal::Null,
        EAgg::Avg { .. } => SVal::Null,
    }
}

fn empty_agg_row(aggs: &Vec<EAgg>) -> (r: Vec<SVal<'static>>)
    ensures
        agg_row(view_aggs(aggs@), Seq::<Row>::empty()) == Ok::<Row, SqlError>(svals_view(r@)),
        svals_ok(r@),
        r@.len() == aggs@.len(),
{
    let n = aggs.len();
    let mut r: Vec<SVal<'static>> = Vec::with_capacity(n);
    let mut j: usize = 0;
    while j < n
        invariant
            n == aggs@.len(),
            j <= n,
            r@.len() == j,
            svals_ok(r@),
            forall|x: int| 0 <= x < j ==> agg_value(view_agg(aggs@[x]), Seq::<Val>::empty()) == Ok::<Val, SqlError>(#[trigger] r@[x]@),
        decreases n - j,
    {
        let v = empty_agg(&aggs[j]);
        r.push(v);
        j = j + 1;
    }
    proof {
        let va = view_aggs(aggs@);
        crate::exec::ast::lemma_view_aggs_index(aggs@);
        let rs = Seq::new(va.len(), |x: int| agg_value(va[x], crate::spec::relation::column(Seq::<Row>::empty(), x)));
        assert forall|x: int| 0 <= x < rs.len() implies #[trigger] rs[x] == Ok::<Val, SqlError>(svals_view(r@)[x]) by {
            assert(crate::spec::relation::column(Seq::<Row>::empty(), x) =~= Seq::<Val>::empty());
            assert(va[x] == view_agg(aggs@[x]));
        }
        crate::bridge::collect::lemma_collect_all(rs, svals_view(r@));
    }
    r
}

// ------------------------------------------------------------------------------------------- correlated aggregates

/// The conjuncts `pc` of a correlated WHERE, split: the rest `rv` (`rv[r] == pc[rmap[r]]`) and the key equalities
/// (`pc[kc[m]]` relates the inner position `ki[m]` and the outer position `ko[m]`); every conjunct is one of them
/// (`slot[j]`: its rest index, or `-m - 1` for key `m`).
pub open spec fn decor_split_ok(pc: Seq<Pred>, rv: Seq<Pred>, rmap: Seq<int>, slot: Seq<int>, kc: Seq<int>, ki: Seq<usize>,
    ko: Seq<usize>) -> bool {
    &&& rmap.len() == rv.len()
    &&& slot.len() == pc.len()
    &&& kc.len() == ki.len() && ko.len() == ki.len()
    &&& forall|r: int| 0 <= r < rv.len() ==> 0 <= #[trigger] rmap[r] < pc.len() && rv[r] == pc[rmap[r]]
    &&& forall|m: int| 0 <= m < kc.len() ==> 0 <= #[trigger] kc[m] < pc.len()
            && corr_eq_view(pc[kc[m]], ki[m] as nat, ko[m] as nat)
    &&& forall|j: int| 0 <= j < pc.len() ==> (0 <= #[trigger] slot[j] < rv.len() && rv[slot[j]] == pc[j])
            || (slot[j] < 0 && -slot[j] - 1 < ki.len() && corr_eq_view(pc[j], ki[-slot[j] - 1] as nat, ko[-slot[j] - 1] as nat))
}

/// The inner key tuple of an inner row (row positions `ki[m] - hi`).
#[verifier::opaque]
pub open spec fn key_tuple(ki: Seq<usize>, hi: nat, r: Row) -> Row {
    Seq::new(ki.len(), |m: int| r[ki[m] - hi])
}

pub open spec fn keyf(ki: Seq<usize>, hi: nat) -> spec_fn(Row) -> Row {
    |r: Row| key_tuple(ki, hi, r)
}

#[verifier::opaque]
pub open spec fn okey(row: Row, ko: Seq<usize>) -> Row {
    Seq::new(ko.len(), |m: int| row[ko[m] as int])
}

pub proof fn lemma_key_tuples(ki: Seq<usize>, hi: nat, r: Row, row: Row, ko: Seq<usize>)
    ensures
        key_tuple(ki, hi, r).len() == ki.len(),
        forall|m: int| 0 <= m < ki.len() ==> #[trigger] key_tuple(ki, hi, r)[m] == r[ki[m] - hi],
        okey(row, ko).len() == ko.len(),
        forall|m: int| 0 <= m < ko.len() ==> #[trigger] okey(row, ko)[m] == row[ko[m] as int],
{
    reveal(key_tuple);
    reveal(okey);
}

pub open spec fn argf(db: Database, ctx: Row, aggs: Seq<Agg>) -> spec_fn(Row) -> Row {
    |r: Row| agg_args(db, ctx + r, aggs)->Ok_0
}

proof fn lemma_key_eq(db: Database, env: Row, pe: Pred, i: nat, o: nat, u: Val, x: int)
    requires
        corr_eq_view(pe, i, o),
        i < env.len(), o < env.len(),
        env[i as int] == u, env[o as int] == Val::Int(x),
        u is Null || u is Int,
    ensures
        eval_pred(db, env, pe) is Ok,
        (eval_pred(db, env, pe)->Ok_0 is True) == crate::spec::equality::val_not_distinct(u, Val::Int(x)),
{
    assert(eval_expr(db, env, Expr::Col(i)) == Ok::<Val, SqlError>(u));
    assert(eval_expr(db, env, Expr::Col(o)) == Ok::<Val, SqlError>(Val::Int(x)));
    if u is Int {
        assert(compare(u, Val::Int(x)) == Some(crate::spec::numeric::sign(u->Int_0 - x)));
        assert(compare(Val::Int(x), u) == Some(crate::spec::numeric::sign(x - u->Int_0)));
    }
    if pe == (Pred::Cmp { op: CmpOp::Eq, a: Expr::Col(i), b: Expr::Col(o) }) {
        assert(eval_pred(db, env, pe) == cmp_truth(CmpOp::Eq, u, Val::Int(x)));
    } else {
        assert(eval_pred(db, env, pe) == cmp_truth(CmpOp::Eq, Val::Int(x), u));
    }
}

proof fn lemma_pair_multi(db: Database, row: Row, c2: Row, r: Row, p: Pred, rv: Seq<Pred>, rmap: Seq<int>, slot: Seq<int>,
    kc: Seq<int>, ki: Seq<usize>, ko: Seq<usize>, rd: Reads)
    requires
        decor_split_ok(and_conjs(p), rv, rmap, slot, kc, ki, ko),
        row.len() == c2.len(),
        forall|m: int| 0 <= m < ki.len() ==> (#[trigger] ko[m]) < row.len() <= ki[m] < row.len() + r.len()
            && row[ko[m] as int] is Int && (r[ki[m] - row.len()] is Null || r[ki[m] - row.len()] is Int),
        env_agree(row, c2, rd),
        db_agree(db, db, rd),
        forall|k: int| 0 <= k < rv.len() ==> pred_reads(#[trigger] rv[k], rd),
        conjs_ok(db, c2 + r, rv),
    ensures
        eval_pred(db, row + r, p) is Ok,
        (eval_pred(db, row + r, p)->Ok_0 is True)
            == crate::engine_link::decorrelate::key_keeps(rest_true(db, c2, rv), keyf(ki, row.len()), okey(row, ko))(r),
{
    let pc = and_conjs(p);
    let env = row + r;
    let hi = row.len();
    let kf = keyf(ki, hi)(r);
    let ok = okey(row, ko);
    lemma_key_tuples(ki, hi, r, row, ko);
    crate::engine_link::locality::lemma_env_agree_push(row, c2, r, rd);
    assert forall|k: int| 0 <= k < rv.len() implies #[trigger] eval_pred(db, env, rv[k]) == eval_pred(db, c2 + r, rv[k]) by {
        crate::engine_link::locality::lemma_pred_local(db, db, env, c2 + r, rv[k], rd);
    }
    assert forall|m: int| 0 <= m < ki.len() implies {
        &&& eval_pred(db, env, #[trigger] pc[kc[m]]) is Ok
        &&& (eval_pred(db, env, pc[kc[m]])->Ok_0 is True) == crate::spec::equality::val_not_distinct(kf[m], ok[m])
    } by {
        assert(env[ki[m] as int] == r[ki[m] - hi]);
        assert(env[ko[m] as int] == row[ko[m] as int]);
        lemma_key_eq(db, env, pc[kc[m]], ki[m] as nat, ko[m] as nat, r[ki[m] - hi], row[ko[m] as int]->Int_0);
    }
    assert forall|j: int| 0 <= j < pc.len() && slot[j] < 0 implies {
        &&& eval_pred(db, env, #[trigger] pc[j]) is Ok
        &&& (eval_pred(db, env, pc[j])->Ok_0 is True)
            == crate::spec::equality::val_not_distinct(kf[-slot[j] - 1], ok[-slot[j] - 1])
    } by {
        let m = -slot[j] - 1;
        assert(env[ki[m] as int] == r[ki[m] - hi]);
        assert(env[ko[m] as int] == row[ko[m] as int]);
        lemma_key_eq(db, env, pc[j], ki[m] as nat, ko[m] as nat, r[ki[m] - hi], row[ko[m] as int]->Int_0);
    }
    assert(conjs_ok(db, env, pc)) by {
        assert forall|j: int| 0 <= j < pc.len() implies #[trigger] eval_pred(db, env, pc[j]) is Ok by {
            if slot[j] >= 0 {
                assert(eval_pred(db, c2 + r, rv[slot[j]]) is Ok);
            }
        }
    }
    lemma_and_conjs_eval(db, env, p);
    let want = crate::engine_link::decorrelate::key_keeps(rest_true(db, c2, rv), keyf(ki, hi), ok)(r);
    if conjs_true(db, env, pc) {
        assert forall|k: int| 0 <= k < rv.len() implies #[trigger] eval_pred(db, c2 + r, rv[k]) == Ok::<Truth, SqlError>(Truth::True) by {
            assert(eval_pred(db, env, pc[rmap[k]]) == Ok::<Truth, SqlError>(Truth::True));
        }
        assert forall|m: int| 0 <= m < kf.len() implies crate::spec::equality::val_not_distinct(#[trigger] kf[m], ok[m]) by {
            assert(eval_pred(db, env, pc[kc[m]]) == Ok::<Truth, SqlError>(Truth::True));
        }
        assert(want);
    }
    if want {
        assert forall|j: int| 0 <= j < pc.len() implies #[trigger] eval_pred(db, env, pc[j]) == Ok::<Truth, SqlError>(Truth::True) by {
            if slot[j] >= 0 {
                assert(eval_pred(db, c2 + r, rv[slot[j]]) == Ok::<Truth, SqlError>(Truth::True));
            } else {
                let m = -slot[j] - 1;
                assert(crate::spec::equality::val_not_distinct(kf[m], ok[m]));
            }
        }
    }
}

proof fn lemma_key_cols(db: Database, c2: Row, r: Row, ki: Seq<usize>)
    requires forall|m: int| 0 <= m < ki.len() ==> c2.len() <= #[trigger] ki[m] < c2.len() + r.len(),
    ensures eval_exprs(db, c2 + r, crate::agent::aggregation::group_by_key_columns::key_cols(ki)) == Ok::<Row, SqlError>(keyf(ki, c2.len())(r)),
{
    let env = c2 + r;
    let es = crate::agent::aggregation::group_by_key_columns::key_cols(ki);
    let rs = expr_results(db, env, es);
    lemma_expr_results_index(db, env, es);
    let kf = keyf(ki, c2.len())(r);
    lemma_key_tuples(ki, c2.len(), r, r, ki);
    assert forall|m: int| 0 <= m < rs.len() implies #[trigger] rs[m] == Ok::<Val, SqlError>(kf[m]) by {
        assert(es[m] == Expr::Col(ki[m] as nat));
        assert(env[ki[m] as int] == r[ki[m] - c2.len()]);
    }
    crate::bridge::collect::lemma_collect_all(rs, kf);
}

/// The static facts of a correlated scalar-aggregate plan: the subquery's WHERE `p` over `tree` splits into the rest
/// `rv` and the key equalities (inner `ki`, outer `ko`), `tree`, `rv` and the aggregates read no outer position, the
/// tree's rows lie in `qi_cols`, the outer keys are non-NULL integers and the inner ones NULL or integers, and `grows`
/// are, as a bag, the GROUP BY on the inner keys of the inner block's rows in the null context.
pub open spec fn agg_facts<'a, 'b>(db: Database, env: &Env<'a, 'b>, ctx2: Seq<SVal<'a>>, cls: Seq<VClass>, p: Pred,
    tree: Query, aggs: Seq<Agg>, rv: Seq<Pred>, rmap: Seq<int>, slot: Seq<int>, kc: Seq<int>, ki: Seq<usize>,
    ko: Seq<usize>, qi_cols: Seq<VClass>, grows: Seq<Row>) -> bool {
    let hi = ctx2.len();
    &&& env_ok(env, db)
    &&& null_ctx_ok(env, ctx2)
    &&& forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==> #[trigger] row_in(env_row(db, env, tup), cls)
    &&& decor_split_ok(and_conjs(p), rv, rmap, slot, kc, ki, ko)
    &&& ki.len() >= 1
    &&& forall|m: int| 0 <= m < ki.len() ==> (#[trigger] ko[m]) < hi <= ki[m] < hi + qi_cols.len() && ko[m] < cls.len()
            && cls[ko[m] as int].kind is Int && !cls[ko[m] as int].nullable && qi_cols[ki[m] - hi].kind is Int
    &&& crate::engine_link::classes::query_info(db.schema, cls, tree) matches Some(qi) && qi.cols == qi_cols
    &&& query_reads(tree, outer_reads(env))
    &&& crate::engine_link::locality::aggs_reads(aggs, outer_reads(env))
    &&& forall|k: int| 0 <= k < rv.len() ==> pred_reads(#[trigger] rv[k], outer_reads(env))
    &&& forall|k: int| 0 <= k < rv.len() ==> !(#[trigger] rv[k] is And)
    &&& bag_ok(db, svals_view(ctx2), agg_group_query(tree, aggs, rv, ki), grows)
}

pub open spec fn agg_group_query(tree: Query, aggs: Seq<Agg>, rv: Seq<Pred>, ki: Seq<usize>) -> Query {
    Query::GroupBy { keys: crate::agent::aggregation::group_by_key_columns::key_cols(ki), aggs, input: Box::new(block_query(tree, rv)) }
}

pub open spec fn inner_rows(db: Database, ctx2: Row, tree: Query, rv: Seq<Pred>) -> Seq<Row> {
    keep(eval_query(db, ctx2, tree)->Ok_0, rest_true(db, ctx2, rv))
}

proof fn lemma_agg_groups(db: Database, c2: Row, tree: Query, aggs: Seq<Agg>, rv: Seq<Pred>, ki: Seq<usize>,
    qi_cols: Seq<VClass>, grows: Seq<Row>)
    requires
        bag_ok(db, c2, agg_group_query(tree, aggs, rv, ki), grows),
        forall|k: int| 0 <= k < rv.len() ==> !(#[trigger] rv[k] is And),
        eval_query(db, c2, tree) is Ok,
        crate::engine_link::classes::rows_in(eval_query(db, c2, tree)->Ok_0, qi_cols),
        forall|m: int| 0 <= m < ki.len() ==> c2.len() <= #[trigger] ki[m] < c2.len() + qi_cols.len(),
    ensures ({
        let s0 = inner_rows(db, c2, tree, rv);
        let ks0 = s0.map_values(keyf(ki, c2.len()));
        let args0 = s0.map_values(argf(db, c2, aggs));
        let ks = crate::spec::equality::distinct_rows(ks0);
        let gr = eval_query(db, c2, agg_group_query(tree, aggs, rv, ki))->Ok_0;
        &&& forall|j: int| 0 <= j < s0.len() ==> #[trigger] agg_args(db, c2 + s0[j], aggs) is Ok
        &&& gr.len() == ks.len()
        &&& forall|g: int| 0 <= g < ks.len() ==> #[trigger] agg_row(aggs, group_members(ks0, args0, ks[g])) is Ok
                && gr[g] == ks[g] + agg_row(aggs, group_members(ks0, args0, ks[g]))->Ok_0
    }),
{
    let s0 = inner_rows(db, c2, tree, rv);
    let t = eval_query(db, c2, tree)->Ok_0;
    let qb = block_query(tree, rv);
    let keys = crate::agent::aggregation::group_by_key_columns::key_cols(ki);
    crate::exec::relational::domain::lemma_eval_group_by(db, c2, keys, aggs, Box::new(qb));
    lemma_rest_filter(db, c2, tree, rv);
    assert(eval_query(db, c2, qb)->Ok_0 == s0);
    let gir = crate::exec::relational::domain::group_input_results(db, c2, s0, keys, aggs);
    assert(collect(gir) is Ok);
    lemma_group_prepared(db, c2, t, s0, rest_true(db, c2, rv), ki, aggs, qi_cols);
    let ks0 = s0.map_values(keyf(ki, c2.len()));
    let args0 = s0.map_values(argf(db, c2, aggs));
    let prepared = collect(gir)->Ok_0;
    assert(eval_query(db, c2, agg_group_query(tree, aggs, rv, ki))
        == collect(crate::exec::relational::domain::group_results(aggs, ks0, args0)));
    lemma_group_results(aggs, ks0, args0);
}

proof fn lemma_group_prepared(db: Database, c2: Row, t: Seq<Row>, s0: Seq<Row>, resid: spec_fn(Row) -> bool,
    ki: Seq<usize>, aggs: Seq<Agg>, qi_cols: Seq<VClass>)
    requires
        s0 == keep(t, resid),
        crate::engine_link::classes::rows_in(t, qi_cols),
        forall|m: int| 0 <= m < ki.len() ==> c2.len() <= #[trigger] ki[m] < c2.len() + qi_cols.len(),
        collect(crate::exec::relational::domain::group_input_results(db, c2, s0, crate::agent::aggregation::group_by_key_columns::key_cols(ki), aggs)) is Ok,
    ensures ({
        let prepared = collect(crate::exec::relational::domain::group_input_results(db, c2, s0, crate::agent::aggregation::group_by_key_columns::key_cols(ki), aggs))->Ok_0;
        &&& forall|j: int| 0 <= j < s0.len() ==> #[trigger] agg_args(db, c2 + s0[j], aggs) is Ok
        &&& prepared.map_values(|p: (Row, Row)| p.0) == s0.map_values(keyf(ki, c2.len()))
        &&& prepared.map_values(|p: (Row, Row)| p.1) == s0.map_values(argf(db, c2, aggs))
    }),
{
    hide(crate::exec::relational::domain::group_input_results);
    hide(agg_args);
    hide(eval_exprs);
    let keys = crate::agent::aggregation::group_by_key_columns::key_cols(ki);
    let gir = crate::exec::relational::domain::group_input_results(db, c2, s0, keys, aggs);
    crate::bridge::collect::lemma_collect_ok(gir);
    let prepared = collect(gir)->Ok_0;
    crate::link::join::lemma_keep_members(t, resid);
    lemma_gir_len(db, c2, s0, keys, aggs);
    assert forall|j: int| 0 <= j < s0.len() implies #[trigger] agg_args(db, c2 + s0[j], aggs) is Ok
        && prepared[j] == (keyf(ki, c2.len())(s0[j]), argf(db, c2, aggs)(s0[j])) by {
        assert(t.contains(s0[j]));
        let x = choose|x: int| 0 <= x < t.len() && t[x] == s0[j];
        assert(row_in(t[x], qi_cols));
        lemma_key_cols(db, c2, s0[j], ki);
        assert(gir[j] is Ok);
        lemma_gir_index(db, c2, s0, keys, aggs, j);
    }
    assert(prepared.len() == s0.len());
    assert forall|j: int| 0 <= j < s0.len() implies prepared.map_values(|p: (Row, Row)| p.0)[j]
        == #[trigger] s0.map_values(keyf(ki, c2.len()))[j] && prepared.map_values(|p: (Row, Row)| p.1)[j] == s0.map_values(argf(db, c2, aggs))[j] by {
        assert(prepared[j] == (keyf(ki, c2.len())(s0[j]), argf(db, c2, aggs)(s0[j])));
    }
    assert(prepared.map_values(|p: (Row, Row)| p.0) =~= s0.map_values(keyf(ki, c2.len())));
    assert(prepared.map_values(|p: (Row, Row)| p.1) =~= s0.map_values(argf(db, c2, aggs)));
}

proof fn lemma_gir_len(db: Database, c2: Row, s0: Seq<Row>, keys: Seq<Expr>, aggs: Seq<Agg>)
    ensures crate::exec::relational::domain::group_input_results(db, c2, s0, keys, aggs).len() == s0.len(),
{
}

proof fn lemma_gir_index(db: Database, c2: Row, s0: Seq<Row>, keys: Seq<Expr>, aggs: Seq<Agg>, j: int)
    requires 0 <= j < s0.len(),
    ensures
        crate::exec::relational::domain::group_input_results(db, c2, s0, keys, aggs)[j] == match eval_exprs(db, c2 + s0[j], keys) {
            Err(err) => Err(err),
            Ok(k) => match agg_args(db, c2 + s0[j], aggs) {
                Err(err) => Err(err),
                Ok(a) => Ok::<(Row, Row), SqlError>((k, a)),
            },
        },
{
}

proof fn lemma_group_input_ok(db: Database, c2: Row, keys: Seq<Expr>, aggs: Seq<Agg>, qb: Query)
    requires eval_query(db, c2, Query::GroupBy { keys, aggs, input: Box::new(qb) }) is Ok,
    ensures eval_query(db, c2, qb) is Ok,
{
    crate::exec::relational::domain::lemma_eval_group_by(db, c2, keys, aggs, Box::new(qb));
}

proof fn lemma_group_results(aggs: Seq<Agg>, ks0: Seq<Row>, args0: Seq<Row>)
    requires collect(crate::exec::relational::domain::group_results(aggs, ks0, args0)) is Ok,
    ensures ({
        let ks = crate::spec::equality::distinct_rows(ks0);
        let gr = collect(crate::exec::relational::domain::group_results(aggs, ks0, args0))->Ok_0;
        &&& gr.len() == ks.len()
        &&& forall|g: int| 0 <= g < ks.len() ==> #[trigger] agg_row(aggs, group_members(ks0, args0, ks[g])) is Ok
                && gr[g] == ks[g] + agg_row(aggs, group_members(ks0, args0, ks[g]))->Ok_0
    }),
{
    let grs = crate::exec::relational::domain::group_results(aggs, ks0, args0);
    crate::bridge::collect::lemma_collect_ok(grs);
    let ks = crate::spec::equality::distinct_rows(ks0);
    assert forall|g: int| 0 <= g < ks.len() implies #[trigger] agg_row(aggs, group_members(ks0, args0, ks[g])) is Ok
        && collect(grs)->Ok_0[g] == ks[g] + agg_row(aggs, group_members(ks0, args0, ks[g]))->Ok_0 by {
        assert(grs[g] is Ok);
    }
}

proof fn lemma_agg_row_len(aggs: Seq<Agg>, args: Seq<Row>)
    requires agg_row(aggs, args) is Ok,
    ensures agg_row(aggs, args)->Ok_0.len() == aggs.len(),
{
    crate::bridge::collect::lemma_collect_ok(Seq::new(aggs.len(), |j: int| agg_value(aggs[j], crate::spec::relation::column(args, j))));
}

proof fn lemma_int_keys_same(a: Row, b: Row)
    requires
        a.len() == b.len(),
        forall|m: int| 0 <= m < a.len() ==> (#[trigger] a[m]) is Int && a[m] == b[m],
    ensures crate::spec::equality::row_not_distinct(a, b),
{
    assert forall|m: int| 0 <= m < a.len() implies crate::spec::equality::val_not_distinct(#[trigger] a[m], b[m]) by {
        assert(compare(a[m], b[m]) == Some(crate::spec::numeric::sign(a[m]->Int_0 - b[m]->Int_0)));
    }
}

proof fn lemma_hit(aggs: Seq<Agg>, ks0: Seq<Row>, args0: Seq<Row>, gr: Seq<Row>, grows: Seq<Row>, nk: nat, k: Row, q: int)
    requires
        gr.len() == crate::spec::equality::distinct_rows(ks0).len(),
        forall|g: int| 0 <= g < gr.len() ==> #[trigger] agg_row(aggs, group_members(ks0, args0, crate::spec::equality::distinct_rows(ks0)[g])) is Ok
            && gr[g] == crate::spec::equality::distinct_rows(ks0)[g] + agg_row(aggs, group_members(ks0, args0, crate::spec::equality::distinct_rows(ks0)[g]))->Ok_0,
        gr.to_multiset() == grows.to_multiset(),
        0 <= q < grows.len(),
        grows[q].len() == nk + aggs.len(),
        k.len() == nk,
        forall|m: int| 0 <= m < nk ==> (#[trigger] k[m]) is Int && grows[q][m] == k[m],
    ensures
        agg_row(aggs, group_members(ks0, args0, k)) == Ok::<Row, SqlError>(grows[q].subrange(nk as int, (nk + aggs.len()) as int)),
{
    let ks = crate::spec::equality::distinct_rows(ks0);
    let x = lemma_bag_contains(gr, grows, q);
    let ar = agg_row(aggs, group_members(ks0, args0, ks[x]))->Ok_0;
    lemma_agg_row_len(aggs, group_members(ks0, args0, ks[x]));
    assert(gr[x] == ks[x] + ar);
    assert(gr[x] == grows[q]);
    assert(ks[x].len() == nk);
    assert forall|m: int| 0 <= m < nk implies (#[trigger] ks[x][m]) is Int && ks[x][m] == k[m] by {
        assert((ks[x] + ar)[m] == ks[x][m]);
        assert(gr[x][m] == ks[x][m]);
        assert(gr[x][m] == grows[q][m]);
        assert(grows[q][m] == k[m]);
    }
    lemma_int_keys_same(ks[x], k);
    crate::engine_link::decorrelate::lemma_lookup_group(ks0, args0, k);
    assert(grows[q].subrange(nk as int, (nk + aggs.len()) as int) =~= ar) by {
        assert forall|j: int| 0 <= j < ar.len() implies grows[q].subrange(nk as int, (nk + aggs.len()) as int)[j] == #[trigger] ar[j] by {
            assert(gr[x][nk + j] == ar[j]);
        }
    }
}

proof fn lemma_miss(aggs: Seq<Agg>, ks0: Seq<Row>, args0: Seq<Row>, gr: Seq<Row>, grows: Seq<Row>, nk: nat, k: Row)
    requires
        gr.len() == crate::spec::equality::distinct_rows(ks0).len(),
        forall|g: int| 0 <= g < gr.len() ==> #[trigger] agg_row(aggs, group_members(ks0, args0, crate::spec::equality::distinct_rows(ks0)[g])) is Ok
            && gr[g] == crate::spec::equality::distinct_rows(ks0)[g] + agg_row(aggs, group_members(ks0, args0, crate::spec::equality::distinct_rows(ks0)[g]))->Ok_0,
        gr.to_multiset() == grows.to_multiset(),
        k.len() == nk,
        forall|m: int| 0 <= m < nk ==> (#[trigger] k[m]) is Int,
        forall|q: int| 0 <= q < grows.len() ==> (#[trigger] grows[q]).len() == nk + aggs.len()
            && (forall|m: int| 0 <= m < nk ==> (#[trigger] grows[q][m]) is Int)
            && !(forall|m: int| 0 <= m < nk ==> #[trigger] grows[q][m] == k[m]),
    ensures
        group_members(ks0, args0, k) == Seq::<Row>::empty(),
{
    let ks = crate::spec::equality::distinct_rows(ks0);
    assert forall|g: int| 0 <= g < ks.len() implies !crate::spec::equality::row_not_distinct(#[trigger] ks[g], k) by {
        let q = lemma_bag_contains(grows, gr, g);
        let ar = agg_row(aggs, group_members(ks0, args0, ks[g]))->Ok_0;
        lemma_agg_row_len(aggs, group_members(ks0, args0, ks[g]));
        assert(gr[g] == ks[g] + ar);
        assert(ks[g].len() == nk);
        let m = choose|m: int| 0 <= m < nk && !(#[trigger] grows[q][m] == k[m]);
        assert(gr[g][m] == ks[g][m]);
        assert(compare(ks[g][m], k[m]) == Some(crate::spec::numeric::sign(ks[g][m]->Int_0 - k[m]->Int_0)));
        assert(!crate::spec::equality::val_not_distinct(ks[g][m], k[m]));
    }
    crate::engine_link::decorrelate::lemma_lookup_group(ks0, args0, k);
}

proof fn lemma_agg_pair(db: Database, row: Row, c2: Row, t: Seq<Row>, j: int, p: Pred, rv: Seq<Pred>, rmap: Seq<int>,
    slot: Seq<int>, kc: Seq<int>, ki: Seq<usize>, ko: Seq<usize>, rd: Reads, qi_cols: Seq<VClass>)
    requires
        0 <= j < t.len(),
        crate::engine_link::classes::rows_in(t, qi_cols),
        decor_split_ok(and_conjs(p), rv, rmap, slot, kc, ki, ko),
        row.len() == c2.len(),
        forall|m: int| 0 <= m < ki.len() ==> (#[trigger] ko[m]) < row.len() <= ki[m] < row.len() + qi_cols.len()
            && row[ko[m] as int] is Int && qi_cols[ki[m] - row.len()].kind is Int,
        env_agree(row, c2, rd),
        db_agree(db, db, rd),
        forall|k: int| 0 <= k < rv.len() ==> pred_reads(#[trigger] rv[k], rd),
        conjs_ok(db, c2 + t[j], rv),
    ensures
        eval_pred(db, row + t[j], p) is Ok,
        (eval_pred(db, row + t[j], p)->Ok_0 is True)
            == crate::engine_link::decorrelate::key_keeps(rest_true(db, c2, rv), keyf(ki, row.len()), okey(row, ko))(t[j]),
{
    assert(row_in(t[j], qi_cols));
    assert forall|m: int| 0 <= m < ki.len() implies (#[trigger] ko[m]) < row.len() <= ki[m] < row.len() + t[j].len()
        && row[ko[m] as int] is Int && (t[j][ki[m] - row.len()] is Null || t[j][ki[m] - row.len()] is Int) by {
        assert(in_class(t[j][ki[m] - row.len()], qi_cols[ki[m] - row.len()]));
    }
    lemma_pair_multi(db, row, c2, t[j], p, rv, rmap, slot, kc, ki, ko, rd);
}

proof fn lemma_agg_tuple<'a, 'b>(db: Database, env: &Env<'a, 'b>, tup: Seq<u32>, ctx2: Seq<SVal<'a>>, cls: Seq<VClass>,
    p: Pred, tree: Query, aggs: Seq<Agg>, rv: Seq<Pred>, rmap: Seq<int>, slot: Seq<int>, kc: Seq<int>, ki: Seq<usize>,
    ko: Seq<usize>, qi_cols: Seq<VClass>, grows: Seq<Row>)
    requires
        agg_facts(db, env, ctx2, cls, p, tree, aggs, rv, rmap, slot, kc, ki, ko, qi_cols, grows),
        full_tuple(db, env.inputs@, tup),
    ensures ({
        let row = env_row(db, env, tup);
        let c2 = svals_view(ctx2);
        let s0 = inner_rows(db, c2, tree, rv);
        &&& row.len() == ctx2.len()
        &&& forall|m: int| 0 <= m < ko.len() ==> (#[trigger] row[ko[m] as int]) is Int
        &&& eval_query(db, c2, tree) is Ok
        &&& crate::engine_link::classes::rows_in(eval_query(db, c2, tree)->Ok_0, qi_cols)
        &&& eval_query(db, row, Query::Aggregate { aggs, input: Box::new(Query::Filter { pred: p, input: Box::new(tree) }) })
            == match agg_row(aggs, group_members(s0.map_values(keyf(ki, c2.len())), s0.map_values(argf(db, c2, aggs)), okey(row, ko))) {
                Ok(r) => Ok::<Relation, SqlError>(seq![r]),
                Err(e) => Err::<Relation, SqlError>(e),
            }
    }),
{
    let row = env_row(db, env, tup);
    let c2 = svals_view(ctx2);
    let hi = ctx2.len();
    let rd = outer_reads(env);
    lemma_row_agree(db, env, tup, ctx2);
    assert(row_in(row, cls));
    assert forall|m: int| 0 <= m < ko.len() implies (#[trigger] row[ko[m] as int]) is Int by {
        assert(in_class(row[ko[m] as int], cls[ko[m] as int]));
    }
    let qb = block_query(tree, rv);
    lemma_group_input_ok(db, c2, crate::agent::aggregation::group_by_key_columns::key_cols(ki), aggs, qb);
    lemma_rest_filter(db, c2, tree, rv);
    lemma_once(db, env, tup, ctx2, tree);
    let t = eval_query(db, row, tree)->Ok_0;
    crate::engine_link::classes_sound::lemma_query_sound(db, row, cls, tree);
    let resid = rest_true(db, c2, rv);
    let kf = keyf(ki, hi);
    let k = okey(row, ko);
    let af = argf(db, c2, aggs);
    let kk = crate::engine_link::decorrelate::key_keeps(resid, kf, k);
    lemma_agg_keeps(db, row, c2, t, p, rv, rmap, slot, kc, ki, ko, rd, qi_cols);
    assert forall|m: int| 0 <= m < ki.len() implies c2.len() <= #[trigger] ki[m] < c2.len() + qi_cols.len() by {
        assert(ko[m] < hi);
    }
    lemma_agg_groups(db, c2, tree, aggs, rv, ki, qi_cols, grows);
    let s0 = inner_rows(db, c2, tree, rv);
    assert forall|r: Row| #[trigger] kk(r) implies resid(r) by {}
    lemma_agg_args(db, row, c2, t, s0, aggs, rd, resid, kk);
    crate::engine_link::decorrelate::lemma_aggregate_lookup(db, row, aggs, p, tree, t, resid, kf, af, k);
}

pub proof fn lemma_agg_keeps(db: Database, row: Row, c2: Row, t: Seq<Row>, p: Pred, rv: Seq<Pred>, rmap: Seq<int>,
    slot: Seq<int>, kc: Seq<int>, ki: Seq<usize>, ko: Seq<usize>, rd: Reads, qi_cols: Seq<VClass>)
    requires
        crate::engine_link::classes::rows_in(t, qi_cols),
        decor_split_ok(and_conjs(p), rv, rmap, slot, kc, ki, ko),
        row.len() == c2.len(),
        forall|m: int| 0 <= m < ki.len() ==> (#[trigger] ko[m]) < row.len() <= ki[m] < row.len() + qi_cols.len()
            && row[ko[m] as int] is Int && qi_cols[ki[m] - row.len()].kind is Int,
        env_agree(row, c2, rd),
        db_agree(db, db, rd),
        forall|k: int| 0 <= k < rv.len() ==> pred_reads(#[trigger] rv[k], rd),
        forall|j: int| 0 <= j < t.len() ==> #[trigger] conjs_ok(db, c2 + t[j], rv),
    ensures
        crate::engine_link::ops::pred_keeps(db, row, t, p,
            crate::engine_link::decorrelate::key_keeps(rest_true(db, c2, rv), keyf(ki, row.len()), okey(row, ko))),
{
    let kk = crate::engine_link::decorrelate::key_keeps(rest_true(db, c2, rv), keyf(ki, row.len()), okey(row, ko));
    assert forall|j: int| 0 <= j < t.len() implies {
        &&& #[trigger] eval_pred(db, row + t[j], p) is Ok
        &&& (eval_pred(db, row + t[j], p)->Ok_0 is True) == kk(t[j])
    } by {
        assert(conjs_ok(db, c2 + t[j], rv));
        lemma_agg_pair(db, row, c2, t, j, p, rv, rmap, slot, kc, ki, ko, rd, qi_cols);
    }
}

proof fn lemma_agg_args(db: Database, row: Row, c2: Row, t: Seq<Row>, s0: Seq<Row>, aggs: Seq<Agg>, rd: Reads,
    resid: spec_fn(Row) -> bool, kk: spec_fn(Row) -> bool)
    requires
        s0 == keep(t, resid),
        forall|j: int| 0 <= j < s0.len() ==> #[trigger] agg_args(db, c2 + s0[j], aggs) is Ok,
        forall|r: Row| #[trigger] kk(r) ==> resid(r),
        env_agree(row, c2, rd),
        db_agree(db, db, rd),
        crate::engine_link::locality::aggs_reads(aggs, rd),
    ensures
        forall|x: int| 0 <= x < t.len() && #[trigger] kk(t[x]) ==> agg_args(db, row + t[x], aggs) == Ok::<Row, SqlError>(argf(db, c2, aggs)(t[x])),
{
    assert forall|x: int| 0 <= x < t.len() && #[trigger] kk(t[x]) implies agg_args(db, row + t[x], aggs) == Ok::<Row, SqlError>(argf(db, c2, aggs)(t[x])) by {
        lemma_keep_contains(t, resid, x);
        let j = choose|j: int| 0 <= j < s0.len() && s0[j] == t[x];
        assert(agg_args(db, c2 + s0[j], aggs) is Ok);
        crate::engine_link::locality::lemma_env_agree_push(row, c2, t[x], rd);
        crate::engine_link::locality::lemma_aggs_local(db, db, row + t[x], c2 + t[x], aggs, rd);
    }
}

/// The scalar of a correlated subquery from its aggregate row `ar`: the first aggregate, or the SELECT expression
/// `pe` (which reads the aggregate row only) on it.
pub open spec fn agg_scalar(db: Database, pe: Option<Expr>, hi: nat, ar: Row) -> Result<Val, SqlError> {
    match pe {
        Some(e) => eval_expr(db, crate::spec::relation::null_row(hi) + ar, e),
        None => if ar.len() > 0 { Ok(ar[0]) } else { Err(SqlError::TypeError) },
    }
}

/// The subquery is the aggregate `aq`, or a SELECT of one expression reading only the aggregate row over it.
pub open spec fn sq_shape(sq: Query, aq: Query, pe: Option<Expr>, hi: nat) -> bool {
    match pe {
        None => sq == aq,
        Some(e) => sq == (Query::Project { exprs: seq![e], input: Box::new(aq) }) && expr_reads(e, skip_range(0, hi)),
    }
}

pub proof fn lemma_scalar(db: Database, row: Row, sq: Query, aq: Query, pe: Option<Expr>, ar: Row, v: Val)
    requires
        sq_shape(sq, aq, pe, row.len()),
        eval_query(db, row, aq) == Ok::<Relation, SqlError>(seq![ar]),
        agg_scalar(db, pe, row.len(), ar) == Ok::<Val, SqlError>(v),
    ensures
        eval_expr(db, row, Expr::Subquery(Box::new(sq))) == Ok::<Val, SqlError>(v),
{
    match pe {
        None => {
            assert(subquery_value(seq![ar]) == first_col(ar));
        },
        Some(e) => {
            let hi = row.len();
            let rd = skip_range(0, hi);
            crate::exec::relational::domain::lemma_eval_project(db, row, seq![e], Box::new(aq));
            let env = row + ar;
            let nenv = crate::spec::relation::null_row(hi) + ar;
            assert(env_agree(env, nenv, rd)) by {
                assert forall|i: int| 0 <= i < env.len() && col_read_ok(i as nat, rd) implies #[trigger] env[i] == nenv[i] by {
                    assert(i >= hi);
                }
            }
            assert(db_agree(db, db, rd));
            crate::engine_link::locality::lemma_expr_local(db, db, env, nenv, e, rd);
            lemma_eval_exprs_step(db, env, seq![e]);
            assert(seq![e].drop_last() =~= Seq::<Expr>::empty());
            lemma_eval_exprs_empty(db, env);
            assert(Seq::<Val>::empty().push(v) =~= seq![v]);
            let prs = crate::exec::relational::domain::project_results(db, row, seq![ar], seq![e]);
            assert(prs[0] == eval_exprs(db, env, seq![e]));
            crate::bridge::collect::lemma_collect_all(prs, seq![seq![v]]);
            assert(subquery_value(seq![seq![v]]) == first_col(seq![v]));
        },
    }
}

pub proof fn lemma_cmp_value(db: Database, row: Row, op: CmpOp, a: Expr, sq: Query, flip: bool, va: Val, v: Val)
    requires
        eval_expr(db, row, a) == Ok::<Val, SqlError>(va),
        eval_expr(db, row, Expr::Subquery(Box::new(sq))) == Ok::<Val, SqlError>(v),
    ensures
        eval_pred(db, row, cmp_view(op, a, sq, flip)) == cmp3(op, va, v, flip),
{
}

/// A value whose class compares with the class `c` without a type error.
pub open spec fn cmp_safe(c: VClass, v: Val, flip: bool) -> bool {
    &&& const_class(v) is Some
    &&& if flip { comparable(const_class(v)->Some_0.kind, c.kind) } else { comparable(c.kind, const_class(v)->Some_0.kind) }
}

proof fn lemma_cmp_safe(op: CmpOp, va: Val, c: VClass, v: Val, flip: bool)
    requires in_class(va, c), cmp_safe(c, v, flip),
    ensures cmp3(op, va, v, flip) is Ok,
{
    lemma_const_class(v);
    if flip {
        lemma_comparable(op, v, const_class(v)->Some_0, va, c);
    } else {
        lemma_comparable(op, va, c, v, const_class(v)->Some_0);
    }
}

/// The lookup's groups and scalars: group `q` is row `q` of the GROUP BY (integer keys `gk`), its scalar is the
/// subquery's value on its aggregates, the default is the value on the aggregates of no row, all comparable.
pub open spec fn lookup_facts<'a>(db: Database, lk: Lookup<'a>, grows: Seq<Row>, nk: nat, aggs: Seq<Agg>,
    pe: Option<Expr>, hi: nat, info_cls: VClass, flip: bool) -> bool {
    let ng = lk.scal@.len();
    &&& lookup_wf(lk)
    &&& lk.opos@.len() == nk
    &&& grows.len() == ng
    &&& forall|q: int| 0 <= q < ng ==> (#[trigger] grows[q]).len() == nk + aggs.len()
    &&& forall|q: int, m: int| 0 <= q < ng && 0 <= m < nk ==> #[trigger] grows[q][m] == Val::Int(lk.gk@[m]@[q] as int)
    &&& forall|q: int| 0 <= q < ng ==> agg_scalar(db, pe, hi, (#[trigger] grows[q]).subrange(nk as int, (nk + aggs.len()) as int))
            == Ok::<Val, SqlError>(lk.scal@[q]@) && cmp_safe(info_cls, lk.scal@[q]@, flip)
    &&& agg_row(aggs, Seq::<Row>::empty()) is Ok
    &&& agg_scalar(db, pe, hi, agg_row(aggs, Seq::<Row>::empty())->Ok_0) == Ok::<Val, SqlError>(lk.dflt@)
    &&& cmp_safe(info_cls, lk.dflt@, flip)
}

proof fn lemma_lookup_tuple<'a, 'b, 'c>(db: Database, env: &Env<'a, 'b>, tup: Seq<u32>, ctx2: Seq<SVal<'a>>, cls: Seq<VClass>,
    p: Pred, tree: Query, aggs: Seq<Agg>, rv: Seq<Pred>, rmap: Seq<int>, slot: Seq<int>, kc: Seq<int>, ki: Seq<usize>,
    ko: Seq<usize>, qi_cols: Seq<VClass>, grows: Seq<Row>, lk: Lookup<'c>, sq: Query, pe: Option<Expr>, op: CmpOp,
    a: EExpr, flip: bool, info: ExprInfo)
    requires
        agg_facts(db, env, ctx2, cls, p, tree, aggs, rv, rmap, slot, kc, ki, ko, qi_cols, grows),
        full_tuple(db, env.inputs@, tup),
        lookup_facts(db, lk, grows, ki.len(), aggs, pe, ctx2.len(), info.cls, flip),
        lk.opos@ == ko,
        sq_shape(sq, Query::Aggregate { aggs, input: Box::new(Query::Filter { pred: p, input: Box::new(tree) }) }, pe, ctx2.len()),
        expr_info(db.schema, cls, view_expr(a)) == Some(info),
        info.errs is Never,
    ensures
        lookup_ok(db, env_row(db, env, tup), cmp_view(op, view_expr(a), sq, flip), op, a, flip, lk),
        eval_pred(db, env_row(db, env, tup), cmp_view(op, view_expr(a), sq, flip)) is Ok,
{
    reveal(lookup_ok);
    let row = env_row(db, env, tup);
    let c2 = svals_view(ctx2);
    let hi = ctx2.len();
    let nk = ki.len();
    let ng = lk.scal@.len();
    let pv = cmp_view(op, view_expr(a), sq, flip);
    let aq = Query::Aggregate { aggs, input: Box::new(Query::Filter { pred: p, input: Box::new(tree) }) };
    lemma_agg_tuple(db, env, tup, ctx2, cls, p, tree, aggs, rv, rmap, slot, kc, ki, ko, qi_cols, grows);
    assert forall|m: int| 0 <= m < ki.len() implies c2.len() <= #[trigger] ki[m] < c2.len() + qi_cols.len() by {
        assert(ko[m] < hi);
    }
    lemma_agg_groups(db, c2, tree, aggs, rv, ki, qi_cols, grows);
    let s0 = inner_rows(db, c2, tree, rv);
    let ks0 = s0.map_values(keyf(ki, c2.len()));
    let args0 = s0.map_values(argf(db, c2, aggs));
    let gr = eval_query(db, c2, agg_group_query(tree, aggs, rv, ki))->Ok_0;
    let k = okey(row, ko);
    lemma_key_tuples(ko, 0, row, row, ko);
    assert(row_in(row, cls));
    lemma_expr_sound(db, row, cls, view_expr(a));
    let va = eval_expr(db, row, view_expr(a))->Ok_0;
    assert forall|m: int| 0 <= m < lk.opos@.len() implies (#[trigger] lk.opos@[m]) < row.len() by {
        assert(ko[m] < hi);
    }
    assert forall|m: int| 0 <= m < nk implies (#[trigger] k[m]) is Int by {
        assert(row[ko[m] as int] is Int);
    }
    assert forall|q: int| 0 <= q < ng && #[trigger] group_hit(lk, q, row) implies
        eval_pred(db, row, pv) == cmp3(op, va, lk.scal@[q]@, flip) && cmp3(op, va, lk.scal@[q]@, flip) is Ok by {
        lemma_hit_case(db, row, aggs, ks0, args0, gr, grows, k, lk, q, sq, aq, pe, op, view_expr(a), flip, va, info.cls);
    }
    if forall|q: int| 0 <= q < ng ==> !#[trigger] group_hit(lk, q, row) {
        lemma_miss_case(db, row, aggs, ks0, args0, gr, grows, k, lk, sq, aq, pe, op, view_expr(a), flip, va, info.cls);
    } else {
        let q = choose|q: int| 0 <= q < ng && #[trigger] group_hit(lk, q, row);
        assert(eval_pred(db, row, pv) == cmp3(op, va, lk.scal@[q]@, flip));
    }
}

pub open spec fn case_facts<'c>(db: Database, row: Row, aggs: Seq<Agg>, ks0: Seq<Row>, args0: Seq<Row>, gr: Seq<Row>,
    grows: Seq<Row>, k: Row, lk: Lookup<'c>, sq: Query, aq: Query, pe: Option<Expr>, a: Expr, va: Val, c: VClass, flip: bool) -> bool {
    &&& eval_query(db, row, aq) == match agg_row(aggs, group_members(ks0, args0, k)) {
            Ok(r) => Ok::<Relation, SqlError>(seq![r]),
            Err(e) => Err::<Relation, SqlError>(e),
        }
    &&& gr.len() == crate::spec::equality::distinct_rows(ks0).len()
    &&& forall|g: int| 0 <= g < gr.len() ==> #[trigger] agg_row(aggs, group_members(ks0, args0, crate::spec::equality::distinct_rows(ks0)[g])) is Ok
            && gr[g] == crate::spec::equality::distinct_rows(ks0)[g] + agg_row(aggs, group_members(ks0, args0, crate::spec::equality::distinct_rows(ks0)[g]))->Ok_0
    &&& gr.to_multiset() == grows.to_multiset()
    &&& lookup_facts(db, lk, grows, lk.opos@.len(), aggs, pe, row.len(), c, flip)
    &&& k == okey(row, lk.opos@)
    &&& forall|m: int| 0 <= m < lk.opos@.len() ==> (#[trigger] k[m]) is Int
    &&& sq_shape(sq, aq, pe, row.len())
    &&& eval_expr(db, row, a) == Ok::<Val, SqlError>(va)
    &&& in_class(va, c)
}

proof fn lemma_hit_case<'c>(db: Database, row: Row, aggs: Seq<Agg>, ks0: Seq<Row>, args0: Seq<Row>, gr: Seq<Row>,
    grows: Seq<Row>, k: Row, lk: Lookup<'c>, q: int, sq: Query, aq: Query, pe: Option<Expr>, op: CmpOp, a: Expr,
    flip: bool, va: Val, c: VClass)
    requires
        case_facts(db, row, aggs, ks0, args0, gr, grows, k, lk, sq, aq, pe, a, va, c, flip),
        0 <= q < lk.scal@.len(),
        group_hit(lk, q, row),
    ensures
        eval_pred(db, row, cmp_view(op, a, sq, flip)) == cmp3(op, va, lk.scal@[q]@, flip),
        cmp3(op, va, lk.scal@[q]@, flip) is Ok,
{
    let nk = lk.opos@.len();
    lemma_key_tuples(lk.opos@, 0, row, row, lk.opos@);
    assert forall|m: int| 0 <= m < nk implies (#[trigger] k[m]) is Int && grows[q][m] == k[m] by {
        assert(row[lk.opos@[m] as int] == Val::Int(lk.gk@[m]@[q] as int));
        assert(grows[q][m] == Val::Int(lk.gk@[m]@[q] as int));
    }
    lemma_hit(aggs, ks0, args0, gr, grows, nk, k, q);
    let ar = grows[q].subrange(nk as int, (nk + aggs.len()) as int);
    lemma_scalar(db, row, sq, aq, pe, ar, lk.scal@[q]@);
    lemma_cmp_value(db, row, op, a, sq, flip, va, lk.scal@[q]@);
    lemma_cmp_safe(op, va, c, lk.scal@[q]@, flip);
}

proof fn lemma_miss_case<'c>(db: Database, row: Row, aggs: Seq<Agg>, ks0: Seq<Row>, args0: Seq<Row>, gr: Seq<Row>,
    grows: Seq<Row>, k: Row, lk: Lookup<'c>, sq: Query, aq: Query, pe: Option<Expr>, op: CmpOp, a: Expr,
    flip: bool, va: Val, c: VClass)
    requires
        case_facts(db, row, aggs, ks0, args0, gr, grows, k, lk, sq, aq, pe, a, va, c, flip),
        forall|q: int| 0 <= q < lk.scal@.len() ==> !#[trigger] group_hit(lk, q, row),
    ensures
        eval_pred(db, row, cmp_view(op, a, sq, flip)) == cmp3(op, va, lk.dflt@, flip),
        cmp3(op, va, lk.dflt@, flip) is Ok,
{
    let nk = lk.opos@.len();
    lemma_key_tuples(lk.opos@, 0, row, row, lk.opos@);
    assert forall|q: int| 0 <= q < grows.len() implies (#[trigger] grows[q]).len() == nk + aggs.len()
        && (forall|m: int| 0 <= m < nk ==> (#[trigger] grows[q][m]) is Int)
        && !(forall|m: int| 0 <= m < nk ==> #[trigger] grows[q][m] == k[m]) by {
        assert(!group_hit(lk, q, row));
        assert forall|m: int| 0 <= m < nk implies (#[trigger] grows[q][m]) is Int by {
            assert(grows[q][m] == Val::Int(lk.gk@[m]@[q] as int));
        }
        let m = choose|m: int| 0 <= m < lk.opos@.len() && !(row[#[trigger] lk.opos@[m] as int] == Val::Int(lk.gk@[m]@[q] as int));
        assert(grows[q][m] == Val::Int(lk.gk@[m]@[q] as int));
        assert(k[m] == row[lk.opos@[m] as int]);
    }
    lemma_miss(aggs, ks0, args0, gr, grows, nk, k);
    let dar = agg_row(aggs, Seq::<Row>::empty())->Ok_0;
    lemma_scalar(db, row, sq, aq, pe, dar, lk.dflt@);
    lemma_cmp_value(db, row, op, a, sq, flip, va, lk.dflt@);
    lemma_cmp_safe(op, va, c, lk.dflt@, flip);
}

pub open spec fn opt_view<'a>(pe: Option<&'a EExpr>) -> Option<Expr> {
    match pe {
        Some(e) => Some(view_expr(*e)),
        None => None,
    }
}

/// The integer keys of the groups: `gk[m][q]` is column `m` of group row `q`.
fn group_keys<'a>(g: &MRel<'a>, nk: usize) -> (r: Option<Vec<Vec<i64>>>)
    requires mrel_wf(g), nk <= g.width,
    ensures
        r matches Some(gk) ==> gk@.len() == nk
            && (forall|m: int| 0 <= m < nk ==> (#[trigger] gk@[m])@.len() == g.len)
            && forall|q: int, m: int| 0 <= q < g.len && 0 <= m < nk ==> #[trigger] mrel_rows(g)[q][m] == Val::Int(gk@[m]@[q] as int),
{
    let n = g.len;
    let mut gk: Vec<Vec<i64>> = Vec::with_capacity(nk);
    let mut m: usize = 0;
    while m < nk
        invariant
            mrel_wf(g),
            nk <= g.width,
            n == g.len,
            m <= nk,
            gk@.len() == m,
            forall|y: int| 0 <= y < m ==> (#[trigger] gk@[y])@.len() == n,
            forall|q: int, y: int| 0 <= q < n && 0 <= y < m ==> (#[trigger] g.cols@[y]@[q])@ == Val::Int(gk@[y]@[q] as int),
        decreases nk - m,
    {
        let mut col: Vec<i64> = Vec::with_capacity(n);
        let mut q: usize = 0;
        while q < n
            invariant
                mrel_wf(g),
                m < nk,
                nk <= g.width,
                n == g.len,
                q <= n,
                col@.len() == q,
                forall|x: int| 0 <= x < q ==> (#[trigger] g.cols@[m as int]@[x])@ == Val::Int(col@[x] as int),
            decreases n - q,
        {
            proof { assert(g.cols@[m as int]@.len() == g.len); }
            match g.cols[m][q] {
                SVal::Int(x) => { col.push(x); },
                _ => { return None; },
            }
            q = q + 1;
        }
        let ghost before = gk@;
        gk.push(col);
        proof {
            assert forall|q: int, y: int| 0 <= q < n && 0 <= y < m + 1 implies (#[trigger] g.cols@[y]@[q])@ == Val::Int(gk@[y]@[q] as int) by {
                if y < m { assert(gk@[y] == before[y]); }
            }
        }
        m = m + 1;
    }
    proof {
        assert forall|q: int, y: int| 0 <= q < n && 0 <= y < nk implies #[trigger] mrel_rows(g)[q][y] == Val::Int(gk@[y]@[q] as int) by {
            assert(mrel_rows(g)[q] == mrel_row(g, q));
            assert(mrel_row(g, q)[y] == g.cols@[y]@[q]@);
        }
    }
    Some(gk)
}

fn agg_cols_of<'a>(g: &MRel<'a>, nk: usize, q: usize) -> (r: Vec<SVal<'a>>)
    requires mrel_wf(g), nk <= g.width, q < g.len,
    ensures
        svals_ok(r@),
        svals_view(r@) == mrel_rows(g)[q as int].subrange(nk as int, g.width as int),
{
    let w = g.width;
    let mut r: Vec<SVal<'a>> = Vec::with_capacity(w - nk);
    let mut j: usize = nk;
    while j < w
        invariant
            mrel_wf(g),
            nk <= j <= w,
            w == g.width,
            q < g.len,
            r@.len() == j - nk,
            svals_ok(r@),
            forall|x: int| 0 <= x < r@.len() ==> (#[trigger] r@[x]) == g.cols@[nk + x]@[q as int],
        decreases w - j,
    {
        proof { assert(g.cols@[j as int]@.len() == g.len); }
        let v = g.cols[j][q];
        proof { assert(sval_ok(g.cols@[j as int]@[q as int])); }
        r.push(v);
        j = j + 1;
    }
    proof {
        assert(svals_view(r@) =~= mrel_rows(g)[q as int].subrange(nk as int, w as int)) by {
            assert(mrel_rows(g)[q as int] == mrel_row(g, q as int));
        }
    }
    r
}

/// The subquery's scalar on an aggregate row (`agg_scalar`); `None` when it is not computed here.
fn group_scalar<'a>(pe: Option<&'a EExpr>, hi: usize, ar: &Vec<SVal<'a>>, tabs: &crate::agent::storage_access::base_tables::Tables,
    Ghost(db): Ghost<Database>) -> (r: Option<SVal<'a>>)
    requires
        crate::agent::storage_access::base_tables::tables_ok(tabs, db),
        svals_ok(ar@),
    ensures
        r matches Some(v) ==> sval_ok(v) && agg_scalar(db, opt_view(pe), hi as nat, svals_view(ar@)) == Ok::<Val, SqlError>(v@),
{
    match pe {
        None => {
            if ar.len() == 0 {
                return None;
            }
            Some(ar[0])
        },
        Some(e) => {
            let buf = null_ext(hi, ar);
            ev_on_row(e, &buf, tabs, Ghost(db))
        },
    }
}

fn null_ext<'a>(hi: usize, ar: &Vec<SVal<'a>>) -> (buf: Vec<SVal<'a>>)
    requires svals_ok(ar@),
    ensures
        svals_ok(buf@),
        svals_view(buf@) == crate::spec::relation::null_row(hi as nat) + svals_view(ar@),
{
    let na = ar.len();
    let mut buf: Vec<SVal<'a>> = Vec::with_capacity(hi);
    let mut i: usize = 0;
    while i < hi
        invariant
            i <= hi,
            buf@.len() == i,
            forall|x: int| 0 <= x < i ==> (#[trigger] buf@[x]) is Null,
        decreases hi - i,
    {
        buf.push(SVal::Null);
        i = i + 1;
    }
    let mut j: usize = 0;
    while j < na
        invariant
            na == ar@.len(),
            j <= na,
            buf@.len() == hi + j,
            forall|x: int| 0 <= x < hi ==> (#[trigger] buf@[x]) is Null,
            forall|x: int| 0 <= x < j ==> #[trigger] buf@[hi + x] == ar@[x],
        decreases na - j,
    {
        buf.push(ar[j]);
        j = j + 1;
    }
    proof {
        assert forall|x: int| 0 <= x < buf@.len() implies sval_ok(#[trigger] buf@[x]) by {
            if x >= hi { let y = x - hi; assert(buf@[hi + y] == ar@[y]); }
        }
        assert(svals_view(buf@) =~= crate::spec::relation::null_row(hi as nat) + svals_view(ar@)) by {
            assert forall|x: int| 0 <= x < buf@.len() implies #[trigger] svals_view(buf@)[x]
                == (crate::spec::relation::null_row(hi as nat) + svals_view(ar@))[x] by {
                if x >= hi { let y = x - hi; assert(buf@[hi + y] == ar@[y]); }
            }
        }
    }
    buf
}

/// An expression on a given environment row (no block inputs).
fn ev_on_row<'a>(e: &'a EExpr, buf: &Vec<SVal<'a>>, tabs: &crate::agent::storage_access::base_tables::Tables, Ghost(db): Ghost<Database>)
    -> (r: Option<SVal<'a>>)
    requires
        crate::agent::storage_access::base_tables::tables_ok(tabs, db),
        svals_ok(buf@),
    ensures
        r matches Some(v) ==> sval_ok(v) && eval_expr(db, svals_view(buf@), view_expr(*e)) == Ok::<Val, SqlError>(v@),
{
    let inputs: Vec<Input<'a>> = Vec::new();
    let pm: Vec<(usize, usize)> = Vec::new();
    let tup: Vec<u32> = Vec::new();
    let env1 = Env { ctx: buf, tabs, inputs: &inputs, posmap: &pm };
    proof {
        assert(tuple_row(db, inputs@, tup@) =~= Seq::<Val>::empty());
        assert(env_row(db, &env1, tup@) =~= svals_view(buf@));
    }
    ev_expr(e, &env1, &tup, Ghost(db))
}

/// The scalars of the groups (`None`: some scalar not computed or not comparable).
fn group_scalars<'a>(g: &MRel<'a>, nk: usize, pe: Option<&'a EExpr>, hi: usize, tabs: &crate::agent::storage_access::base_tables::Tables,
    c: VClass, flip: bool, Ghost(db): Ghost<Database>) -> (r: Option<Vec<SVal<'a>>>)
    requires
        mrel_wf(g),
        nk <= g.width,
        crate::agent::storage_access::base_tables::tables_ok(tabs, db),
    ensures
        r matches Some(scal) ==> scal@.len() == g.len && forall|y: int| 0 <= y < g.len ==>
            agg_scalar(db, opt_view(pe), hi as nat, (#[trigger] mrel_rows(g)[y]).subrange(nk as int, g.width as int))
                == Ok::<Val, SqlError>(scal@[y]@) && cmp_safe(c, scal@[y]@, flip),
{
    let ng = g.len;
    let mut scal: Vec<SVal<'a>> = Vec::with_capacity(ng);
    let mut q: usize = 0;
    while q < ng
        invariant
            mrel_wf(g),
            nk <= g.width,
            ng == g.len,
            crate::agent::storage_access::base_tables::tables_ok(tabs, db),
            q <= ng,
            scal@.len() == q,
            forall|y: int| 0 <= y < q ==> agg_scalar(db, opt_view(pe), hi as nat, (#[trigger] mrel_rows(g)[y]).subrange(nk as int, g.width as int))
                == Ok::<Val, SqlError>(scal@[y]@) && cmp_safe(c, scal@[y]@, flip),
        decreases ng - q,
    {
        let ar = agg_cols_of(g, nk, q);
        let v = group_scalar(pe, hi, &ar, tabs, Ghost(db))?;
        if !safe_exec(c, v, flip) {
            return None;
        }
        let ghost before = scal@;
        scal.push(v);
        proof {
            assert forall|y: int| 0 <= y < q + 1 implies agg_scalar(db, opt_view(pe), hi as nat, (#[trigger] mrel_rows(g)[y]).subrange(nk as int, g.width as int))
                == Ok::<Val, SqlError>(scal@[y]@) && cmp_safe(c, scal@[y]@, flip) by {
                if y < q { assert(scal@[y] == before[y]); }
            }
        }
        q = q + 1;
    }
    Some(scal)
}

fn safe_exec<'a>(c: VClass, v: SVal<'a>, flip: bool) -> (r: bool)
    ensures r ==> cmp_safe(c, v@, flip),
{
    let cc = match const_class_exec(&to_eval(v)) {
        Some(cc) => cc,
        None => { return false; },
    };
    if flip { comparable_exec(cc.kind, c.kind) } else { comparable_exec(c.kind, cc.kind) }
}

/// The conjuncts of a correlated WHERE split into the rest (reading no outer position) and correlation equalities
/// (inner positions `ki`, outer positions `ko`); `None` when some conjunct is neither.
pub fn split_conjs<'a>(conjs: &Vec<&'a EPred>, c: usize, hi: usize)
    -> (r: Option<(Vec<&'a EPred>, Vec<usize>, Vec<usize>, Ghost<Seq<int>>, Ghost<Seq<int>>, Ghost<Seq<int>>)>)
    ensures
        r matches Some((rest, ki, ko, rmap, slot, kc)) ==> {
            &&& decor_split_ok(conj_views(conjs@), conj_views(rest@), rmap@, slot@, kc@, ki@, ko@)
            &&& forall|m: int| 0 <= m < ki@.len() ==> c <= #[trigger] ko@[m] < hi && hi <= ki@[m]
            &&& forall|x: int| 0 <= x < rest@.len() ==> pred_reads(#[trigger] conj_views(rest@)[x], skip_range(c as nat, hi as nat))
        },
{
    let ghost pc = conj_views(conjs@);
    let mut rest: Vec<&'a EPred> = Vec::new();
    let mut ki: Vec<usize> = Vec::new();
    let mut ko: Vec<usize> = Vec::new();
    let ghost mut rv: Seq<Pred> = Seq::empty();
    let ghost mut rmap: Seq<int> = Seq::empty();
    let ghost mut slot: Seq<int> = Seq::empty();
    let ghost mut kc: Seq<int> = Seq::empty();
    proof { assert(conj_views(rest@) =~= rv); }
    let n = conjs.len();
    let mut k: usize = 0;
    while k < n
        invariant
            n == conjs@.len(),
            pc == conj_views(conjs@),
            k <= n,
            conj_views(rest@) == rv,
            rmap.len() == rv.len(),
            slot.len() == k,
            kc.len() == ki@.len(),
            ko@.len() == ki@.len(),
            forall|r: int| 0 <= r < rv.len() ==> 0 <= #[trigger] rmap[r] < k && rv[r] == pc[rmap[r]],
            forall|m: int| 0 <= m < kc.len() ==> 0 <= #[trigger] kc[m] < k && corr_eq_view(pc[kc[m]], ki@[m] as nat, ko@[m] as nat),
            forall|m: int| 0 <= m < ki@.len() ==> c <= #[trigger] ko@[m] < hi && hi <= ki@[m],
            forall|j: int| 0 <= j < k ==> (0 <= #[trigger] slot[j] < rv.len() && rv[slot[j]] == pc[j])
                || (slot[j] < 0 && -slot[j] - 1 < ki@.len() && corr_eq_view(pc[j], ki@[-slot[j] - 1] as nat, ko@[-slot[j] - 1] as nat)),
            forall|x: int| 0 <= x < rv.len() ==> pred_reads(#[trigger] rv[x], skip_range(c as nat, hi as nat)),
        decreases n - k,
    {
        proof { assert(pc[k as int] == view_pred(*conjs@[k as int])); }
        if pred_avoids(conjs[k], c, hi) {
            proof {
                slot = slot.push(rv.len() as int);
                rmap = rmap.push(k as int);
                rv = rv.push(view_pred(*conjs@[k as int]));
            }
            let ghost r0 = rest@;
            rest.push(conjs[k]);
            proof { assert(conj_views(rest@) =~= conj_views(r0).push(view_pred(*conjs@[k as int]))); }
        } else {
            match corr_eq(conjs[k], c, hi) {
                Some((i, o, _)) => {
                    proof {
                        slot = slot.push(-(ki@.len() as int) - 1);
                        kc = kc.push(k as int);
                    }
                    ki.push(i);
                    ko.push(o);
                },
                None => { return None; },
            }
        }
        k = k + 1;
    }
    Some((rest, ki, ko, Ghost(rmap), Ghost(slot), Ghost(kc)))
}

/// A comparison with a correlated scalar aggregate (`a op (SELECT [e(]agg[)] FROM tree WHERE keys AND rest)`): the
/// inner block once with the rest, grouped on the inner keys, a lookup from outer key values to the group's scalar
/// (an absent key: the scalar of the aggregate over no rows), the comparison per tuple.
fn plan_agg_corr<'a, 'b>(fuel: u64, env: &Env<'a, 'b>, workers: usize, dispatch: &mut Dispatch, op: CmpOp, a: &'a EExpr, sq: &'a EQuery, flip: bool,
    ctx2: &Vec<SVal<'a>>, cls: &Vec<VClass>, Ghost(db): Ghost<Database>, Ghost(pv): Ghost<Pred>) -> (r: SubEntry<'a>)
    requires
        1 <= workers <= MAX_WORKERS,
        env_ok(env, db),
        null_ctx_ok(env, ctx2@),
        forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==> #[trigger] row_in(env_row(db, env, tup), cls@),
        pv == cmp_view(op, view_expr(*a), view_query(*sq), flip),
    ensures
        sub_entry_ok(db, env, pv, r),
        entry_total(db, env, pv, r),
    decreases fuel, 0nat,
{
    if fuel < 2 {
        return SubEntry::Plain;
    }
    let c = env.ctx.len();
    let hi = ctx2.len();
    let info = match total_info(cls, a) {
        Some(i) => i,
        None => { return SubEntry::Plain; },
    };
    let aq: &'a EQuery = match sq {
        EQuery::Project { input, .. } => &**input,
        _ => sq,
    };
    let (aggs, filt): (&'a Vec<EAgg>, &'a EQuery) = match aq {
        EQuery::Aggregate { aggs, input } => (aggs, &**input),
        _ => { return SubEntry::Plain; },
    };
    let (pred, tree): (&'a EPred, &'a EQuery) = match filt {
        EQuery::Filter { pred, input } => (pred, &**input),
        _ => { return SubEntry::Plain; },
    };
    let pe: Option<&'a EExpr> = match sq {
        EQuery::Project { exprs, .. } => {
            if exprs.len() != 1 || !crate::agent::planning::column_references::expr_avoids(&exprs[0], 0, hi) {
                return SubEntry::Plain;
            }
            Some(&exprs[0])
        },
        _ => None,
    };
    let ghost tv = view_query(*tree);
    let ghost gaq = Query::Aggregate { aggs: view_aggs(aggs@), input: Box::new(Query::Filter { pred: view_pred(*pred), input: Box::new(tv) }) };
    proof {
        assert(view_query(*filt) == Query::Filter { pred: view_pred(*pred), input: Box::new(tv) });
        assert(view_query(*aq) == gaq);
        match sq {
            EQuery::Project { exprs, input } => {
                assert(view_exprs(exprs@) =~= seq![view_expr(exprs@[0])]);
                assert(view_query(*sq) == Query::Project { exprs: view_exprs(exprs@), input: Box::new(view_query(*aq)) });
            },
            _ => { assert(aq == sq); },
        }
        assert(sq_shape(view_query(*sq), gaq, opt_view(pe), hi as nat));
    }
    let is_tree = match tree {
        EQuery::Product { .. } => true,
        EQuery::Table(_) => true,
        _ => false,
    };
    if !is_tree || aggs.len() == 0 || !query_avoids(tree, c, hi) || !crate::agent::planning::column_references::aggs_avoid(aggs, c, hi) {
        return SubEntry::Plain;
    }
    let mut conjs: Vec<&'a EPred> = Vec::new();
    collect_conjs(pred, &mut conjs);
    let ghost pc = and_conjs(view_pred(*pred));
    proof {
        assert(conj_views(Seq::<&'a EPred>::empty()) =~= Seq::<Pred>::empty());
        assert(conj_views(conjs@) =~= pc);
    }
    let (rest, ki, ko, Ghost(rmap), Ghost(slot), Ghost(kc)) = match split_conjs(&conjs, c, hi) {
        Some(t) => t,
        None => { return SubEntry::Plain; },
    };
    if ki.len() == 0 {
        return SubEntry::Plain;
    }
    let ghost rv = conj_views(rest@);
    let ghost qspec = block_query(tv, rv);
    proof {
        lemma_conjs_atoms(view_pred(*pred));
        assert forall|x: int| 0 <= x < rv.len() implies !(#[trigger] rv[x] is And) by {
            assert(rv[x] == pc[rmap[x]]);
        }
        if rv.len() > 0 {
            lemma_and_all_right(rv);
        }
        assert(block_spec(qspec, tv, conj_views(rest@)));
    }
    let s = match crate::agent::execution::query_evaluator::eval_block_q(fuel - 1, tree, rest, ctx2, env.tabs, workers, dispatch, Ghost(db), Ghost(qspec)) {
        Some(s) => s,
        None => { return SubEntry::Plain; },
    };
    let ienv = Env { ctx: ctx2, tabs: env.tabs, inputs: &s.inputs, posmap: &s.posmap };
    let g = match crate::agent::aggregation::group_by_key_columns::eval_group_by_cols(&ienv, &s.rs, &ki, aggs, workers, dispatch, Ghost(db), Ghost(qspec)) {
        Some(g) => g,
        None => { return SubEntry::Plain; },
    };
    let nk = ki.len();
    let na = aggs.len();
    let gk = match group_keys(&g, nk) {
        Some(x) => x,
        None => { return SubEntry::Plain; },
    };
    let ghost grows = mrel_rows(&g);
    let ghost pev = opt_view(pe);
    let scal = match group_scalars(&g, nk, pe, hi, env.tabs, info.cls, flip, Ghost(db)) {
        Some(x) => x,
        None => { return SubEntry::Plain; },
    };
    let dar = empty_agg_row(aggs);
    let dflt = match group_scalar(pe, hi, &dar, env.tabs, Ghost(db)) {
        Some(v) => v,
        None => { return SubEntry::Plain; },
    };
    if !safe_exec(info.cls, dflt, flip) {
        return SubEntry::Plain;
    }
    // Classes: the outer keys are non-NULL integers, the inner ones integers (or NULL).
    let sch = schema_exec();
    let qi = match crate::engine_link::classes_exec::query_info_exec(&sch, cls, tree) {
        Some(x) => x,
        None => { return SubEntry::Plain; },
    };
    let mut m: usize = 0;
    while m < nk
        invariant
            1 <= workers <= MAX_WORKERS,
            nk == ki@.len(),
            ko@.len() == nk,
            m <= nk,
            forall|y: int| 0 <= y < ki@.len() ==> c <= #[trigger] ko@[y] < hi && hi <= ki@[y],
            forall|y: int| 0 <= y < m ==> (#[trigger] ko@[y]) < hi && hi <= ki@[y] < hi + qi.cols@.len()
                && ko@[y] < cls@.len() && cls@[ko@[y] as int].kind is Int && !cls@[ko@[y] as int].nullable
                && qi.cols@[ki@[y] - hi].kind is Int,
        decreases nk - m,
    {
        let o = ko[m];
        let i = ki[m];
        if o >= cls.len() || i - hi >= qi.cols.len() {
            return SubEntry::Plain;
        }
        let ok_o = match cls[o] {
            VClass { kind: VKind::Int { .. }, nullable: false } => true,
            _ => false,
        };
        let ok_i = match qi.cols[i - hi].kind {
            VKind::Int { .. } => true,
            _ => false,
        };
        if !ok_o || !ok_i {
            return SubEntry::Plain;
        }
        m = m + 1;
    }
    let ghost kov = ko@;
    let lk = match build_lookup(ko, gk, scal, dflt) {
        Some(lk) => lk,
        None => { return SubEntry::Plain; },
    };
    proof {
        let c2 = svals_view(ctx2@);
        assert(agg_facts(db, env, ctx2@, cls@, view_pred(*pred), tv, view_aggs(aggs@), rv, rmap, slot, kc, ki@, kov,
            qi.cols@, grows));
        assert(lookup_facts(db, lk, grows, nk as nat, view_aggs(aggs@), pev, hi as nat, info.cls, flip));
        assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) implies
            #[trigger] lookup_ok(db, env_row(db, env, tup), pv, op, *a, flip, lk) by {
            lemma_lookup_tuple(db, env, tup, ctx2@, cls@, view_pred(*pred), tv, view_aggs(aggs@), rv, rmap, slot, kc, ki@,
                kov, qi.cols@, grows, lk, view_query(*sq), pev, op, *a, flip, info);
        }
        assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) implies
            #[trigger] eval_pred(db, env_row(db, env, tup), pv) is Ok by {
            lemma_lookup_tuple(db, env, tup, ctx2@, cls@, view_pred(*pred), tv, view_aggs(aggs@), rv, rmap, slot, kc, ki@,
                kov, qi.cols@, grows, lk, view_query(*sq), pev, op, *a, flip, info);
        }
    }
    SubEntry::Lookup { op, e: a, flip, lk }
}

// ------------------------------------------------------------------------------------------- key index (chains)

proof fn lemma_chain_frame(next: Seq<u32>, next2: Seq<u32>, cur: u32, t: int, r: int)
    requires
        next.len() == next2.len(),
        forall|y: int| 0 <= y < r && y < next.len() ==> #[trigger] next[y] == next2[y],
        forall|y: int| 0 <= y < r && y < next.len() ==> #[trigger] next[y] == NONE_IX || next[y] < y,
        cur == NONE_IX || cur < r,
    ensures in_chain(next2, cur, t) == in_chain(next, cur, t),
    decreases cur,
{
    if cur != NONE_IX && (cur as int) < next.len() && cur as int != t {
        let nx = next[cur as int];
        assert(next2[cur as int] == nx);
        if nx != NONE_IX && nx < cur {
            lemma_chain_frame(next, next2, nx, t, r);
        }
    }
}

/// The key index of the values (`None`: their range exceeds `KIX_RANGE_MAX`, or too many rows).
pub fn build_kix(keys: Vec<i64>) -> (r: Option<KeyIndex>)
    ensures r matches Some(ix) ==> kix_wf(ix) && ix.keys@ == keys@,
{
    let n = keys.len();
    if n >= NONE_IX as usize {
        return None;
    }
    let mut lo: i64 = 0;
    let mut hi: i64 = 0;
    if n > 0 {
        lo = keys[0];
        hi = keys[0];
    }
    let mut i: usize = 0;
    while i < n
        invariant
            n == keys@.len(),
            i <= n,
            lo <= hi,
            forall|j: int| 0 <= j < i ==> lo <= #[trigger] keys@[j] <= hi,
        decreases n - i,
    {
        let v = keys[i];
        if v < lo { lo = v; }
        if v > hi { hi = v; }
        i = i + 1;
    }
    let range: i128 = hi as i128 - lo as i128 + 1;
    if range > KIX_RANGE_MAX {
        return None;
    }
    let size = range as usize;
    let mut head: Vec<u32> = vec![NONE_IX; size];
    let mut next: Vec<u32> = vec![NONE_IX; n];
    proof {
        assert forall|s: int| 0 <= s < size implies (#[trigger] head@[s]) == NONE_IX by {}
        assert forall|s: int| 0 <= s < n implies (#[trigger] next@[s]) == NONE_IX by {}
    }
    proof {
        assert forall|s: int, t: int| 0 <= s < head@.len() && #[trigger] in_chain(next@, head@[s], t) implies
            0 <= t < 0 && keys@[t] as int == lo as int + s by {
            assert(head@[s] == NONE_IX);
        }
    }
    let mut r: usize = 0;
    while r < n
        invariant
            n == keys@.len(),
            n < NONE_IX,
            size as int == hi as int - lo as int + 1,
            head@.len() == size,
            next@.len() == n,
            forall|j: int| 0 <= j < n ==> lo <= #[trigger] keys@[j] <= hi,
            r <= n,
            forall|y: int| 0 <= y < r ==> (#[trigger] next@[y]) == NONE_IX || next@[y] < y,
            forall|y: int| r <= y < n ==> (#[trigger] next@[y]) == NONE_IX,
            forall|s: int| 0 <= s < size ==> (#[trigger] head@[s]) == NONE_IX || head@[s] < r,
            forall|y: int| 0 <= y < r ==> in_chain(next@, head@[#[trigger] keys@[y] - lo], y),
            forall|s: int, t: int| 0 <= s < size && #[trigger] in_chain(next@, head@[s], t) ==>
                0 <= t < r && keys@[t] as int == lo as int + s,
        decreases n - r,
    {
        let v = keys[r];
        proof { assert(lo <= keys@[r as int] <= hi); }
        let s = (v as i128 - lo as i128) as usize;
        let h = head[s];
        let ghost old_next = next@;
        let ghost old_head = head@;
        next.set(r, h);
        head.set(s, r as u32);
        proof {
            // Chains from heads below `r` are unchanged by the new `next[r]`.
            assert forall|cur: u32, t: int| (cur == NONE_IX || cur < r) implies
                #[trigger] in_chain(next@, cur, t) == in_chain(old_next, cur, t) by {
                lemma_chain_frame(old_next, next@, cur, t, r as int);
            }
            assert forall|t: int| #[trigger] in_chain(next@, r as u32, t) == (t == r as int || in_chain(old_next, h, t)) by {
                if t != r as int {
                    assert(next@[r as int] == h);
                    assert(in_chain(next@, h, t) == in_chain(old_next, h, t));
                    if h != NONE_IX {
                        assert(h < r);
                    } else {
                        assert(!in_chain(old_next, h, t));
                    }
                }
            }
            assert forall|y: int| 0 <= y < r + 1 implies (#[trigger] next@[y]) == NONE_IX || next@[y] < y by {
                if y < r { assert(next@[y] == old_next[y]); }
            }
            assert forall|y: int| r + 1 <= y < n implies (#[trigger] next@[y]) == NONE_IX by {
                assert(next@[y] == old_next[y]);
            }
            assert forall|s2: int| 0 <= s2 < size implies (#[trigger] head@[s2]) == NONE_IX || head@[s2] < r + 1 by {
                if s2 != s as int { assert(head@[s2] == old_head[s2]); }
            }
            assert forall|y: int| 0 <= y < r + 1 implies in_chain(next@, head@[#[trigger] keys@[y] - lo], y) by {
                let sy = keys@[y] - lo;
                if sy == s as int {
                    assert(head@[sy] == r as u32);
                    if y < r {
                        assert(in_chain(old_next, old_head[sy], y));
                        assert(old_head[sy] == h);
                    }
                } else {
                    assert(head@[sy] == old_head[sy]);
                    assert(in_chain(old_next, old_head[sy], y));
                }
            }
            assert forall|s2: int, t: int| 0 <= s2 < size && #[trigger] in_chain(next@, head@[s2], t) implies
                0 <= t < r + 1 && keys@[t] as int == lo as int + s2 by {
                if s2 == s as int {
                    assert(head@[s2] == r as u32);
                    if t != r as int {
                        assert(in_chain(old_next, h, t));
                        assert(old_head[s2] == h);
                    }
                } else {
                    assert(head@[s2] == old_head[s2]);
                    assert(in_chain(old_next, old_head[s2], t));
                }
            }
        }
        r = r + 1;
    }
    let ix = KeyIndex { keys, lo, head, next };
    proof {
        assert forall|y: int| 0 <= y < n implies ix.lo as int <= #[trigger] ix.keys@[y] < ix.lo as int + ix.head@.len()
            && in_chain(ix.next@, ix.head@[ix.keys@[y] - ix.lo], y) by {
            assert(in_chain(next@, head@[keys@[y] - lo], y));
        }
    }
    Some(ix)
}

// ------------------------------------------------------------------------------------------- EXISTS with residuals

/// A residual comparison of an inner and an outer position: `Col(ri) op Col(ro)` (`Col(ro) op Col(ri)` when `flip`).
pub open spec fn resid_view(op: CmpOp, ri: usize, ro: usize, flip: bool) -> Pred {
    if flip {
        Pred::Cmp { op, a: Expr::Col(ro as nat), b: Expr::Col(ri as nat) }
    } else {
        Pred::Cmp { op, a: Expr::Col(ri as nat), b: Expr::Col(ro as nat) }
    }
}

/// The conjuncts `pc` of a correlated WHERE, split: the rest `rv` (`rv[r] == pc[rmap[r]]`), the key equality `pc[e]`
/// and the residual comparisons (`pc[rsmap[q]]` is residual `q`); `slot[j]`: the rest index, `-1` for a key
/// equality, `-q - 2` for residual `q`.
pub open spec fn split4_ok(pc: Seq<Pred>, rv: Seq<Pred>, rmap: Seq<int>, slot: Seq<int>, e: int, i: nat, o: nat,
    rops: Seq<CmpOp>, ris: Seq<usize>, ros: Seq<usize>, rfl: Seq<bool>, rsmap: Seq<int>) -> bool {
    &&& rmap.len() == rv.len()
    &&& slot.len() == pc.len()
    &&& ris.len() == rops.len() && ros.len() == rops.len() && rfl.len() == rops.len() && rsmap.len() == rops.len()
    &&& forall|r: int| 0 <= r < rv.len() ==> 0 <= #[trigger] rmap[r] < pc.len() && rv[r] == pc[rmap[r]]
    &&& 0 <= e < pc.len() && corr_eq_view(pc[e], i, o)
    &&& forall|q: int| 0 <= q < rops.len() ==> 0 <= #[trigger] rsmap[q] < pc.len()
            && pc[rsmap[q]] == resid_view(rops[q], ris[q], ros[q], rfl[q])
    &&& forall|j: int| 0 <= j < pc.len() ==> (0 <= #[trigger] slot[j] < rv.len() && rv[slot[j]] == pc[j])
            || (slot[j] == -1 && corr_eq_view(pc[j], i, o))
            || (slot[j] <= -2 && -slot[j] - 2 < rops.len()
                && pc[j] == resid_view(rops[-slot[j] - 2], ris[-slot[j] - 2], ros[-slot[j] - 2], rfl[-slot[j] - 2]))
}

pub open spec fn resid_total(rops: Seq<CmpOp>, ris: Seq<usize>, ros: Seq<usize>, rfl: Seq<bool>, row: Row, r: Row) -> bool {
    forall|q: int| 0 <= q < rops.len() ==> #[trigger] cmp3(rops[q], r[ris[q] - row.len()], row[ros[q] as int], rfl[q]) is Ok
}

proof fn lemma_resid_eval(db: Database, row: Row, r: Row, op: CmpOp, ri: usize, ro: usize, flip: bool)
    requires ro < row.len() <= ri < row.len() + r.len(),
    ensures eval_pred(db, row + r, resid_view(op, ri, ro, flip)) == cmp3(op, r[ri - row.len()], row[ro as int], flip),
{
    let env = row + r;
    assert(env[ri as int] == r[ri - row.len()]);
    assert(env[ro as int] == row[ro as int]);
    assert(eval_expr(db, env, Expr::Col(ri as nat)) == Ok::<Val, SqlError>(r[ri - row.len()]));
    assert(eval_expr(db, env, Expr::Col(ro as nat)) == Ok::<Val, SqlError>(row[ro as int]));
    if flip {
        assert(eval_pred(db, env, resid_view(op, ri, ro, flip)) == cmp_truth(op, row[ro as int], r[ri - row.len()]));
    } else {
        assert(eval_pred(db, env, resid_view(op, ri, ro, flip)) == cmp_truth(op, r[ri - row.len()], row[ro as int]));
    }
}

proof fn lemma_pair4(db: Database, row: Row, c2: Row, r: Row, p: Pred, rv: Seq<Pred>, rmap: Seq<int>, slot: Seq<int>,
    e: int, i: nat, o: nat, x: int, rops: Seq<CmpOp>, ris: Seq<usize>, ros: Seq<usize>, rfl: Seq<bool>, rsmap: Seq<int>, rd: Reads)
    requires
        split4_ok(and_conjs(p), rv, rmap, slot, e, i, o, rops, ris, ros, rfl, rsmap),
        row.len() == c2.len(),
        o < row.len() <= i < row.len() + r.len(),
        row[o as int] == Val::Int(x),
        r[i - row.len()] is Null || r[i - row.len()] is Int,
        forall|q: int| 0 <= q < rops.len() ==> (#[trigger] ros[q]) < row.len() <= ris[q] < row.len() + r.len(),
        resid_total(rops, ris, ros, rfl, row, r),
        env_agree(row, c2, rd),
        db_agree(db, db, rd),
        forall|k: int| 0 <= k < rv.len() ==> pred_reads(#[trigger] rv[k], rd),
        conjs_ok(db, c2 + r, rv),
    ensures
        eval_pred(db, row + r, p) is Ok,
        (eval_pred(db, row + r, p)->Ok_0 is True) == semi_match(db, c2, rv, i - row.len(), x, rops, ris, ros, rfl, row)(r),
{
    let pc = and_conjs(p);
    let env = row + r;
    let hi = row.len();
    let u = r[i - hi];
    crate::engine_link::locality::lemma_env_agree_push(row, c2, r, rd);
    assert forall|k: int| 0 <= k < rv.len() implies #[trigger] eval_pred(db, env, rv[k]) == eval_pred(db, c2 + r, rv[k]) by {
        crate::engine_link::locality::lemma_pred_local(db, db, env, c2 + r, rv[k], rd);
    }
    assert forall|j: int| 0 <= j < pc.len() && corr_eq_view(#[trigger] pc[j], i, o) implies eval_pred(db, env, pc[j]) is Ok
        && (eval_pred(db, env, pc[j])->Ok_0 is True) == (u == Val::Int(x)) by {
        assert(env[i as int] == u);
        assert(env[o as int] == Val::Int(x));
        lemma_key_eq(db, env, pc[j], i, o, u, x);
        if u is Int {
            assert(compare(u, Val::Int(x)) == Some(crate::spec::numeric::sign(u->Int_0 - x)));
        }
    }
    assert forall|q: int| 0 <= q < rops.len() implies #[trigger] eval_pred(db, env, resid_view(rops[q], ris[q], ros[q], rfl[q]))
        == cmp3(rops[q], r[ris[q] - hi], row[ros[q] as int], rfl[q]) by {
        lemma_resid_eval(db, row, r, rops[q], ris[q], ros[q], rfl[q]);
    }
    assert(conjs_ok(db, env, pc)) by {
        assert forall|j: int| 0 <= j < pc.len() implies #[trigger] eval_pred(db, env, pc[j]) is Ok by {
            if slot[j] >= 0 {
                assert(eval_pred(db, c2 + r, rv[slot[j]]) is Ok);
            } else if slot[j] <= -2 {
                let q = -slot[j] - 2;
                assert(eval_pred(db, env, resid_view(rops[q], ris[q], ros[q], rfl[q])) is Ok);
            }
        }
    }
    lemma_and_conjs_eval(db, env, p);
    let want = semi_match(db, c2, rv, i - hi, x, rops, ris, ros, rfl, row)(r);
    if conjs_true(db, env, pc) {
        assert forall|k: int| 0 <= k < rv.len() implies #[trigger] eval_pred(db, c2 + r, rv[k]) == Ok::<Truth, SqlError>(Truth::True) by {
            assert(eval_pred(db, env, pc[rmap[k]]) == Ok::<Truth, SqlError>(Truth::True));
        }
        assert(eval_pred(db, env, pc[e]) == Ok::<Truth, SqlError>(Truth::True));
        assert forall|q: int| 0 <= q < rops.len() implies #[trigger] cmp3(rops[q], r[ris[q] - row.len()], row[ros[q] as int], rfl[q])
            == Ok::<Truth, SqlError>(Truth::True) by {
            assert(eval_pred(db, env, pc[rsmap[q]]) == Ok::<Truth, SqlError>(Truth::True));
        }
        assert(want);
    }
    if want {
        assert forall|j: int| 0 <= j < pc.len() implies #[trigger] eval_pred(db, env, pc[j]) == Ok::<Truth, SqlError>(Truth::True) by {
            if slot[j] >= 0 {
                assert(eval_pred(db, c2 + r, rv[slot[j]]) == Ok::<Truth, SqlError>(Truth::True));
            } else if slot[j] <= -2 {
                let q = -slot[j] - 2;
                assert(cmp3(rops[q], r[ris[q] - row.len()], row[ros[q] as int], rfl[q]) == Ok::<Truth, SqlError>(Truth::True));
                assert(eval_pred(db, env, resid_view(rops[q], ris[q], ros[q], rfl[q])) == Ok::<Truth, SqlError>(Truth::True));
            }
        }
    }
}

/// The residual comparison classes: comparable in the comparison's order.
pub open spec fn resid_cmp_ok(ci: VClass, co: VClass, flip: bool) -> bool {
    if flip { comparable(co.kind, ci.kind) } else { comparable(ci.kind, co.kind) }
}

/// The static facts of a correlated EXISTS plan with residual comparisons (as `corr_facts`).
pub open spec fn semi_facts<'a, 'b>(db: Database, env: &Env<'a, 'b>, ctx2: Seq<SVal<'a>>, cls: Seq<VClass>, p: Pred,
    tree: Query, rv: Seq<Pred>, rmap: Seq<int>, slot: Seq<int>, e: int, i: nat, o: nat, rops: Seq<CmpOp>,
    ris: Seq<usize>, ros: Seq<usize>, rfl: Seq<bool>, rsmap: Seq<int>, srows: Seq<Row>, vals: Seq<i64>,
    qi_cols: Seq<VClass>) -> bool {
    let hi = ctx2.len();
    &&& env_ok(env, db)
    &&& null_ctx_ok(env, ctx2)
    &&& forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==> #[trigger] row_in(env_row(db, env, tup), cls)
    &&& split4_ok(and_conjs(p), rv, rmap, slot, e, i, o, rops, ris, ros, rfl, rsmap)
    &&& o < hi <= i < hi + qi_cols.len()
    &&& o < cls.len()
    &&& cls[o as int].kind is Int && !cls[o as int].nullable
    &&& crate::engine_link::classes::query_info(db.schema, cls, tree) matches Some(qi) && qi.cols == qi_cols
    &&& qi_cols[i - hi].kind is Int
    &&& forall|q: int| 0 <= q < rops.len() ==> (#[trigger] ros[q]) < hi <= ris[q] < hi + qi_cols.len() && ros[q] < cls.len()
            && resid_cmp_ok(qi_cols[ris[q] - hi], cls[ros[q] as int], rfl[q])
    &&& query_reads(tree, outer_reads(env))
    &&& forall|k: int| 0 <= k < rv.len() ==> pred_reads(#[trigger] rv[k], outer_reads(env))
    &&& forall|k: int| 0 <= k < rv.len() ==> !(#[trigger] rv[k] is And)
    &&& bag_ok(db, svals_view(ctx2), block_query(tree, rv), srows)
    &&& vals.len() == srows.len()
    &&& forall|k: int| 0 <= k < srows.len() ==> i - hi < (#[trigger] srows[k]).len() && srows[k][i - hi] == Val::Int(vals[k] as int)
}

#[verifier::spinoff_prover]
proof fn lemma_semi_pair<'a, 'b>(db: Database, env: &Env<'a, 'b>, ctx2: Seq<SVal<'a>>, cls: Seq<VClass>, p: Pred,
    tree: Query, rv: Seq<Pred>, rmap: Seq<int>, slot: Seq<int>, e: int, i: nat, o: nat, rops: Seq<CmpOp>,
    ris: Seq<usize>, ros: Seq<usize>, rfl: Seq<bool>, rsmap: Seq<int>, srows: Seq<Row>, vals: Seq<i64>,
    qi_cols: Seq<VClass>, row: Row, t: Seq<Row>, j: int, x: int)
    requires
        semi_facts(db, env, ctx2, cls, p, tree, rv, rmap, slot, e, i, o, rops, ris, ros, rfl, rsmap, srows, vals, qi_cols),
        row_in(row, cls),
        row.len() == ctx2.len(),
        env_agree(row, svals_view(ctx2), outer_reads(env)),
        db_agree(db, db, outer_reads(env)),
        row[o as int] == Val::Int(x),
        0 <= j < t.len(),
        crate::engine_link::classes::rows_in(t, qi_cols),
        conjs_ok(db, svals_view(ctx2) + t[j], rv),
    ensures
        eval_pred(db, row + t[j], p) is Ok,
        (eval_pred(db, row + t[j], p)->Ok_0 is True)
            == semi_match(db, svals_view(ctx2), rv, i - row.len(), x, rops, ris, ros, rfl, row)(t[j]),
{
    let r = t[j];
    let hi = row.len();
    assert(row_in(r, qi_cols));
    assert(in_class(r[i - hi], qi_cols[i - hi]));
    assert forall|q: int| 0 <= q < rops.len() implies #[trigger] cmp3(rops[q], r[ris[q] - row.len()], row[ros[q] as int], rfl[q]) is Ok by {
        assert(ros[q] < hi);
        assert(in_class(r[ris[q] - hi], qi_cols[ris[q] - hi]));
        assert(in_class(row[ros[q] as int], cls[ros[q] as int]));
        if rfl[q] {
            lemma_comparable(rops[q], row[ros[q] as int], cls[ros[q] as int], r[ris[q] - hi], qi_cols[ris[q] - hi]);
        } else {
            lemma_comparable(rops[q], r[ris[q] - hi], qi_cols[ris[q] - hi], row[ros[q] as int], cls[ros[q] as int]);
        }
    }
    assert forall|q: int| 0 <= q < rops.len() implies (#[trigger] ros[q]) < row.len() <= ris[q] < row.len() + r.len() by {
        assert(ros[q] < hi);
    }
    lemma_pair4(db, row, svals_view(ctx2), r, p, rv, rmap, slot, e, i, o, x, rops, ris, ros, rfl, rsmap, outer_reads(env));
}

proof fn lemma_semi_rows<'a, 'b>(db: Database, env: &Env<'a, 'b>, tup: Seq<u32>, ctx2: Seq<SVal<'a>>, cls: Seq<VClass>,
    p: Pred, tree: Query, rv: Seq<Pred>, rmap: Seq<int>, slot: Seq<int>, e: int, i: nat, o: nat, rops: Seq<CmpOp>,
    ris: Seq<usize>, ros: Seq<usize>, rfl: Seq<bool>, rsmap: Seq<int>, srows: Seq<Row>, vals: Seq<i64>, qi_cols: Seq<VClass>)
    requires
        semi_facts(db, env, ctx2, cls, p, tree, rv, rmap, slot, e, i, o, rops, ris, ros, rfl, rsmap, srows, vals, qi_cols),
        full_tuple(db, env.inputs@, tup),
    ensures ({
        let row = env_row(db, env, tup);
        let t = eval_query(db, svals_view(ctx2), tree)->Ok_0;
        let x = row[o as int]->Int_0;
        &&& row.len() == ctx2.len()
        &&& row[o as int] is Int
        &&& eval_query(db, svals_view(ctx2), tree) is Ok
        &&& forall|j: int| 0 <= j < t.len() ==> (#[trigger] t[j]).len() == qi_cols.len()
        &&& eval_query(db, row, Query::Filter { pred: p, input: Box::new(tree) })
            == Ok::<Relation, SqlError>(keep(t, semi_match(db, svals_view(ctx2), rv, i - ctx2.len(), x, rops, ris, ros, rfl, row)))
    }),
{
    let row = env_row(db, env, tup);
    let c2 = svals_view(ctx2);
    let hi = ctx2.len();
    lemma_row_agree(db, env, tup, ctx2);
    assert(row_in(row, cls));
    assert(in_class(row[o as int], cls[o as int]));
    let x = row[o as int]->Int_0;
    lemma_rest_filter(db, c2, tree, rv);
    lemma_once(db, env, tup, ctx2, tree);
    let t = eval_query(db, row, tree)->Ok_0;
    crate::engine_link::classes_sound::lemma_query_sound(db, row, cls, tree);
    let f = semi_match(db, c2, rv, i - hi, x, rops, ris, ros, rfl, row);
    assert forall|j: int| 0 <= j < t.len() implies {
        &&& #[trigger] eval_pred(db, row + t[j], p) is Ok
        &&& (eval_pred(db, row + t[j], p)->Ok_0 is True) == f(t[j])
    } by {
        assert(conjs_ok(db, c2 + t[j], rv));
        lemma_semi_pair(db, env, ctx2, cls, p, tree, rv, rmap, slot, e, i, o, rops, ris, ros, rfl, rsmap, srows, vals,
            qi_cols, row, t, j, x);
    }
    assert forall|j: int| 0 <= j < t.len() implies (#[trigger] t[j]).len() == qi_cols.len() by {
        assert(row_in(t[j], qi_cols));
    }
    crate::engine_link::ops::lemma_filter_keeps(db, row, t, p, f);
    lemma_filter_unfold(db, row, p, tree);
}

proof fn lemma_semi_has(db: Database, ctx2: Row, tree: Query, rv: Seq<Pred>, ip: int, x: int, rops: Seq<CmpOp>,
    ris: Seq<usize>, ros: Seq<usize>, rfl: Seq<bool>, row: Row, srows: Seq<Row>, vals: Seq<i64>)
    requires
        eval_query(db, ctx2, tree) is Ok,
        eval_query(db, ctx2, block_query(tree, rv)) is Ok,
        eval_query(db, ctx2, block_query(tree, rv))->Ok_0 == keep(eval_query(db, ctx2, tree)->Ok_0, rest_true(db, ctx2, rv)),
        eval_query(db, ctx2, block_query(tree, rv))->Ok_0.to_multiset() == srows.to_multiset(),
        vals.len() == srows.len(),
        forall|k: int| 0 <= k < srows.len() ==> ip < (#[trigger] srows[k]).len() && srows[k][ip] == Val::Int(vals[k] as int),
        0 <= ip,
    ensures
        (keep(eval_query(db, ctx2, tree)->Ok_0, semi_match(db, ctx2, rv, ip, x, rops, ris, ros, rfl, row)).len() > 0)
            == exists|k: int| 0 <= k < srows.len() && vals[k] as int == x && #[trigger] resid_cmps_true(rops, ris, ros, rfl, row, srows[k]),
{
    let t = eval_query(db, ctx2, tree)->Ok_0;
    let s0 = keep(t, rest_true(db, ctx2, rv));
    let g = key_resid(ip, x, rops, ris, ros, rfl, row);
    let f = semi_match(db, ctx2, rv, ip, x, rops, ris, ros, rfl, row);
    crate::link::join::lemma_keep_keep(t, rest_true(db, ctx2, rv), g);
    crate::link::join::lemma_keep_ext(t, |y: Row| rest_true(db, ctx2, rv)(y) && g(y), f);
    let kept = keep(t, f);
    assert(keep(s0, g) == kept);
    lemma_keep_nonempty(s0, g);
    let has = exists|k: int| 0 <= k < srows.len() && vals[k] as int == x && #[trigger] resid_cmps_true(rops, ris, ros, rfl, row, srows[k]);
    if kept.len() > 0 {
        let j = choose|j: int| 0 <= j < s0.len() && g(#[trigger] s0[j]);
        let k = lemma_bag_contains(srows, s0, j);
        assert(vals[k] as int == x && resid_cmps_true(rops, ris, ros, rfl, row, srows[k]));
    }
    if has {
        let k = choose|k: int| 0 <= k < srows.len() && vals[k] as int == x && #[trigger] resid_cmps_true(rops, ris, ros, rfl, row, srows[k]);
        let j = lemma_bag_contains(s0, srows, k);
        assert(g(s0[j]));
    }
}

/// Whether some inner row of key `x` passes the residuals against the tuple's outer values (`None`: undecided).
fn semi_probe<'a, 'b, 'c>(ix: &KeyIndex, res: &Vec<Resid<'c>>, x: i64, env: &Env<'a, 'b>, tup: &Vec<u32>,
    Ghost(db): Ghost<Database>) -> (r: Option<bool>)
    requires
        env_ok(env, db),
        tuple_ok(db, env.inputs@, tup@),
        kix_wf(*ix),
        res_wf(*ix, res@),
    ensures
        r matches Some(b) ==> b == semi_has(*ix, res@, env_row(db, env, tup@), x as int),
{
    let ghost row = env_row(db, env, tup@);
    if x < ix.lo || (x as i128 - ix.lo as i128) >= ix.head.len() as i128 {
        proof {
            if semi_has(*ix, res@, row, x as int) {
                let t = choose|t: int| 0 <= t < ix.keys@.len() && ix.keys@[t] as int == x && #[trigger] semi_good(res@, row, t);
                assert(ix.lo as int <= ix.keys@[t] < ix.lo as int + ix.head@.len());
            }
        }
        return Some(false);
    }
    let s = (x as i128 - ix.lo as i128) as usize;
    let start = ix.head[s];
    let mut cur = start;
    let nr = res.len();
    while cur != NONE_IX
        invariant
            env_ok(env, db),
            tuple_ok(db, env.inputs@, tup@),
            kix_wf(*ix),
            res_wf(*ix, res@),
            row == env_row(db, env, tup@),
            nr == res@.len(),
            s < ix.head@.len(),
            s as int == x as int - ix.lo as int,
            start == ix.head@[s as int],
            cur == NONE_IX || (cur as int) < ix.keys@.len(),
            cur == NONE_IX || in_chain(ix.next@, start, cur as int),
            forall|t: int| #[trigger] in_chain(ix.next@, start, t) && !in_chain(ix.next@, cur, t) ==> !semi_good(res@, row, t),
            forall|t: int| in_chain(ix.next@, cur, t) ==> #[trigger] in_chain(ix.next@, start, t),
        decreases (if cur == NONE_IX { 0 } else { cur as int + 1 }),
    {
        let c = cur as usize;
        let mut q: usize = 0;
        let mut good = true;
        while q < nr
            invariant
                env_ok(env, db),
                tuple_ok(db, env.inputs@, tup@),
                res_wf(*ix, res@),
                kix_wf(*ix),
                row == env_row(db, env, tup@),
                nr == res@.len(),
                c < ix.keys@.len(),
                q <= nr,
                good ==> forall|y: int| 0 <= y < q ==> #[trigger] cmp3(res@[y].op, res@[y].vals@[c as int]@,
                    row[res@[y].opos as int], res@[y].flip) == Ok::<Truth, SqlError>(Truth::True),
                !good ==> !semi_good(res@, row, c as int),
            decreases nr - q,
        {
            if good {
                let rq = &res[q];
                proof { assert(res@[q as int].vals@.len() == ix.keys@.len()); }
                let iv = rq.vals[c];
                let ov = match read_col(env, tup, rq.opos, Ghost(db)) {
                    Some(v) => v,
                    None => { return None; },
                };
                let t = if rq.flip { cmp_truth_sval(rq.op, ov, iv) } else { cmp_truth_sval(rq.op, iv, ov) };
                proof {
                    assert(t == cmp3(res@[q as int].op, res@[q as int].vals@[c as int]@, row[res@[q as int].opos as int], res@[q as int].flip));
                }
                match t {
                    Ok(Truth::True) => {},
                    Ok(_) => {
                        good = false;
                        proof {
                            assert(cmp3(res@[q as int].op, res@[q as int].vals@[c as int]@, row[res@[q as int].opos as int],
                                res@[q as int].flip) != Ok::<Truth, SqlError>(Truth::True));
                        }
                    },
                    Err(_) => { return None; },
                }
            }
            q = q + 1;
        }
        if good {
            proof {
                assert(in_chain(ix.next@, start, c as int));
                assert(ix.keys@[c as int] as int == ix.lo as int + s);
                assert(semi_good(res@, row, c as int));
            }
            return Some(true);
        }
        let nx = ix.next[c];
        proof {
            assert(ix.next@[c as int] == NONE_IX || ix.next@[c as int] < c);
            assert forall|t: int| #[trigger] in_chain(ix.next@, cur, t) == (t == c as int || in_chain(ix.next@, nx, t)) by {}
            assert forall|t: int| #[trigger] in_chain(ix.next@, start, t) && !in_chain(ix.next@, nx, t) implies !semi_good(res@, row, t) by {
                if in_chain(ix.next@, cur, t) {
                    assert(t == c as int);
                }
            }
            assert forall|t: int| in_chain(ix.next@, nx, t) implies #[trigger] in_chain(ix.next@, start, t) by {
                assert(in_chain(ix.next@, cur, t));
            }
            if nx != NONE_IX {
                assert(in_chain(ix.next@, nx, nx as int));
                assert(in_chain(ix.next@, start, nx as int));
            }
        }
        cur = nx;
    }
    proof {
        if semi_has(*ix, res@, row, x as int) {
            let t = choose|t: int| 0 <= t < ix.keys@.len() && ix.keys@[t] as int == x && #[trigger] semi_good(res@, row, t);
            assert(in_chain(ix.next@, ix.head@[ix.keys@[t] - ix.lo], t));
            assert(!in_chain(ix.next@, NONE_IX, t));
        }
    }
    Some(false)
}

proof fn lemma_semi_tuple<'a, 'b, 'c>(db: Database, env: &Env<'a, 'b>, tup: Seq<u32>, ctx2: Seq<SVal<'a>>, cls: Seq<VClass>,
    sq: Query, p: Pred, tree: Query, rv: Seq<Pred>, rmap: Seq<int>, slot: Seq<int>, e: int, i: nat, o: nat,
    rops: Seq<CmpOp>, ris: Seq<usize>, ros: Seq<usize>, rfl: Seq<bool>, rsmap: Seq<int>, srows: Seq<Row>, vals: Seq<i64>,
    qi_cols: Seq<VClass>, key: EExpr, ix: KeyIndex, res: Seq<Resid<'c>>, neg: bool)
    requires
        semi_facts(db, env, ctx2, cls, p, tree, rv, rmap, slot, e, i, o, rops, ris, ros, rfl, rsmap, srows, vals, qi_cols),
        full_tuple(db, env.inputs@, tup),
        view_expr(key) == Expr::Col(o),
        ix.keys@ == vals,
        res.len() == rops.len(),
        forall|q: int| 0 <= q < res.len() ==> (#[trigger] res[q]).op == rops[q] && res[q].opos == ros[q] && res[q].flip == rfl[q]
            && res[q].vals@.len() == srows.len()
            && forall|k: int| 0 <= k < srows.len() ==> #[trigger] res[q].vals@[k]@ == srows[k][ris[q] - ctx2.len()],
        sq == (Query::Filter { pred: p, input: Box::new(tree) }) || (sq matches Query::Project { exprs, input }
            && *input == (Query::Filter { pred: p, input: Box::new(tree) }) && cols_below(exprs, ctx2.len() + qi_cols.len())),
    ensures
        semi_ok(db, env_row(db, env, tup), exists_view(sq, neg), key, ix, res, neg),
{
    let row = env_row(db, env, tup);
    let c2 = svals_view(ctx2);
    let hi = ctx2.len();
    let ip = i - hi;
    lemma_semi_rows(db, env, tup, ctx2, cls, p, tree, rv, rmap, slot, e, i, o, rops, ris, ros, rfl, rsmap, srows, vals, qi_cols);
    let x = row[o as int]->Int_0;
    let t = eval_query(db, c2, tree)->Ok_0;
    let f = semi_match(db, c2, rv, ip, x, rops, ris, ros, rfl, row);
    let kept = keep(t, f);
    lemma_rest_filter(db, c2, tree, rv);
    lemma_semi_has(db, c2, tree, rv, ip, x, rops, ris, ros, rfl, row, srows, vals);
    let has = semi_has(ix, res, row, x);
    assert forall|k: int| 0 <= k < srows.len() implies #[trigger] resid_cmps_true(rops, ris, ros, rfl, row, srows[k])
        == semi_good(res, row, k) by {
        assert forall|q: int| 0 <= q < rops.len() implies #[trigger] cmp3(rops[q], srows[k][ris[q] - row.len()], row[ros[q] as int], rfl[q])
            == cmp3(res[q].op, res[q].vals@[k]@, row[res[q].opos as int], res[q].flip) by {
            assert(res[q].vals@[k]@ == srows[k][ris[q] - ctx2.len()]);
        }
        if resid_cmps_true(rops, ris, ros, rfl, row, srows[k]) {
            assert forall|q: int| 0 <= q < res.len() implies #[trigger] cmp3(res[q].op, res[q].vals@[k]@, row[res[q].opos as int], res[q].flip)
                == Ok::<Truth, SqlError>(Truth::True) by {
                assert(cmp3(rops[q], srows[k][ris[q] - row.len()], row[ros[q] as int], rfl[q]) == Ok::<Truth, SqlError>(Truth::True));
            }
        }
        if semi_good(res, row, k) {
            assert forall|q: int| 0 <= q < rops.len() implies #[trigger] cmp3(rops[q], srows[k][ris[q] - row.len()], row[ros[q] as int], rfl[q])
                == Ok::<Truth, SqlError>(Truth::True) by {
                assert(cmp3(res[q].op, res[q].vals@[k]@, row[res[q].opos as int], res[q].flip) == Ok::<Truth, SqlError>(Truth::True));
            }
        }
    }
    assert((kept.len() > 0) == has) by {
        if kept.len() > 0 {
            let k = choose|k: int| 0 <= k < srows.len() && vals[k] as int == x && #[trigger] resid_cmps_true(rops, ris, ros, rfl, row, srows[k]);
            assert(semi_good(res, row, k));
        }
        if has {
            let k = choose|k: int| 0 <= k < ix.keys@.len() && ix.keys@[k] as int == x && #[trigger] semi_good(res, row, k);
            assert(resid_cmps_true(rops, ris, ros, rfl, row, srows[k]));
        }
    }
    let fq = Query::Filter { pred: p, input: Box::new(tree) };
    lemma_kept_lens(t, f, qi_cols.len());
    lemma_exists_rows(db, row, sq, fq, kept, hi + qi_cols.len());
    assert(key_val(db, row, key) == x);
    lemma_exists_neg(db, row, sq, has, neg);
    assert forall|q: int| 0 <= q < res.len() implies (#[trigger] res[q]).opos < row.len() by {
        assert(ros[q] < hi);
    }
}

/// A residual comparison `Col(ri) op Col(ro)` (either order) of an inner position `ri >= hi` and an outer position
/// `c <= ro < hi`.
fn resid_cmp<'a>(p: &'a EPred, c: usize, hi: usize) -> (r: Option<(CmpOp, usize, usize, bool)>)
    ensures
        r matches Some((op, ri, ro, flip)) ==> c <= ro < hi <= ri && view_pred(*p) == resid_view(op, ri, ro, flip),
{
    match p {
        EPred::Cmp { op, a, b } => match (a, b) {
            (EExpr::Col(x), EExpr::Col(y)) => {
                proof {
                    assert(view_expr(*a) == Expr::Col(*x as nat));
                    assert(view_expr(*b) == Expr::Col(*y as nat));
                }
                if *x >= hi && c <= *y && *y < hi {
                    Some((*op, *x, *y, false))
                } else if *y >= hi && c <= *x && *x < hi {
                    Some((*op, *y, *x, true))
                } else {
                    None
                }
            },
            _ => None,
        },
        _ => None,
    }
}

/// The parts of a correlated WHERE with residuals: the rest, the key equality (conjunct `e`, inner `i`, outer `o`,
/// the outer column expression) and the residual comparisons.
pub struct Split4<'a> {
    pub rest: Vec<&'a EPred>,
    pub e: usize,
    pub i: usize,
    pub o: usize,
    pub key: &'a EExpr,
    pub rops: Vec<CmpOp>,
    pub ris: Vec<usize>,
    pub ros: Vec<usize>,
    pub rfl: Vec<bool>,
}

/// Split a correlated WHERE: the first correlation equality is the key, other comparisons of an inner and an outer
/// column are residuals, the rest reads no outer position (`None` otherwise).
fn split4_conjs<'a>(conjs: &Vec<&'a EPred>, c: usize, hi: usize)
    -> (r: Option<(Split4<'a>, Ghost<Seq<int>>, Ghost<Seq<int>>, Ghost<Seq<int>>)>)
    ensures
        r matches Some((sp, rmap, slot, rsmap)) ==> {
            &&& split4_ok(conj_views(conjs@), conj_views(sp.rest@), rmap@, slot@, sp.e as int, sp.i as nat, sp.o as nat,
                    sp.rops@, sp.ris@, sp.ros@, sp.rfl@, rsmap@)
            &&& c <= sp.o < hi <= sp.i
            &&& view_expr(*sp.key) == Expr::Col(sp.o as nat)
            &&& forall|q: int| 0 <= q < sp.ris@.len() ==> c <= #[trigger] sp.ros@[q] < hi && hi <= sp.ris@[q]
            &&& forall|x: int| 0 <= x < sp.rest@.len() ==> pred_reads(#[trigger] conj_views(sp.rest@)[x], skip_range(c as nat, hi as nat))
        },
{
    let ghost pc = conj_views(conjs@);
    let mut rest: Vec<&'a EPred> = Vec::new();
    let mut rops: Vec<CmpOp> = Vec::new();
    let mut ris: Vec<usize> = Vec::new();
    let mut ros: Vec<usize> = Vec::new();
    let mut rfl: Vec<bool> = Vec::new();
    let mut found: Option<(usize, usize, usize, &'a EExpr)> = None;
    let ghost mut rv: Seq<Pred> = Seq::empty();
    let ghost mut rmap: Seq<int> = Seq::empty();
    let ghost mut slot: Seq<int> = Seq::empty();
    let ghost mut rsmap: Seq<int> = Seq::empty();
    proof { assert(conj_views(rest@) =~= rv); }
    let n = conjs.len();
    let mut k: usize = 0;
    while k < n
        invariant
            n == conjs@.len(),
            pc == conj_views(conjs@),
            k <= n,
            conj_views(rest@) == rv,
            rmap.len() == rv.len(),
            slot.len() == k,
            ris@.len() == rops@.len() && ros@.len() == rops@.len() && rfl@.len() == rops@.len() && rsmap.len() == rops@.len(),
            forall|r: int| 0 <= r < rv.len() ==> 0 <= #[trigger] rmap[r] < k && rv[r] == pc[rmap[r]],
            found matches Some((e, i, o, key)) ==> e < k && c <= o < hi <= i && corr_eq_view(pc[e as int], i as nat, o as nat)
                && view_expr(*key) == Expr::Col(o as nat),
            forall|q: int| 0 <= q < rops@.len() ==> 0 <= #[trigger] rsmap[q] < k
                && pc[rsmap[q]] == resid_view(rops@[q], ris@[q], ros@[q], rfl@[q]),
            forall|q: int| 0 <= q < ris@.len() ==> c <= #[trigger] ros@[q] < hi && hi <= ris@[q],
            forall|j: int| 0 <= j < k ==> (0 <= #[trigger] slot[j] < rv.len() && rv[slot[j]] == pc[j])
                || (slot[j] == -1 && (found matches Some((e, i, o, key)) && corr_eq_view(pc[j], i as nat, o as nat)))
                || (slot[j] <= -2 && -slot[j] - 2 < rops@.len()
                    && pc[j] == resid_view(rops@[-slot[j] - 2], ris@[-slot[j] - 2], ros@[-slot[j] - 2], rfl@[-slot[j] - 2])),
            forall|x: int| 0 <= x < rv.len() ==> pred_reads(#[trigger] rv[x], skip_range(c as nat, hi as nat)),
        decreases n - k,
    {
        proof { assert(pc[k as int] == view_pred(*conjs@[k as int])); }
        let is_first_key = match found { None => true, Some(_) => false };
        if pred_avoids(conjs[k], c, hi) {
            proof {
                slot = slot.push(rv.len() as int);
                rmap = rmap.push(k as int);
                rv = rv.push(view_pred(*conjs@[k as int]));
            }
            let ghost r0 = rest@;
            rest.push(conjs[k]);
            proof { assert(conj_views(rest@) =~= conj_views(r0).push(view_pred(*conjs@[k as int]))); }
        } else {
            let ke = if is_first_key { corr_eq(conjs[k], c, hi) } else { None };
            match ke {
                Some((i, o, key)) => {
                    proof { slot = slot.push(-1); }
                    found = Some((k, i, o, key));
                },
                None => {
                    match resid_cmp(conjs[k], c, hi) {
                        Some((op, ri, ro, fl)) => {
                            proof {
                                slot = slot.push(-(rops@.len() as int) - 2);
                                rsmap = rsmap.push(k as int);
                            }
                            rops.push(op);
                            ris.push(ri);
                            ros.push(ro);
                            rfl.push(fl);
                        },
                        None => { return None; },
                    }
                },
            }
        }
        k = k + 1;
    }
    let (e, i, o, key) = match found {
        Some(t) => t,
        None => { return None; },
    };
    let sp = Split4 { rest, e, i, o, key, rops, ris, ros, rfl };
    Some((sp, Ghost(rmap), Ghost(slot), Ghost(rsmap)))
}

fn col_values<'a, 'b>(ienv: &Env<'a, 'b>, rs: &RowSet, pos: usize, Ghost(db): Ghost<Database>) -> (r: Option<Vec<SVal<'a>>>)
    requires
        env_ok(ienv, db),
        rowset_wf(db, ienv.inputs@, rs),
    ensures
        r matches Some(vals) ==> vals@.len() == rs.n && forall|k: int| 0 <= k < rs.n ==>
            pos < env_row(db, ienv, #[trigger] src_tuple(rs, k)).len()
            && env_row(db, ienv, src_tuple(rs, k))[pos as int] == vals@[k]@,
{
    let n = rs.n;
    let m = rs.ids.len();
    let mut buf: Vec<u32> = Vec::with_capacity(m);
    let mut k: usize = 0;
    while k < m
        invariant k <= m, buf@.len() == k,
        decreases m - k,
    {
        buf.push(0);
        k = k + 1;
    }
    let mut vals: Vec<SVal<'a>> = Vec::with_capacity(n);
    let mut r: usize = 0;
    while r < n
        invariant
            env_ok(ienv, db),
            rowset_wf(db, ienv.inputs@, rs),
            n == rs.n,
            m == rs.ids@.len(),
            buf@.len() == m,
            r <= n,
            vals@.len() == r,
            forall|k: int| 0 <= k < r ==> pos < env_row(db, ienv, #[trigger] src_tuple(rs, k)).len()
                && env_row(db, ienv, src_tuple(rs, k))[pos as int] == vals@[k]@,
        decreases n - r,
    {
        let mut x: usize = 0;
        while x < m
            invariant
                m == rs.ids@.len(),
                rowset_wf(db, ienv.inputs@, rs),
                r < rs.n,
                x <= m,
                buf@.len() == m,
                forall|y: int| 0 <= y < x ==> buf@[y] == #[trigger] rs.ids@[y]@[r as int],
            decreases m - x,
        {
            proof { assert(rs.ids@[x as int]@.len() == rs.n); }
            let id = rs.ids[x][r];
            buf.set(x, id);
            x = x + 1;
        }
        proof {
            assert(buf@ =~= src_tuple(rs, r as int));
            assert(tuple_ok(db, ienv.inputs@, src_tuple(rs, r as int)));
        }
        match read_col(ienv, &buf, pos, Ghost(db)) {
            Some(v) => { vals.push(v); },
            None => { return None; },
        }
        r = r + 1;
    }
    Some(vals)
}

/// A correlated EXISTS / NOT EXISTS with one equality correlation and residual comparisons of inner and outer
/// columns: the inner block once (with its other conjuncts), its rows indexed by key, and per tuple a walk over the
/// rows of the outer key checking the residuals.
fn plan_semi_corr<'a, 'b>(fuel: u64, env: &Env<'a, 'b>, workers: usize, dispatch: &mut Dispatch, sq: &'a EQuery, neg: bool, ctx2: &Vec<SVal<'a>>,
    cls: &Vec<VClass>, Ghost(db): Ghost<Database>, Ghost(pv): Ghost<Pred>) -> (r: SubEntry<'a>)
    requires
        1 <= workers <= MAX_WORKERS,
        env_ok(env, db),
        null_ctx_ok(env, ctx2@),
        forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==> #[trigger] row_in(env_row(db, env, tup), cls@),
        pv == exists_view(view_query(*sq), neg),
    ensures
        sub_entry_ok(db, env, pv, r),
        entry_total(db, env, pv, r),
    decreases fuel, 0nat,
{
    if fuel < 2 {
        return SubEntry::Plain;
    }
    let c = env.ctx.len();
    let hi = ctx2.len();
    let filt: &'a EQuery = match sq {
        EQuery::Project { input, .. } => &**input,
        _ => sq,
    };
    let (pred, tree): (&'a EPred, &'a EQuery) = match filt {
        EQuery::Filter { pred, input } => (pred, &**input),
        _ => { return SubEntry::Plain; },
    };
    proof {
        assert(view_query(*filt) == Query::Filter { pred: view_pred(*pred), input: Box::new(view_query(*tree)) });
        match sq {
            EQuery::Project { exprs, input } => {
                assert(view_query(*sq) == Query::Project { exprs: view_exprs(exprs@), input: Box::new(view_query(*filt)) });
            },
            _ => { assert(filt == sq); },
        }
    }
    let is_tree = match tree {
        EQuery::Product { .. } => true,
        EQuery::Table(_) => true,
        _ => false,
    };
    if !is_tree || !query_avoids(tree, c, hi) {
        return SubEntry::Plain;
    }
    let mut conjs: Vec<&'a EPred> = Vec::new();
    collect_conjs(pred, &mut conjs);
    let ghost pc = and_conjs(view_pred(*pred));
    proof {
        assert(conj_views(Seq::<&'a EPred>::empty()) =~= Seq::<Pred>::empty());
        assert(conj_views(conjs@) =~= pc);
    }
    let (sp, Ghost(rmap), Ghost(slot), Ghost(rsmap)) = match split4_conjs(&conjs, c, hi) {
        Some(t) => t,
        None => { return SubEntry::Plain; },
    };
    let Split4 { rest, e, i, o, key, rops, ris, ros, rfl } = sp;
    let ghost rv = conj_views(rest@);
    let ghost tv = view_query(*tree);
    let ghost qspec = block_query(tv, rv);
    proof {
        lemma_conjs_atoms(view_pred(*pred));
        assert forall|x: int| 0 <= x < rv.len() implies !(#[trigger] rv[x] is And) by {
            assert(rv[x] == pc[rmap[x]]);
        }
        if rv.len() > 0 {
            lemma_and_all_right(rv);
        }
        assert(block_spec(qspec, tv, conj_views(rest@)));
    }
    let s = match crate::agent::execution::query_evaluator::eval_block_q(fuel - 1, tree, rest, ctx2, env.tabs, workers, dispatch, Ghost(db), Ghost(qspec)) {
        Some(s) => s,
        None => { return SubEntry::Plain; },
    };
    let ienv = Env { ctx: ctx2, tabs: env.tabs, inputs: &s.inputs, posmap: &s.posmap };
    let vals = match key_values(&ienv, &s.rs, i, Ghost(db)) {
        Some(v) => v,
        None => { return SubEntry::Plain; },
    };
    // Classes: the outer key a non-NULL integer, the inner key an integer, the residuals comparable.
    if o >= cls.len() {
        return SubEntry::Plain;
    }
    let ok_o = match cls[o] {
        VClass { kind: VKind::Int { .. }, nullable: false } => true,
        _ => false,
    };
    if !ok_o {
        return SubEntry::Plain;
    }
    let sch = schema_exec();
    let qi = match crate::engine_link::classes_exec::query_info_exec(&sch, cls, tree) {
        Some(q) => q,
        None => { return SubEntry::Plain; },
    };
    let ip = i - hi;
    if ip >= qi.cols.len() {
        return SubEntry::Plain;
    }
    let ok_i = match qi.cols[ip].kind {
        VKind::Int { .. } => true,
        _ => false,
    };
    if !ok_i || qi.cols.len() > usize::MAX - hi {
        return SubEntry::Plain;
    }
    let w = hi + qi.cols.len();
    match sq {
        EQuery::Project { exprs, input } => {
            if !cols_below_exec(exprs, w) {
                return SubEntry::Plain;
            }
        },
        _ => {},
    }
    let ghost srows = src_rows(db, s.inputs@, &s.rs);
    let ghost c2 = svals_view(ctx2@);
    let nr = rops.len();
    let mut res: Vec<Resid<'a>> = Vec::with_capacity(nr);
    let mut q: usize = 0;
    while q < nr
        invariant
            1 <= workers <= MAX_WORKERS,
            env_ok(&ienv, db),
            ienv.ctx@ == ctx2@,
            ienv.inputs@ == s.inputs@,
            rowset_wf(db, ienv.inputs@, &s.rs),
            srows == src_rows(db, s.inputs@, &s.rs),
            c2 == svals_view(ctx2@),
            hi == ctx2@.len(),
            nr == rops@.len(),
            ris@.len() == nr && ros@.len() == nr && rfl@.len() == nr,
            forall|y: int| 0 <= y < ris@.len() ==> c <= #[trigger] ros@[y] < hi && hi <= ris@[y],
            q <= nr,
            res@.len() == q,
            forall|y: int| 0 <= y < q ==> (#[trigger] res@[y]).op == rops@[y] && res@[y].opos == ros@[y] && res@[y].flip == rfl@[y]
                && res@[y].vals@.len() == srows.len() && ris@[y] - hi < qi.cols@.len()
                && ros@[y] < cls@.len() && resid_cmp_ok(qi.cols@[ris@[y] - hi], cls@[ros@[y] as int], rfl@[y])
                && forall|k: int| 0 <= k < srows.len() ==> #[trigger] res@[y].vals@[k]@ == srows[k][ris@[y] - hi],
        decreases nr - q,
    {
        let ri = ris[q];
        let ro = ros[q];
        if ri - hi >= qi.cols.len() || ro >= cls.len() {
            return SubEntry::Plain;
        }
        let ci = qi.cols[ri - hi];
        let co = cls[ro];
        let okc = if rfl[q] { comparable_exec(co.kind, ci.kind) } else { comparable_exec(ci.kind, co.kind) };
        if !okc {
            return SubEntry::Plain;
        }
        let rvals = match col_values(&ienv, &s.rs, ri, Ghost(db)) {
            Some(v) => v,
            None => { return SubEntry::Plain; },
        };
        proof {
            assert forall|k: int| 0 <= k < srows.len() implies #[trigger] rvals@[k]@ == srows[k][ri - hi] by {
                let tp = src_tuple(&s.rs, k);
                assert(env_row(db, &ienv, tp) == c2 + tuple_row(db, s.inputs@, tp));
                assert(srows[k] == tuple_row(db, s.inputs@, tp));
            }
        }
        let ghost before = res@;
        res.push(Resid { op: rops[q], opos: ro, flip: rfl[q], vals: rvals });
        proof {
            assert forall|y: int| 0 <= y < q + 1 implies (#[trigger] res@[y]).op == rops@[y] && res@[y].opos == ros@[y]
                && res@[y].flip == rfl@[y] && res@[y].vals@.len() == srows.len() && ris@[y] - hi < qi.cols@.len()
                && ros@[y] < cls@.len() && resid_cmp_ok(qi.cols@[ris@[y] - hi], cls@[ros@[y] as int], rfl@[y])
                && forall|k: int| 0 <= k < srows.len() ==> #[trigger] res@[y].vals@[k]@ == srows[k][ris@[y] - hi] by {
                if y < q { assert(res@[y] == before[y]); }
            }
        }
        q = q + 1;
    }
    let ghost gvals = vals@;
    let ix = match build_kix(vals) {
        Some(ix) => ix,
        None => { return SubEntry::Plain; },
    };
    proof {
        assert forall|x: int| 0 <= x < srows.len() implies ip < (#[trigger] srows[x]).len()
            && srows[x][ip as int] == Val::Int(gvals[x] as int) by {
            let tp = src_tuple(&s.rs, x);
            assert(env_row(db, &ienv, tp) == c2 + tuple_row(db, s.inputs@, tp));
            assert(srows[x] == tuple_row(db, s.inputs@, tp));
            assert(i < env_row(db, &ienv, tp).len());
        }
        assert forall|y: int| 0 <= y < rops@.len() implies (#[trigger] ros@[y]) < hi <= ris@[y] < hi + qi.cols@.len()
            && ros@[y] < cls@.len() && resid_cmp_ok(qi.cols@[ris@[y] - hi], cls@[ros@[y] as int], rfl@[y]) by {
            assert(res@[y].op == rops@[y]);
        }
        assert(semi_facts(db, env, ctx2@, cls@, view_pred(*pred), tv, rv, rmap, slot, e as int, i as nat, o as nat,
            rops@, ris@, ros@, rfl@, rsmap, srows, gvals, qi.cols@));
        assert(res_wf(ix, res@));
        let fq = Query::Filter { pred: view_pred(*pred), input: Box::new(tv) };
        assert(view_query(*sq) == fq || (view_query(*sq) matches Query::Project { exprs, input }
            && *input == fq && cols_below(exprs, ctx2@.len() + qi.cols@.len())));
        assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) implies
            #[trigger] semi_ok(db, env_row(db, env, tup), pv, *key, ix, res@, neg) by {
            lemma_semi_tuple(db, env, tup, ctx2@, cls@, view_query(*sq), view_pred(*pred), tv, rv, rmap, slot, e as int,
                i as nat, o as nat, rops@, ris@, ros@, rfl@, rsmap, srows, gvals, qi.cols@, *key, ix, res@, neg);
        }
        assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) implies
            #[trigger] eval_pred(db, env_row(db, env, tup), pv) is Ok by {
            assert(semi_ok(db, env_row(db, env, tup), pv, *key, ix, res@, neg));
        }
    }
    SubEntry::Semi { key, ix, res, neg }
}

// ------------------------------------------------------------------------------------------- lazy key-index scans

proof fn lemma_inner_env<'a, 'b>(db: Database, sc: IxScan<'a>, ienv: &Env<'a, 'b>, rid: u32)
    requires
        tables_ok(ienv.tabs, db),
        scan_wf(db, sc),
        ienv.ctx@ == sc.ctx2@,
        ienv.inputs@ == sc.inputs@,
        ienv.posmap@ == sc.posmap@,
        rid < db.tables[sc.t as int].len(),
    ensures
        env_ok(ienv, db),
        tuple_ok(db, ienv.inputs@, seq![rid]),
        env_row(db, ienv, seq![rid]) == svals_view(sc.ctx2@) + db.tables[sc.t as int][rid as int],
{
    let t = sc.t as int;
    let inputs = ienv.inputs@;
    assert(kix_ok(sc.kix, db.tables[t], sc.kpos - sc.ctx2@.len()));
    assert(inputs[0] == Input::<'a>::Base(sc.t));
    assert(input_wf(db, &inputs[0]));
    assert(inputs_wf(db, inputs)) by {
        assert forall|k: int| 0 <= k < inputs.len() implies input_wf(db, #[trigger] &inputs[k]) by {
            assert(k == 0);
        }
    }
    let tup = seq![rid];
    assert(tuple_ok(db, inputs, tup)) by {
        assert forall|k: int| 0 <= k < inputs.len() implies (#[trigger] tup[k] == NULL_ID || tup[k] < input_len(db, &inputs[k])) by {
            assert(k == 0);
        }
    }
    let r = db.tables[t][rid as int];
    assert(tuple_row_k(db, inputs, tup, 0) == Seq::<Val>::empty());
    assert(slot_row(db, &inputs[0], tup[0]) == r);
    assert(tuple_row(db, inputs, tup) == Seq::<Val>::empty() + r);
    assert(Seq::<Val>::empty() + r =~= r);
}

fn ident_posmap(w: usize) -> (r: Vec<(usize, usize)>)
    ensures
        r@.len() == w,
        forall|p: int| 0 <= p < w ==> #[trigger] r@[p] == (0usize, p as usize),
{
    let mut r: Vec<(usize, usize)> = Vec::with_capacity(w);
    let mut p: usize = 0;
    while p < w
        invariant
            p <= w,
            r@.len() == p,
            forall|x: int| 0 <= x < p ==> #[trigger] r@[x] == (0usize, x as usize),
        decreases w - p,
    {
        r.push((0, p));
        p = p + 1;
    }
    r
}

/// Inner row `rid` (of the outer key's bucket) against the outer row: `Some(m)` with `m` whether it matches.
fn row_matches<'a, 'b, 'c, 'd>(sc: &IxScan<'c>, env: &Env<'a, 'b>, tup: &Vec<u32>, ienv: &Env<'c, 'd>, itup: &mut Vec<u32>,
    rid: usize, Ghost(db): Ghost<Database>) -> (r: Option<bool>)
    requires
        env_ok(env, db),
        tuple_ok(db, env.inputs@, tup@),
        scan_wf(db, *sc),
        tables_ok(ienv.tabs, db),
        ienv.ctx@ == sc.ctx2@,
        ienv.inputs@ == sc.inputs@,
        ienv.posmap@ == sc.posmap@,
        old(itup)@.len() == 1,
        rid < db.tables[sc.t as int].len(),
        scan_row_ok(*sc, env_row(db, env, tup@)),
        db.tables[sc.t as int][rid as int][sc.kpos - sc.ctx2@.len()] == env_row(db, env, tup@)[sc.opos as int],
    ensures
        final(itup)@.len() == 1,
        r matches Some(m) ==> m == scan_match(db, *sc, env_row(db, env, tup@))(db.tables[sc.t as int][rid as int]),
        r == Some(true) ==> final(itup)@ == seq![rid as u32],
{
    let ghost row = env_row(db, env, tup@);
    let ghost t = sc.t as int;
    let ghost r = db.tables[t][rid as int];
    let ghost c2 = svals_view(sc.ctx2@);
    let ghost rv = conj_views(sc.rest@);
    let hi = sc.ctx2.len();
    let nr = sc.rops.len();
    let mut q: usize = 0;
    while q < nr
        invariant
            env_ok(env, db),
            tuple_ok(db, env.inputs@, tup@),
            scan_wf(db, *sc),
            tables_ok(ienv.tabs, db),
            itup@.len() == 1,
            row == env_row(db, env, tup@),
            r == db.tables[t][rid as int],
            t == sc.t as int,
            rid < db.tables[t].len(),
            scan_row_ok(*sc, row),
            hi == sc.ctx2@.len(),
            nr == sc.rops@.len(),
            q <= nr,
            forall|y: int| 0 <= y < q ==> #[trigger] cmp3(sc.rops@[y], r[sc.ris@[y] - row.len()], row[sc.ros@[y] as int],
                sc.rfl@[y]) == Ok::<Truth, SqlError>(Truth::True),
        decreases nr - q,
    {
        let ri = sc.ris[q];
        proof { assert(hi <= sc.ris@[q as int] < hi + table_width(t)); }
        let iv = cell(ienv.tabs, sc.t, ri - hi, rid, Ghost(db));
        let ov = match read_col(env, tup, sc.ros[q], Ghost(db)) {
            Some(v) => v,
            None => { return None; },
        };
        let tr = if sc.rfl[q] { cmp_truth_sval(sc.rops[q], ov, iv) } else { cmp_truth_sval(sc.rops[q], iv, ov) };
        proof {
            assert(tr == cmp3(sc.rops@[q as int], r[sc.ris@[q as int] - row.len()], row[sc.ros@[q as int] as int], sc.rfl@[q as int]));
        }
        match tr {
            Ok(Truth::True) => {},
            Ok(_) => {
                proof {
                    assert(!resid_cmps_true(sc.rops@, sc.ris@, sc.ros@, sc.rfl@, row, r)) by {
                        assert(cmp3(sc.rops@[q as int], r[sc.ris@[q as int] - row.len()], row[sc.ros@[q as int] as int],
                            sc.rfl@[q as int]) != Ok::<Truth, SqlError>(Truth::True));
                    }
                    assert(!scan_match(db, *sc, row)(r));
                }
                return Some(false);
            },
            Err(_) => { return None; },
        }
        q = q + 1;
    }
    proof {
        assert(resid_cmps_true(sc.rops@, sc.ris@, sc.ros@, sc.rfl@, row, r));
        lemma_inner_env(db, *sc, ienv, rid as u32);
    }
    itup.set(0, rid as u32);
    proof {
        assert(itup@ =~= seq![rid as u32]);
    }
    let nk = sc.rest.len();
    let mut k: usize = 0;
    while k < nk
        invariant
            env_ok(ienv, db),
            tuple_ok(db, ienv.inputs@, itup@),
            itup@ == seq![rid as u32],
            row == env_row(db, env, tup@),
            r == db.tables[sc.t as int][rid as int],
            c2 == svals_view(sc.ctx2@),
            env_row(db, ienv, itup@) == c2 + r,
            rv == conj_views(sc.rest@),
            nk == sc.rest@.len(),
            k <= nk,
            forall|y: int| 0 <= y < k ==> #[trigger] eval_pred(db, c2 + r, rv[y]) == Ok::<Truth, SqlError>(Truth::True),
        decreases nk - k,
    {
        proof { assert(rv[k as int] == view_pred(*sc.rest@[k as int])); }
        match ev_pred(sc.rest[k], ienv, itup, Ghost(db)) {
            Some(Truth::True) => {},
            Some(_) => {
                proof {
                    assert(!conjs_true(db, c2 + r, rv)) by {
                        assert(eval_pred(db, c2 + r, rv[k as int]) != Ok::<Truth, SqlError>(Truth::True));
                    }
                    assert(!rest_true(db, c2, rv)(r));
                    assert(!scan_match(db, *sc, row)(r));
                }
                return Some(false);
            },
            None => { return None; },
        }
        k = k + 1;
    }
    proof {
        assert(conjs_true(db, c2 + r, rv));
        assert(rest_true(db, c2, rv)(r));
        assert(scan_match(db, *sc, row)(r));
    }
    Some(true)
}

/// Whether some inner row matches the tuple's outer row (`None`: undecided): a walk over the outer key's bucket.
fn ix_probe<'a, 'b, 'c>(sc: &IxScan<'c>, env: &Env<'a, 'b>, tup: &Vec<u32>, Ghost(db): Ghost<Database>) -> (r: Option<bool>)
    requires
        env_ok(env, db),
        tuple_ok(db, env.inputs@, tup@),
        scan_wf(db, *sc),
        scan_row_ok(*sc, env_row(db, env, tup@)),
    ensures
        r matches Some(b) ==> b == ix_has(db, *sc, env_row(db, env, tup@)),
{
    let ghost row = env_row(db, env, tup@);
    let ghost t = sc.t as int;
    let ghost rows = db.tables[t];
    let hi = sc.ctx2.len();
    let x = match read_col(env, tup, sc.opos, Ghost(db)) {
        Some(SVal::Int(x)) => x,
        _ => { return None; },
    };
    let ghost kc = sc.kpos - hi;
    let (b, e) = kix_range(&sc.kix, x, Ghost(rows), Ghost(kc));
    let ienv = Env { ctx: &sc.ctx2, tabs: env.tabs, inputs: &sc.inputs, posmap: &sc.posmap };
    let mut itup: Vec<u32> = vec![0u32];
    let mut p = b;
    while p < e
        invariant
            env_ok(env, db),
            tuple_ok(db, env.inputs@, tup@),
            scan_wf(db, *sc),
            scan_row_ok(*sc, row),
            row == env_row(db, env, tup@),
            t == sc.t as int,
            rows == db.tables[t],
            kc == sc.kpos - hi,
            hi == sc.ctx2@.len(),
            row[sc.opos as int] == Val::Int(x as int),
            tables_ok(ienv.tabs, db),
            ienv.ctx@ == sc.ctx2@,
            ienv.inputs@ == sc.inputs@,
            ienv.posmap@ == sc.posmap@,
            kix_facts(sc.kix, rows, kc, x as int),
            (b as int, e as int) == kbounds(sc.kix, x as int),
            itup@.len() == 1,
            b <= p <= e,
            forall|p2: int| b <= p2 < p ==> !scan_match(db, *sc, row)(rows[#[trigger] kix_row(sc.kix, p2)]),
        decreases e - p,
    {
        let rid = kix_row_exec(&sc.kix, p);
        proof {
            assert(0 <= kix_row(sc.kix, p as int) < rows.len() && rows[kix_row(sc.kix, p as int)][kc] == Val::Int(x as int));
        }
        match row_matches(sc, env, tup, &ienv, &mut itup, rid, Ghost(db)) {
            Some(true) => {
                proof {
                    assert(scan_match(db, *sc, row)(db.tables[t][rid as int]));
                }
                return Some(true);
            },
            Some(false) => {},
            None => { return None; },
        }
        p = p + 1;
    }
    proof {
        if ix_has(db, *sc, row) {
            let j = choose|j: int| 0 <= j < rows.len() && #[trigger] scan_match(db, *sc, row)(db.tables[t][j]);
            assert(rows[j][kc] == Val::Int(x as int));
            let p2 = choose|p2: int| b <= p2 < e && #[trigger] kix_row(sc.kix, p2) == j;
            assert(!scan_match(db, *sc, row)(rows[kix_row(sc.kix, p2)]));
        }
    }
    Some(false)
}

// ------------------------------------------------------------------------------------------- typed scans

proof fn lemma_one_env<'a, 'b>(db: Database, ienv: &Env<'a, 'b>, t: usize, rid: u32)
    requires
        tables_ok(ienv.tabs, db),
        t < TABLE_COUNT,
        db.tables[t as int].len() < NULL_ID,
        svals_ok(ienv.ctx@),
        ienv.inputs@ == seq![Input::<'a>::Base(t)],
        posmap_ok(ienv.posmap@, ienv.inputs@),
        rid < db.tables[t as int].len(),
    ensures
        env_ok(ienv, db),
        tuple_ok(db, ienv.inputs@, seq![rid]),
        env_row(db, ienv, seq![rid]) == svals_view(ienv.ctx@) + db.tables[t as int][rid as int],
{
    let inputs = ienv.inputs@;
    assert(inputs[0] == Input::<'a>::Base(t));
    assert(input_wf(db, &inputs[0]));
    assert(inputs_wf(db, inputs)) by {
        assert forall|k: int| 0 <= k < inputs.len() implies input_wf(db, #[trigger] &inputs[k]) by {
            assert(k == 0);
        }
    }
    let tup = seq![rid];
    assert(tuple_ok(db, inputs, tup)) by {
        assert forall|k: int| 0 <= k < inputs.len() implies (#[trigger] tup[k] == NULL_ID || tup[k] < input_len(db, &inputs[k])) by {
            assert(k == 0);
        }
    }
    let r = db.tables[t as int][rid as int];
    assert(tuple_row_k(db, inputs, tup, 0) == Seq::<Val>::empty());
    assert(slot_row(db, &inputs[0], tup[0]) == r);
    assert(tuple_row(db, inputs, tup) == Seq::<Val>::empty() + r);
    assert(Seq::<Val>::empty() + r =~= r);
}

/// One side of a compiled check of the rest over table `t`: a column of the table (integer family), or, when the
/// family `want` is given, an expression reading no inner position evaluated once to a constant key.
fn ty_side_of<'a, 'b>(e: &'a EExpr, ienv: &Env<'a, 'b>, t: usize, hi: usize, w: usize, want: Option<TyFam>,
    Ghost(db): Ghost<Database>) -> (r: Option<(TySide, TyFam)>)
    requires
        tables_ok(ienv.tabs, db),
        svals_ok(ienv.ctx@),
        posmap_ok(ienv.posmap@, ienv.inputs@),
        t < TABLE_COUNT,
        db.tables[t as int].len() < NULL_ID,
        ienv.inputs@ == seq![Input::<'a>::Base(t)],
        ienv.ctx@.len() == hi,
        w == table_width(t as int),
        hi + w <= usize::MAX,
    ensures
        r matches Some((s, f)) ==> {
            &&& side_wf(s, f, db.tables[t as int].len())
            &&& (want matches Some(g) ==> f == g)
            &&& forall|rid: int| 0 <= rid < db.tables[t as int].len() ==>
                #[trigger] eval_expr(db, svals_view(ienv.ctx@) + db.tables[t as int][rid], view_expr(*e))
                    == Ok::<Val, SqlError>(side_val(s, f, rid))
        },
{
    let ghost c2 = svals_view(ienv.ctx@);
    let ghost rows = db.tables[t as int];
    proof {
        assert(table_ok(ienv.tabs, db, t as int));
    }
    match e {
        EExpr::Col(i) => {
            if *i >= hi && *i - hi < w {
                let c = match ty_col(ienv.tabs, t, *i - hi, Ghost(db)) {
                    Some(c) => c,
                    None => { return None; },
                };
                match want {
                    Some(g) => {
                        if !fam_eq(c.fam, g) {
                            return None;
                        }
                    },
                    None => {},
                }
                proof {
                    assert forall|rid: int| 0 <= rid < rows.len() implies
                        #[trigger] eval_expr(db, c2 + rows[rid], view_expr(*e)) == Ok::<Val, SqlError>(side_val(TySide::Col(c), c.fam, rid)) by {
                        crate::agent::storage_access::base_tables::lemma_table_row(db, t as int, rid);
                        assert((c2 + rows[rid])[*i as int] == rows[rid][*i - hi]);
                        assert(ty_val(c, rid) == rows[rid][(*i - hi) as int]);
                    }
                }
                return Some((TySide::Col(c), c.fam));
            }
        },
        _ => {},
    }
    let g = match want {
        Some(g) => g,
        None => { return None; },
    };
    if !crate::agent::planning::column_references::expr_avoids(e, hi, hi + w) {
        return None;
    }
    if ienv.tabs.rows[t] == 0 {
        return None;
    }
    let itup: Vec<u32> = vec![0u32];
    proof {
        assert(itup@ =~= seq![0u32]);
        lemma_one_env(db, ienv, t, 0);
    }
    let v = match ev_expr(e, ienv, &itup, Ghost(db)) {
        Some(v) => v,
        None => { return None; },
    };
    let side = match sval_key(v, g) {
        Some(Some(k)) => TySide::Key(k),
        _ => match g {
            TyFam::Date => match ts_date_key(v) {
                Some(k) => TySide::TsKey(k),
                None => { return None; },
            },
            _ => { return None; },
        },
    };
    proof {
        assert(v@ == side_val(side, g, 0));
        lemma_const_rows(db, ienv, t, hi, w, *e, v@);
        assert forall|rid: int| 0 <= rid < rows.len() implies
            #[trigger] eval_expr(db, c2 + rows[rid], view_expr(*e)) == Ok::<Val, SqlError>(side_val(side, g, rid)) by {
            assert(side_val(side, g, rid) == side_val(side, g, 0));
        }
    }
    Some((side, g))
}

/// The date key of a timestamp constant at midnight: `v` is the timestamp of the date of key `k`.
fn ts_date_key<'a>(v: SVal<'a>) -> (r: Option<i128>)
    ensures r matches Some(k) ==> v@ == Val::Ts(crate::spec::datetime::date_as_usecs(k - 10957)),
{
    match v {
        SVal::Ts(ts) => {
            let q = ts / crate::spec::limits::USECS_PER_DAY;
            if q < -0x1_0000_0000i64 || q > 0x1_0000_0000i64 {
                return None;
            }
            let qq = q as i128;
            let u = crate::spec::limits::USECS_PER_DAY as i128;
            proof {
                assert(u == 86_400_000_000);
                assert(-0x1_0000_0000 * 86_400_000_000 <= qq * u <= 0x1_0000_0000 * 86_400_000_000) by (nonlinear_arith)
                    requires -0x1_0000_0000 <= qq <= 0x1_0000_0000, u == 86_400_000_000;
            }
            if qq * u != ts as i128 {
                return None;
            }
            proof {
                assert(crate::spec::datetime::date_as_usecs(q as int) == ts as int);
            }
            Some(q as i128 + 10957)
        },
        _ => None,
    }
}

proof fn lemma_const_rows<'a, 'b>(db: Database, ienv: &Env<'a, 'b>, t: usize, hi: usize, w: usize, e: EExpr, v: Val)
    requires
        tables_ok(ienv.tabs, db),
        t < TABLE_COUNT,
        ienv.ctx@.len() == hi,
        w == table_width(t as int),
        db.tables[t as int].len() > 0,
        crate::engine_link::locality::expr_reads(view_expr(e), skip_range(hi as nat, (hi + w) as nat)),
        eval_expr(db, svals_view(ienv.ctx@) + db.tables[t as int][0], view_expr(e)) == Ok::<Val, SqlError>(v),
    ensures
        forall|rid: int| 0 <= rid < db.tables[t as int].len() ==>
            #[trigger] eval_expr(db, svals_view(ienv.ctx@) + db.tables[t as int][rid], view_expr(e)) == Ok::<Val, SqlError>(v),
{
    let c2 = svals_view(ienv.ctx@);
    let rows = db.tables[t as int];
    let x = c2 + rows[0];
    let rd = skip_range(hi as nat, (hi + w) as nat);
    assert forall|rid: int| 0 <= rid < rows.len() implies
        #[trigger] eval_expr(db, c2 + rows[rid], view_expr(e)) == Ok::<Val, SqlError>(v) by {
        let y = c2 + rows[rid];
        crate::agent::storage_access::base_tables::lemma_table_row(db, t as int, 0);
        crate::agent::storage_access::base_tables::lemma_table_row(db, t as int, rid);
        assert(env_agree(x, y, rd)) by {
            assert forall|i: int| 0 <= i < x.len() && col_read_ok(i as nat, rd) implies #[trigger] x[i] == y[i] by {
                assert(i < hi);
            }
        }
        assert(db_agree(db, db, rd));
        crate::engine_link::locality::lemma_expr_local(db, db, x, y, view_expr(e), rd);
    }
}

/// The compiled form of a conjunct of the rest (a comparison of typed sides of one family), deciding it on every
/// row of table `t`.
fn ty_chk_of<'a, 'b>(p: &'a EPred, ienv: &Env<'a, 'b>, t: usize, hi: usize, w: usize, Ghost(db): Ghost<Database>)
    -> (r: Option<TyChk>)
    requires
        tables_ok(ienv.tabs, db),
        svals_ok(ienv.ctx@),
        posmap_ok(ienv.posmap@, ienv.inputs@),
        t < TABLE_COUNT,
        db.tables[t as int].len() < NULL_ID,
        ienv.inputs@ == seq![Input::<'a>::Base(t)],
        ienv.ctx@.len() == hi,
        w == table_width(t as int),
        hi + w <= usize::MAX,
    ensures
        r matches Some(ch) ==> {
            &&& chk_wf(ch, db.tables[t as int].len())
            &&& forall|rid: int| 0 <= rid < db.tables[t as int].len() ==>
                #[trigger] eval_pred(db, svals_view(ienv.ctx@) + db.tables[t as int][rid], view_pred(*p))
                    == Ok::<Truth, SqlError>(truth_of(chk_holds(ch, rid)))
        },
{
    match p {
        EPred::Cmp { op, a, b } => {
            let (sa, fa, sb) = match ty_side_of(a, ienv, t, hi, w, None, Ghost(db)) {
                Some((sa, fa)) => {
                    let (sb, _fb) = match ty_side_of(b, ienv, t, hi, w, Some(fa), Ghost(db)) {
                        Some(x) => x,
                        None => { return None; },
                    };
                    (sa, fa, sb)
                },
                None => {
                    let (sb, fb) = match ty_side_of(b, ienv, t, hi, w, None, Ghost(db)) {
                        Some(x) => x,
                        None => { return None; },
                    };
                    let (sa, _fa) = match ty_side_of(a, ienv, t, hi, w, Some(fb), Ghost(db)) {
                        Some(x) => x,
                        None => { return None; },
                    };
                    (sa, fb, sb)
                },
            };
            let ch = TyChk { op: *op, a: sa, b: sb, fam: fa };
            proof {
                let c2 = svals_view(ienv.ctx@);
                let rows = db.tables[t as int];
                assert forall|rid: int| 0 <= rid < rows.len() implies
                    #[trigger] eval_pred(db, c2 + rows[rid], view_pred(*p)) == Ok::<Truth, SqlError>(truth_of(chk_holds(ch, rid))) by {
                    assert(eval_expr(db, c2 + rows[rid], view_expr(*a)) == Ok::<Val, SqlError>(side_val(sa, fa, rid)));
                    assert(eval_expr(db, c2 + rows[rid], view_expr(*b)) == Ok::<Val, SqlError>(side_val(sb, fa, rid)));
                    lemma_side_cmp(fa, *op, sa, sb, rows.len(), rid);
                }
            }
            Some(ch)
        },
        _ => None,
    }
}

/// The typed form of a scan over table `t`: typed residual columns and compiled rest (`None` when a part has none).
fn build_ty<'a, 'b>(ienv: &Env<'a, 'b>, t: usize, hi: usize, w: usize, ris: &Vec<usize>, rest: &Vec<&'a EPred>,
    Ghost(db): Ghost<Database>) -> (r: Option<TyScan>)
    requires
        tables_ok(ienv.tabs, db),
        svals_ok(ienv.ctx@),
        posmap_ok(ienv.posmap@, ienv.inputs@),
        t < TABLE_COUNT,
        db.tables[t as int].len() < NULL_ID,
        ienv.inputs@ == seq![Input::<'a>::Base(t)],
        ienv.ctx@.len() == hi,
        w == table_width(t as int),
        hi + w <= usize::MAX,
        forall|q: int| 0 <= q < ris@.len() ==> hi <= #[trigger] ris@[q] < hi + w,
    ensures
        r matches Some(ty) ==> ty_parts_ok(db, svals_view(ienv.ctx@), t as int, hi as int, ris@, conj_views(rest@), ty),
{
    let ghost c2 = svals_view(ienv.ctx@);
    let ghost rows = db.tables[t as int];
    let ghost rv = conj_views(rest@);
    proof {
        assert(table_ok(ienv.tabs, db, t as int));
    }
    let n = ienv.tabs.rows[t];
    let nr = ris.len();
    let mut rcols: Vec<TyCol> = Vec::with_capacity(nr);
    let mut q: usize = 0;
    while q < nr
        invariant
            tables_ok(ienv.tabs, db),
            t < TABLE_COUNT,
            w == table_width(t as int),
            nr == ris@.len(),
            forall|y: int| 0 <= y < ris@.len() ==> hi <= #[trigger] ris@[y] < hi + w,
            q <= nr,
            rcols@.len() == q,
            forall|y: int| 0 <= y < q ==> tycol_of(db, #[trigger] rcols@[y], t as int, ris@[y] - hi),
        decreases nr - q,
    {
        proof { assert(hi <= ris@[q as int] < hi + w); }
        let c = match ty_col(ienv.tabs, t, ris[q] - hi, Ghost(db)) {
            Some(c) => c,
            None => { return None; },
        };
        rcols.push(c);
        q = q + 1;
    }
    let nk = rest.len();
    let mut chks: Vec<TyChk> = Vec::with_capacity(nk);
    let mut k: usize = 0;
    while k < nk
        invariant
            tables_ok(ienv.tabs, db),
            svals_ok(ienv.ctx@),
            posmap_ok(ienv.posmap@, ienv.inputs@),
            t < TABLE_COUNT,
            db.tables[t as int].len() < NULL_ID,
            ienv.inputs@ == seq![Input::<'a>::Base(t)],
            ienv.ctx@.len() == hi,
            w == table_width(t as int),
            hi + w <= usize::MAX,
            c2 == svals_view(ienv.ctx@),
            rows == db.tables[t as int],
            rv == conj_views(rest@),
            n == rows.len(),
            nk == rest@.len(),
            k <= nk,
            chks@.len() == k,
            forall|y: int| 0 <= y < k ==> #[trigger] chk_wf(chks@[y], n as nat),
            forall|y: int, rid: int|
                #![trigger eval_pred(db, c2 + rows[rid], rv[y])]
                #![trigger chk_holds(chks@[y], rid)]
                0 <= y < k && 0 <= rid < rows.len() ==>
                eval_pred(db, c2 + rows[rid], rv[y]) == Ok::<Truth, SqlError>(truth_of(chk_holds(chks@[y], rid))),
        decreases nk - k,
    {
        let ch = match ty_chk_of(rest[k], ienv, t, hi, w, Ghost(db)) {
            Some(ch) => ch,
            None => { return None; },
        };
        let ghost before = chks@;
        chks.push(ch);
        proof {
            assert(rv[k as int] == view_pred(*rest@[k as int]));
            assert forall|y: int, rid: int|
                #![trigger eval_pred(db, c2 + rows[rid], rv[y])]
                #![trigger chk_holds(chks@[y], rid)]
                0 <= y < k + 1 && 0 <= rid < rows.len() implies
                eval_pred(db, c2 + rows[rid], rv[y]) == Ok::<Truth, SqlError>(truth_of(chk_holds(chks@[y], rid))) by {
                if y < k {
                    assert(chks@[y] == before[y]);
                } else {
                    assert(chks@[y] == ch);
                    assert(eval_pred(db, c2 + rows[rid], view_pred(*rest@[k as int])) == Ok::<Truth, SqlError>(truth_of(chk_holds(ch, rid))));
                }
            }
            assert forall|y: int| 0 <= y < k + 1 implies #[trigger] chk_wf(chks@[y], n as nat) by {
                if y < k { assert(chks@[y] == before[y]); }
            }
        }
        k = k + 1;
    }
    let ty = TyScan { rcols, chks, n };
    proof {
        assert(chks_wf(ty.chks@, ty.n as nat)) by {
            assert forall|y: int| 0 <= y < ty.chks@.len() implies #[trigger] chk_wf(ty.chks@[y], ty.n as nat) by {
                assert(chk_wf(chks@[y], n as nat));
            }
        }
    }
    Some(ty)
}

/// Typed: inner row `rid` passes the rest and the residuals against the outer keys `okeys` (residual `q` compares
/// with the outer value `kval(fam, okeys[q])`).
fn ty_row_match<'c>(sc: &IxScan<'c>, ty: &TyScan, okeys: &Vec<i128>, rid: usize, Ghost(db): Ghost<Database>,
    Ghost(row): Ghost<Row>) -> (r: bool)
    requires
        ty_ok(db, *sc, *ty),
        scan_wf(db, *sc),
        okeys@.len() == sc.rops@.len(),
        row.len() == sc.ctx2@.len(),
        forall|q: int| 0 <= q < sc.rops@.len() ==> (#[trigger] sc.ros@[q]) < row.len()
            && row[sc.ros@[q] as int] == kval(ty.rcols@[q].fam, okeys@[q] as int),
        rid < db.tables[sc.t as int].len(),
    ensures
        r == (rest_true(db, svals_view(sc.ctx2@), conj_views(sc.rest@))(db.tables[sc.t as int][rid as int])
            && resid_cmps_true(sc.rops@, sc.ris@, sc.ros@, sc.rfl@, row, db.tables[sc.t as int][rid as int])),
{
    let ghost t = sc.t as int;
    let ghost r = db.tables[t][rid as int];
    let ghost c2 = svals_view(sc.ctx2@);
    let ghost rv = conj_views(sc.rest@);
    let ghost hi = sc.ctx2@.len();
    let nr = sc.rops.len();
    let mut q: usize = 0;
    while q < nr
        invariant
            ty_ok(db, *sc, *ty),
            scan_wf(db, *sc),
            okeys@.len() == sc.rops@.len(),
            row.len() == hi,
            hi == sc.ctx2@.len(),
            t == sc.t as int,
            r == db.tables[t][rid as int],
            rid < db.tables[t].len(),
            forall|y: int| 0 <= y < sc.rops@.len() ==> (#[trigger] sc.ros@[y]) < row.len()
                && row[sc.ros@[y] as int] == kval(ty.rcols@[y].fam, okeys@[y] as int),
            nr == sc.rops@.len(),
            q <= nr,
            forall|y: int| 0 <= y < q ==> #[trigger] cmp3(sc.rops@[y], r[sc.ris@[y] - row.len()], row[sc.ros@[y] as int],
                sc.rfl@[y]) == Ok::<Truth, SqlError>(Truth::True),
        decreases nr - q,
    {
        proof {
            assert(tycol_of(db, ty.rcols@[q as int], t, sc.ris@[q as int] - hi));
        }
        let c = &ty.rcols[q];
        let iv = ty_get(c, rid);
        let ov = okeys[q];
        let op = sc.rops[q];
        let h = if sc.rfl[q] { key_cmp_exec(op, ov, iv) } else { key_cmp_exec(op, iv, ov) };
        proof {
            let f = ty.rcols@[q as int].fam;
            assert(ty_val(*c, rid as int) == r[sc.ris@[q as int] - hi]);
            assert(r[sc.ris@[q as int] - row.len()] == kval(f, iv as int));
            assert(row[sc.ros@[q as int] as int] == kval(f, ov as int));
            lemma_kval_cmp(f, op, iv as int, ov as int);
            lemma_kval_cmp(f, op, ov as int, iv as int);
        }
        if !h {
            proof {
                assert(cmp3(sc.rops@[q as int], r[sc.ris@[q as int] - row.len()], row[sc.ros@[q as int] as int], sc.rfl@[q as int])
                    != Ok::<Truth, SqlError>(Truth::True));
                assert(!resid_cmps_true(sc.rops@, sc.ris@, sc.ros@, sc.rfl@, row, r));
            }
            return false;
        }
        q = q + 1;
    }
    proof {
        assert(resid_cmps_true(sc.rops@, sc.ris@, sc.ros@, sc.rfl@, row, r));
    }
    let ok = chks_eval(&ty.chks, rid, Ghost(ty.n as nat));
    proof {
        if ok {
            assert forall|k: int| 0 <= k < rv.len() implies #[trigger] eval_pred(db, c2 + r, rv[k]) == Ok::<Truth, SqlError>(Truth::True) by {
                assert(chk_holds(ty.chks@[k], rid as int));
            }
            assert(conjs_true(db, c2 + r, rv));
        } else {
            let k = choose|k: int| 0 <= k < ty.chks@.len() && !#[trigger] chk_holds(ty.chks@[k], rid as int);
            assert(eval_pred(db, c2 + r, rv[k]) != Ok::<Truth, SqlError>(Truth::True));
            assert(!conjs_true(db, c2 + r, rv));
        }
    }
    ok
}

/// The outer keys of the residuals on the tuple: `Some(Some(ks))` the keys in the inner columns' families,
/// `Some(None)` an outer value is NULL (no inner row passes), `None` a value of another family (undecided).
fn outer_keys<'a, 'b, 'c>(sc: &IxScan<'c>, ty: &TyScan, env: &Env<'a, 'b>, tup: &Vec<u32>, Ghost(db): Ghost<Database>)
    -> (r: Option<Option<Vec<i128>>>)
    requires
        env_ok(env, db),
        tuple_ok(db, env.inputs@, tup@),
        ty_ok(db, *sc, *ty),
        scan_wf(db, *sc),
        scan_row_ok(*sc, env_row(db, env, tup@)),
    ensures
        r matches Some(Some(ks)) ==> ks@.len() == sc.rops@.len() && forall|q: int| 0 <= q < sc.rops@.len() ==>
            #[trigger] env_row(db, env, tup@)[sc.ros@[q] as int] == kval(ty.rcols@[q].fam, ks@[q] as int),
        r matches Some(None) ==> exists|q: int| 0 <= q < sc.rops@.len() && (#[trigger] env_row(db, env, tup@)[sc.ros@[q] as int]) is Null,
{
    let ghost row = env_row(db, env, tup@);
    let nr = sc.rops.len();
    let mut ks: Vec<i128> = Vec::new();
    let mut q: usize = 0;
    while q < nr
        invariant
            env_ok(env, db),
            tuple_ok(db, env.inputs@, tup@),
            ty_ok(db, *sc, *ty),
            scan_wf(db, *sc),
            row == env_row(db, env, tup@),
            nr == sc.rops@.len(),
            ty.rcols@.len() == nr,
            q <= nr,
            ks@.len() == q,
            forall|y: int| 0 <= y < q ==> #[trigger] row[sc.ros@[y] as int] == kval(ty.rcols@[y].fam, ks@[y] as int),
        decreases nr - q,
    {
        let v = match read_col(env, tup, sc.ros[q], Ghost(db)) {
            Some(v) => v,
            None => { return None; },
        };
        match sval_key(v, ty.rcols[q].fam) {
            Some(Some(k)) => { ks.push(k); },
            Some(None) => {
                proof { assert(row[sc.ros@[q as int] as int] is Null); }
                return Some(None);
            },
            None => { return None; },
        }
        q = q + 1;
    }
    Some(Some(ks))
}

/// Typed `ix_probe`: whether some inner row matches the tuple's outer row (`None`: undecided, use `ix_probe`).
fn ty_probe<'a, 'b, 'c>(sc: &IxScan<'c>, ty: &TyScan, env: &Env<'a, 'b>, tup: &Vec<u32>, Ghost(db): Ghost<Database>)
    -> (r: Option<bool>)
    requires
        env_ok(env, db),
        tuple_ok(db, env.inputs@, tup@),
        scan_wf(db, *sc),
        ty_ok(db, *sc, *ty),
        scan_row_ok(*sc, env_row(db, env, tup@)),
    ensures
        r matches Some(b) ==> b == ix_has(db, *sc, env_row(db, env, tup@)),
{
    let ghost row = env_row(db, env, tup@);
    let ghost t = sc.t as int;
    let ghost rows = db.tables[t];
    let hi = sc.ctx2.len();
    let x = match read_col(env, tup, sc.opos, Ghost(db)) {
        Some(SVal::Int(x)) => x,
        _ => { return None; },
    };
    let ghost kc = sc.kpos - hi;
    let ks = match outer_keys(sc, ty, env, tup, Ghost(db)) {
        Some(Some(ks)) => ks,
        Some(None) => {
            proof {
                let q = choose|q: int| 0 <= q < sc.rops@.len() && (#[trigger] row[sc.ros@[q] as int]) is Null;
                if ix_has(db, *sc, row) {
                    let j = choose|j: int| 0 <= j < rows.len() && #[trigger] scan_match(db, *sc, row)(db.tables[t][j]);
                    let r = rows[j];
                    assert(resid_cmps_true(sc.rops@, sc.ris@, sc.ros@, sc.rfl@, row, r));
                    assert(cmp3(sc.rops@[q], r[sc.ris@[q] - row.len()], row[sc.ros@[q] as int], sc.rfl@[q]) == Ok::<Truth, SqlError>(Truth::True));
                }
            }
            return Some(false);
        },
        None => { return None; },
    };
    let (b, e) = kix_range(&sc.kix, x, Ghost(rows), Ghost(kc));
    let mut p = b;
    while p < e
        invariant
            env_ok(env, db),
            tuple_ok(db, env.inputs@, tup@),
            scan_wf(db, *sc),
            ty_ok(db, *sc, *ty),
            scan_row_ok(*sc, row),
            row == env_row(db, env, tup@),
            t == sc.t as int,
            rows == db.tables[t],
            kc == sc.kpos - hi,
            hi == sc.ctx2@.len(),
            row[sc.opos as int] == Val::Int(x as int),
            ks@.len() == sc.rops@.len(),
            forall|q: int| 0 <= q < sc.rops@.len() ==>
                #[trigger] row[sc.ros@[q] as int] == kval(ty.rcols@[q].fam, ks@[q] as int),
            kix_facts(sc.kix, rows, kc, x as int),
            (b as int, e as int) == kbounds(sc.kix, x as int),
            b <= p <= e,
            forall|p2: int| b <= p2 < p ==> !scan_match(db, *sc, row)(rows[#[trigger] kix_row(sc.kix, p2)]),
        decreases e - p,
    {
        let rid = kix_row_exec(&sc.kix, p);
        proof {
            assert(0 <= kix_row(sc.kix, p as int) < rows.len() && rows[kix_row(sc.kix, p as int)][kc] == Val::Int(x as int));
            assert forall|q: int| 0 <= q < sc.rops@.len() implies (#[trigger] sc.ros@[q]) < row.len()
                && row[sc.ros@[q] as int] == kval(ty.rcols@[q].fam, ks@[q] as int) by {
                assert(row[sc.ros@[q] as int] == kval(ty.rcols@[q].fam, ks@[q] as int));
            }
        }
        let m = ty_row_match(sc, ty, &ks, rid, Ghost(db), Ghost(row));
        proof {
            let r = rows[rid as int];
            assert(scan_match(db, *sc, row)(r) == (rest_true(db, svals_view(sc.ctx2@), conj_views(sc.rest@))(r)
                && key_resid(kc, x as int, sc.rops@, sc.ris@, sc.ros@, sc.rfl@, row)(r)));
        }
        if m {
            return Some(true);
        }
        p = p + 1;
    }
    proof {
        if ix_has(db, *sc, row) {
            let j = choose|j: int| 0 <= j < rows.len() && #[trigger] scan_match(db, *sc, row)(db.tables[t][j]);
            assert(rows[j][kc] == Val::Int(x as int));
            let p2 = choose|p2: int| b <= p2 < e && #[trigger] kix_row(sc.kix, p2) == j;
            assert(!scan_match(db, *sc, row)(rows[kix_row(sc.kix, p2)]));
        }
    }
    Some(false)
}

/// The class analysis proves `p` total (no SQL error) on rows of the classes `cls`.
pub open spec fn pred_never(schema: crate::spec::types::Schema, cls: Seq<VClass>, p: Pred) -> bool {
    crate::engine_link::classes::pred_info(schema, cls, p) matches Some(pi) && pi.errs is Never
}

/// The static facts of a lazy scan for the correlated WHERE `p` over base table `sc.t`: `p` splits into the rest, the
/// key equality of the indexed inner column and the outer key, and the residual comparisons; the rest reads no
/// outer position and is total (class analysis) on every pair of an outer row and an inner row; the residuals
/// compare classes that compare.
pub open spec fn scan_facts<'a, 'b>(db: Database, env: &Env<'a, 'b>, cls: Seq<VClass>, p: Pred, sc: IxScan<'a>,
    rmap: Seq<int>, slot: Seq<int>, e: int, rsmap: Seq<int>, qi_cols: Seq<VClass>) -> bool {
    let ctx2 = sc.ctx2@;
    let hi = ctx2.len();
    let rv = conj_views(sc.rest@);
    let i = sc.kpos as nat;
    let o = sc.opos as nat;
    &&& scan_wf(db, sc)
    &&& env_ok(env, db)
    &&& null_ctx_ok(env, ctx2)
    &&& forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==> #[trigger] row_in(env_row(db, env, tup), cls)
    &&& cls.len() == hi
    &&& split4_ok(and_conjs(p), rv, rmap, slot, e, i, o, sc.rops@, sc.ris@, sc.ros@, sc.rfl@, rsmap)
    &&& o < hi <= i < hi + qi_cols.len()
    &&& cls[o as int].kind is Int && !cls[o as int].nullable
    &&& crate::engine_link::classes::query_info(db.schema, cls, Query::Table(sc.t as nat)) matches Some(qi) && qi.cols == qi_cols
    &&& qi_cols[i - hi].kind is Int
    &&& forall|q: int| 0 <= q < sc.rops@.len() ==> (#[trigger] sc.ros@[q]) < hi <= sc.ris@[q] < hi + qi_cols.len()
            && resid_cmp_ok(qi_cols[sc.ris@[q] - hi], cls[sc.ros@[q] as int], sc.rfl@[q])
    &&& forall|k: int| 0 <= k < rv.len() ==> pred_reads(#[trigger] rv[k], outer_reads(env)) && !(rv[k] is And)
    &&& forall|k: int| 0 <= k < rv.len() ==> #[trigger] pred_never(db.schema, cls + qi_cols, rv[k])
}

proof fn lemma_rest_one(db: Database, row: Row, c2: Row, cls: Seq<VClass>, qi_cols: Seq<VClass>, p: Pred, r: Row, rd: Reads)
    requires
        crate::spec::typing::db_wf(db),
        row_in(row + r, cls + qi_cols),
        env_agree(row + r, c2 + r, rd),
        db_agree(db, db, rd),
        pred_reads(p, rd),
        pred_never(db.schema, cls + qi_cols, p),
    ensures
        eval_pred(db, c2 + r, p) is Ok,
{
    crate::engine_link::classes_sound::lemma_pred_sound(db, row + r, cls + qi_cols, p);
    crate::engine_link::locality::lemma_pred_local(db, db, row + r, c2 + r, p, rd);
}

/// The rest is total on an inner row in the null context: the class analysis on the pair with an outer row, then
/// locality.
proof fn lemma_rest_ok<'a, 'b>(db: Database, env: &Env<'a, 'b>, row: Row, c2: Row, cls: Seq<VClass>, qi_cols: Seq<VClass>,
    rv: Seq<Pred>, r: Row)
    requires
        crate::spec::typing::db_wf(db),
        row_in(row, cls),
        row_in(r, qi_cols),
        env_agree(row, c2, outer_reads(env)),
        db_agree(db, db, outer_reads(env)),
        forall|k: int| 0 <= k < rv.len() ==> pred_reads(#[trigger] rv[k], outer_reads(env)),
        forall|k: int| 0 <= k < rv.len() ==> #[trigger] pred_never(db.schema, cls + qi_cols, rv[k]),
    ensures
        conjs_ok(db, c2 + r, rv),
{
    let rd = outer_reads(env);
    crate::engine_link::classes_values::lemma_row_in_concat(row, cls, r, qi_cols);
    crate::engine_link::locality::lemma_env_agree_push(row, c2, r, rd);
    assert forall|k: int| 0 <= k < rv.len() implies #[trigger] eval_pred(db, c2 + r, rv[k]) is Ok by {
        assert(pred_reads(rv[k], rd));
        assert(pred_never(db.schema, cls + qi_cols, rv[k]));
        lemma_rest_one(db, row, c2, cls, qi_cols, rv[k], r, rd);
    }
}

proof fn lemma_scan_pair<'a, 'b>(db: Database, env: &Env<'a, 'b>, cls: Seq<VClass>, p: Pred, sc: IxScan<'a>,
    rmap: Seq<int>, slot: Seq<int>, e: int, rsmap: Seq<int>, qi_cols: Seq<VClass>, row: Row, r: Row, x: int)
    requires
        scan_facts(db, env, cls, p, sc, rmap, slot, e, rsmap, qi_cols),
        row_in(row, cls),
        row.len() == sc.ctx2@.len(),
        env_agree(row, svals_view(sc.ctx2@), outer_reads(env)),
        db_agree(db, db, outer_reads(env)),
        row[sc.opos as int] == Val::Int(x),
        row_in(r, qi_cols),
    ensures
        eval_pred(db, row + r, p) is Ok,
        (eval_pred(db, row + r, p)->Ok_0 is True) == scan_match(db, sc, row)(r),
{
    let c2 = svals_view(sc.ctx2@);
    let hi = row.len();
    let rv = conj_views(sc.rest@);
    let (i, o) = (sc.kpos as nat, sc.opos as nat);
    let (rops, ris, ros, rfl) = (sc.rops@, sc.ris@, sc.ros@, sc.rfl@);
    assert(crate::spec::typing::db_wf(db)) by { assert(tables_ok(env.tabs, db)); }
    lemma_rest_ok(db, env, row, c2, cls, qi_cols, rv, r);
    assert(in_class(r[i - hi], qi_cols[i - hi]));
    assert forall|q: int| 0 <= q < rops.len() implies #[trigger] cmp3(rops[q], r[ris[q] - row.len()], row[ros[q] as int], rfl[q]) is Ok by {
        assert(ros[q] < hi);
        assert(in_class(r[ris[q] - hi], qi_cols[ris[q] - hi]));
        assert(in_class(row[ros[q] as int], cls[ros[q] as int]));
        if rfl[q] {
            lemma_comparable(rops[q], row[ros[q] as int], cls[ros[q] as int], r[ris[q] - hi], qi_cols[ris[q] - hi]);
        } else {
            lemma_comparable(rops[q], r[ris[q] - hi], qi_cols[ris[q] - hi], row[ros[q] as int], cls[ros[q] as int]);
        }
    }
    assert forall|q: int| 0 <= q < rops.len() implies (#[trigger] ros[q]) < row.len() <= ris[q] < row.len() + r.len() by {
        assert(ros[q] < hi);
    }
    lemma_pair4(db, row, c2, r, p, rv, rmap, slot, e, i, o, x, rops, ris, ros, rfl, rsmap, outer_reads(env));
}

proof fn lemma_scan_rows<'a, 'b>(db: Database, env: &Env<'a, 'b>, tup: Seq<u32>, cls: Seq<VClass>, p: Pred, sc: IxScan<'a>,
    rmap: Seq<int>, slot: Seq<int>, e: int, rsmap: Seq<int>, qi_cols: Seq<VClass>)
    requires
        scan_facts(db, env, cls, p, sc, rmap, slot, e, rsmap, qi_cols),
        full_tuple(db, env.inputs@, tup),
    ensures ({
        let row = env_row(db, env, tup);
        let t = db.tables[sc.t as int];
        &&& scan_row_ok(sc, row)
        &&& row_in(row, cls)
        &&& env_agree(row, svals_view(sc.ctx2@), outer_reads(env))
        &&& db_agree(db, db, outer_reads(env))
        &&& crate::engine_link::classes::rows_in(t, qi_cols)
        &&& forall|j: int| 0 <= j < t.len() ==> (#[trigger] t[j]).len() == qi_cols.len()
        &&& eval_query(db, row, Query::Filter { pred: p, input: Box::new(Query::Table(sc.t as nat)) })
            == Ok::<Relation, SqlError>(keep(t, scan_match(db, sc, row)))
    }),
{
    let row = env_row(db, env, tup);
    let hi = sc.ctx2@.len();
    let o = sc.opos as nat;
    lemma_row_agree(db, env, tup, sc.ctx2@);
    assert(row_in(row, cls));
    assert(in_class(row[o as int], cls[o as int]));
    let x = row[o as int]->Int_0;
    let tree = Query::Table(sc.t as nat);
    assert(crate::spec::typing::db_wf(db)) by { assert(tables_ok(env.tabs, db)); }
    crate::engine_link::classes_sound::lemma_query_sound(db, row, cls, tree);
    let t = db.tables[sc.t as int];
    assert(eval_query(db, row, tree) == Ok::<Relation, SqlError>(t));
    let f = scan_match(db, sc, row);
    assert forall|j: int| 0 <= j < t.len() implies {
        &&& #[trigger] eval_pred(db, row + t[j], p) is Ok
        &&& (eval_pred(db, row + t[j], p)->Ok_0 is True) == f(t[j])
    } by {
        assert(row_in(t[j], qi_cols));
        lemma_scan_pair(db, env, cls, p, sc, rmap, slot, e, rsmap, qi_cols, row, t[j], x);
    }
    assert forall|j: int| 0 <= j < t.len() implies (#[trigger] t[j]).len() == qi_cols.len() by {
        assert(row_in(t[j], qi_cols));
    }
    assert forall|q: int| 0 <= q < sc.ros@.len() implies #[trigger] sc.ros@[q] < row.len() by {
        assert(sc.ros@[q] < hi);
    }
    crate::engine_link::ops::lemma_filter_keeps(db, row, t, p, f);
    lemma_filter_unfold(db, row, p, tree);
}

proof fn lemma_ix_semi_tuple<'a, 'b>(db: Database, env: &Env<'a, 'b>, tup: Seq<u32>, cls: Seq<VClass>, sq: Query, p: Pred,
    sc: IxScan<'a>, rmap: Seq<int>, slot: Seq<int>, e: int, rsmap: Seq<int>, qi_cols: Seq<VClass>, neg: bool)
    requires
        scan_facts(db, env, cls, p, sc, rmap, slot, e, rsmap, qi_cols),
        full_tuple(db, env.inputs@, tup),
        sq == (Query::Filter { pred: p, input: Box::new(Query::Table(sc.t as nat)) }) || (sq matches Query::Project { exprs, input }
            && *input == (Query::Filter { pred: p, input: Box::new(Query::Table(sc.t as nat)) })
            && cols_below(exprs, sc.ctx2@.len() + qi_cols.len())),
    ensures
        ixsemi_ok(db, env_row(db, env, tup), exists_view(sq, neg), sc, neg),
{
    let row = env_row(db, env, tup);
    let hi = sc.ctx2@.len();
    lemma_scan_rows(db, env, tup, cls, p, sc, rmap, slot, e, rsmap, qi_cols);
    let t = db.tables[sc.t as int];
    let f = scan_match(db, sc, row);
    let kept = keep(t, f);
    let fq = Query::Filter { pred: p, input: Box::new(Query::Table(sc.t as nat)) };
    lemma_kept_lens(t, f, qi_cols.len());
    lemma_exists_rows(db, row, sq, fq, kept, hi + qi_cols.len());
    lemma_keep_nonempty(t, f);
    let has = ix_has(db, sc, row);
    assert((kept.len() > 0) == has) by {
        if kept.len() > 0 {
            let j = choose|j: int| 0 <= j < t.len() && f(#[trigger] t[j]);
            assert(scan_match(db, sc, row)(db.tables[sc.t as int][j]));
        }
        if has {
            let j = choose|j: int| 0 <= j < t.len() && #[trigger] scan_match(db, sc, row)(db.tables[sc.t as int][j]);
            assert(f(t[j]));
        }
    }
    lemma_exists_neg(db, row, sq, has, neg);
}

/// The lazy scan of a correlated WHERE `pred` over one base table `tree` (`None`: no key index for the key
/// equality, or a conjunct outside the scan's forms or the class analysis). Also the table's width.
fn plan_scan<'a, 'b>(env: &Env<'a, 'b>, pred: &'a EPred, tree: &'a EQuery, cls: &Vec<VClass>, Ghost(db): Ghost<Database>)
    -> (r: Option<(IxScan<'a>, usize, Ghost<(Seq<int>, Seq<int>, int, Seq<int>, Seq<VClass>)>)>)
    requires
        env_ok(env, db),
        forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==> #[trigger] row_in(env_row(db, env, tup), cls@),
    ensures
        r matches Some((sc, w, g)) ==> view_query(*tree) == Query::Table(sc.t as nat) && w == g@.4.len()
            && sc.ctx2@.len() + w <= usize::MAX
            && scan_facts(db, env, cls@, view_pred(*pred), sc, g@.0, g@.1, g@.2, g@.3, g@.4),
{
    let t = match tree {
        EQuery::Table(t) => *t,
        _ => { return None; },
    };
    if t >= TABLE_COUNT {
        return None;
    }
    proof {
        assert(tables_ok(env.tabs, db));
        assert(table_ok(env.tabs, db, t as int));
    }
    let ctx2 = null_ctx(env);
    let c = env.ctx.len();
    let hi = ctx2.len();
    let mut conjs: Vec<&'a EPred> = Vec::new();
    collect_conjs(pred, &mut conjs);
    let ghost pc = and_conjs(view_pred(*pred));
    proof {
        assert(conj_views(Seq::<&'a EPred>::empty()) =~= Seq::<Pred>::empty());
        assert(conj_views(conjs@) =~= pc);
    }
    let (sp, Ghost(rmap), Ghost(slot), Ghost(rsmap)) = match split4_conjs(&conjs, c, hi) {
        Some(x) => x,
        None => { return None; },
    };
    let Split4 { rest, e, i, o, key, rops, ris, ros, rfl } = sp;
    let ghost rv = conj_views(rest@);
    if cls.len() != hi || o >= cls.len() {
        return None;
    }
    let ok_o = match cls[o] {
        VClass { kind: VKind::Int { .. }, nullable: false } => true,
        _ => false,
    };
    if !ok_o {
        return None;
    }
    let sch = schema_exec();
    let qi = match crate::engine_link::classes_exec::query_info_exec(&sch, cls, tree) {
        Some(q) => q,
        None => { return None; },
    };
    let w = qi.cols.len();
    proof {
        assert(view_query(*tree) == Query::Table(t as nat));
        assert(qi.cols@ == crate::engine_link::classes::table_classes(schema_spec()[t as int]));
        assert(w == table_width(t as int));
    }
    if i - hi >= w {
        return None;
    }
    let kc = i - hi;
    let ok_i = match qi.cols[kc].kind {
        VKind::Int { .. } => true,
        _ => false,
    };
    if !ok_i || w > usize::MAX - hi {
        return None;
    }
    let kix = match env.tabs.ix[t][kc] {
        Some(k) => k,
        None => { return None; },
    };
    proof {
        assert(env.tabs.ix@[t as int][kc as int] == Some(kix));
        assert(kc < table_width(t as int));
        assert(env.tabs.ix@[t as int][kc as int] matches Some(k) ==> kix_ok(k, db.tables[t as int], kc as int));
        assert(kix_ok(kix, db.tables[t as int], kc as int));
    }
    // The residuals compare comparable classes.
    let nr = rops.len();
    let mut q: usize = 0;
    while q < nr
        invariant
            nr == rops@.len(),
            ris@.len() == nr && ros@.len() == nr && rfl@.len() == nr,
            forall|y: int| 0 <= y < ris@.len() ==> c <= #[trigger] ros@[y] < hi && hi <= ris@[y],
            w == qi.cols@.len(),
            cls@.len() == hi,
            q <= nr,
            forall|y: int| 0 <= y < q ==> (#[trigger] ros@[y]) < hi <= ris@[y] < hi + w
                && resid_cmp_ok(qi.cols@[ris@[y] - hi], cls@[ros@[y] as int], rfl@[y]),
        decreases nr - q,
    {
        let ri = ris[q];
        let ro = ros[q];
        if ri - hi >= w {
            return None;
        }
        let ci = qi.cols[ri - hi];
        let co = cls[ro];
        let okc = if rfl[q] { comparable_exec(co.kind, ci.kind) } else { comparable_exec(ci.kind, co.kind) };
        if !okc {
            return None;
        }
        q = q + 1;
    }
    // The rest is total on every (outer, inner) pair.
    let icls = crate::engine_link::classes_exec_ops::concat_classes(cls, &qi.cols);
    let nk = rest.len();
    let mut k: usize = 0;
    while k < nk
        invariant
            nk == rest@.len(),
            rv == conj_views(rest@),
            icls@ == cls@ + qi.cols@,
            crate::exec::relational::schema::view_schema(sch@) == schema_spec(),
            k <= nk,
            forall|y: int| 0 <= y < k ==> #[trigger] pred_never(schema_spec(), cls@ + qi.cols@, rv[y]),
        decreases nk - k,
    {
        proof { assert(rv[k as int] == view_pred(*rest@[k as int])); }
        let okp = match crate::engine_link::classes_exec::pred_info_exec(&sch, &icls, rest[k]) {
            Some(pi) => match pi.errs {
                Errs::Never => true,
                _ => false,
            },
            None => false,
        };
        if !okp {
            return None;
        }
        k = k + 1;
    }
    let inputs: Vec<Input<'a>> = vec![Input::Base(t)];
    let posmap = ident_posmap(w);
    proof {
        assert(inputs@ =~= seq![Input::<'a>::Base(t)]);
        assert(posmap_ok(posmap@, inputs@)) by {
            let inp = inputs@;
            assert(prefix_width(inp, 0) == 0);
            assert(prefix_width(inp, 1) == prefix_width(inp, 0) + input_width(&inp[0]));
            assert(input_width(&inp[0]) == table_width(t as int));
            assert forall|p: int| 0 <= p < posmap@.len() implies {
                let (k, c) = #[trigger] posmap@[p];
                &&& k < inp.len()
                &&& c < input_width(&inp[k as int])
                &&& p == prefix_width(inp, k as nat) + c
            } by {
                assert(posmap@[p] == (0usize, p as usize));
            }
        }
        assert(db.tables[t as int].len() < NULL_ID);
        assert forall|q: int| 0 <= q < ris@.len() implies hi <= #[trigger] ris@[q] < hi + w by {
            assert(ros@[q] < hi);
        }
    }
    let ty = {
        let ienv = Env { ctx: &ctx2, tabs: env.tabs, inputs: &inputs, posmap: &posmap };
        build_ty(&ienv, t, hi, w, &ris, &rest, Ghost(db))
    };
    let sc = IxScan { t, kpos: i, kix, opos: o, rops, ris, ros, rfl, rest, ctx2, inputs, posmap, ty };
    proof {
        lemma_conjs_atoms(view_pred(*pred));
        assert forall|x: int| 0 <= x < rv.len() implies pred_reads(#[trigger] rv[x], outer_reads(env)) && !(rv[x] is And) by {
            assert(rv[x] == pc[rmap[x]]);
        }
        assert(sc.inputs@ =~= seq![Input::<'a>::Base(t)]);
        assert(posmap_ok(sc.posmap@, sc.inputs@)) by {
            let inp = sc.inputs@;
            assert(prefix_width(inp, 0) == 0);
            assert(prefix_width(inp, 1) == prefix_width(inp, 0) + input_width(&inp[0]));
            assert(input_width(&inp[0]) == table_width(t as int));
            assert forall|p: int| 0 <= p < sc.posmap@.len() implies {
                let (k, c) = #[trigger] sc.posmap@[p];
                &&& k < inp.len()
                &&& c < input_width(&inp[k as int])
                &&& p == prefix_width(inp, k as nat) + c
            } by {
                assert(sc.posmap@[p] == (0usize, p as usize));
            }
        }
        assert(sc.t < TABLE_COUNT);
        assert(hi <= sc.kpos < hi + table_width(t as int));
        assert(kix_ok(sc.kix, db.tables[t as int], sc.kpos - hi));
        assert(svals_ok(sc.ctx2@));
        assert forall|q: int| 0 <= q < sc.ris@.len() implies hi <= #[trigger] sc.ris@[q] < hi + table_width(t as int) by {
            assert(sc.ros@[q] < hi);
            assert(hi <= sc.ris@[q] < hi + w);
        }
        assert(scan_wf(db, sc));
        assert(scan_facts(db, env, cls@, view_pred(*pred), sc, rmap, slot, e as int, rsmap, qi.cols@));
    }
    Some((sc, w, Ghost((rmap, slot, e as int, rsmap, qi.cols@))))
}

/// A correlated EXISTS / NOT EXISTS over one base table with a key index of the inner key column: per tuple, a walk
/// over the outer key's bucket (no precomputation).
fn plan_ix_semi<'a, 'b>(env: &Env<'a, 'b>, sq: &'a EQuery, neg: bool, cls: &Vec<VClass>, Ghost(db): Ghost<Database>,
    Ghost(pv): Ghost<Pred>) -> (r: SubEntry<'a>)
    requires
        env_ok(env, db),
        forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==> #[trigger] row_in(env_row(db, env, tup), cls@),
        pv == exists_view(view_query(*sq), neg),
    ensures
        sub_entry_ok(db, env, pv, r),
        entry_total(db, env, pv, r),
{
    let filt: &'a EQuery = match sq {
        EQuery::Project { input, .. } => &**input,
        _ => sq,
    };
    let (pred, tree): (&'a EPred, &'a EQuery) = match filt {
        EQuery::Filter { pred, input } => (pred, &**input),
        _ => { return SubEntry::Plain; },
    };
    proof {
        assert(view_query(*filt) == Query::Filter { pred: view_pred(*pred), input: Box::new(view_query(*tree)) });
        match sq {
            EQuery::Project { exprs, input } => {
                assert(view_query(*sq) == Query::Project { exprs: view_exprs(exprs@), input: Box::new(view_query(*filt)) });
            },
            _ => { assert(filt == sq); },
        }
    }
    let (sc, w, Ghost(g)) = match plan_scan(env, pred, tree, cls, Ghost(db)) {
        Some(x) => x,
        None => { return SubEntry::Plain; },
    };
    let hi = sc.ctx2.len();
    match sq {
        EQuery::Project { exprs, input } => {
            if !cols_below_exec(exprs, hi + w) {
                return SubEntry::Plain;
            }
        },
        _ => {},
    }
    proof {
        let fq = Query::Filter { pred: view_pred(*pred), input: Box::new(Query::Table(sc.t as nat)) };
        assert(view_query(*sq) == fq || (view_query(*sq) matches Query::Project { exprs, input }
            && *input == fq && cols_below(exprs, sc.ctx2@.len() + g.4.len())));
        assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) implies
            #[trigger] ixsemi_ok(db, env_row(db, env, tup), pv, sc, neg) by {
            lemma_ix_semi_tuple(db, env, tup, cls@, view_query(*sq), view_pred(*pred), sc, g.0, g.1, g.2, g.3, g.4, neg);
        }
        assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) implies
            #[trigger] eval_pred(db, env_row(db, env, tup), pv) is Ok by {
            assert(ixsemi_ok(db, env_row(db, env, tup), pv, sc, neg));
        }
    }
    SubEntry::IxSemi { sc, neg, pre: None }
}

// ------------------------------------------------------------------------------------------- lazy key-index aggregates

// ------------------------------------------------------------------- accumulation over the bucket

pub fn agg_step<'a>(agg: &EAgg, c: i64, s: i128, sc: u32, x: SVal<'a>, v: SVal<'a>, Ghost(vs): Ghost<Seq<Val>>)
    -> (r: Option<(i64, i128, u32, SVal<'a>)>)
    requires
        crate::agent::aggregation::general_group_by::cell_rel(view_agg(*agg), c as int, s as int, x@, sc as int, vs),
        c >= 0,
        sval_ok(x),
        sval_ok(v),
    ensures
        r matches Some((c2, s2, sc2, x2)) ==> crate::agent::aggregation::general_group_by::cell_rel(view_agg(*agg), c2 as int, s2 as int, x2@,
            sc2 as int, vs.push(v@)) && c2 >= 0 && sval_ok(x2),
{
    let ghost vs2 = vs.push(v@);
    proof {
        assert(vs2.drop_last() =~= vs);
        assert(vs2.last() == v@);
    }
    match agg {
        EAgg::CountStar => {
            let c2 = inc_i64(c)?;
            Some((c2, s, sc, x))
        },
        EAgg::Count(_) => match v {
            SVal::Null => Some((c, s, sc, x)),
            _ => {
                let c2 = inc_i64(c)?;
                Some((c2, s, sc, x))
            },
        },
        EAgg::Sum { kind, .. } => {
            let (c2, s2, sc2) = sum_step(*kind, c, s, sc, v)?;
            proof {
                crate::agent::aggregation::general_group_by::lemma_sum_step(*kind, c as int, s as int, sc as int, vs, v@, c2 as int, s2 as int, sc2 as int);
            }
            Some((c2, s2, sc2, x))
        },
        EAgg::Avg { kind, .. } => {
            let (c2, s2, sc2) = sum_step(*kind, c, s, sc, v)?;
            proof {
                crate::agent::aggregation::general_group_by::lemma_sum_step(*kind, c as int, s as int, sc as int, vs, v@, c2 as int, s2 as int, sc2 as int);
            }
            Some((c2, s2, sc2, x))
        },
        EAgg::Min(_) => {
            let x2 = ext_step(false, x, v)?;
            Some((c, s, sc, x2))
        },
        EAgg::Max(_) => {
            let x2 = ext_step(true, x, v)?;
            Some((c, s, sc, x2))
        },
        EAgg::DistinctAgg(_) => None,
    }
}

pub fn agg_final<'a>(agg: &EAgg, c: i64, s: i128, sc: u32, x: SVal<'a>, Ghost(vs): Ghost<Seq<Val>>) -> (r: Option<SVal<'a>>)
    requires
        crate::agent::aggregation::general_group_by::cell_rel(view_agg(*agg), c as int, s as int, x@, sc as int, vs),
        c >= 0,
        sval_ok(x),
    ensures
        r matches Some(v) ==> agg_value(view_agg(*agg), vs) == Ok::<Val, SqlError>(v@) && sval_ok(v),
{
    match agg {
        EAgg::CountStar => Some(SVal::Int(c)),
        EAgg::Count(_) => Some(SVal::Int(c)),
        EAgg::Sum { kind, .. } => {
            if c == 0 {
                return Some(SVal::Null);
            }
            match kind {
                NumKind::Int4 => {
                    if s >= -0x8000_0000_0000_0000i128 && s <= 0x7fff_ffff_ffff_ffffi128 {
                        Some(SVal::Int(s as i64))
                    } else {
                        None
                    }
                },
                NumKind::Int8 => {
                    proof {
                        lemma_num_in_range_small(s as int, 0);
                    }
                    Some(SVal::Num(s, 0))
                },
                NumKind::Numeric => {
                    proof {
                        lemma_num_in_range_small(s as int, sc as nat);
                    }
                    Some(SVal::Num(s, sc))
                },
            }
        },
        EAgg::Avg { kind, .. } => {
            if c == 0 {
                return Some(SVal::Null);
            }
            let ds: u32 = match kind {
                NumKind::Numeric => sc,
                _ => 0,
            };
            proof {
                lemma_num_in_range_small(s as int, ds as nat);
                assert((c as i128) as int == c as int);
            }
            match crate::exec::fns::div::num_div_exec(s, ds, c as i128, 0) {
                Ok(Ok(ev)) => match scalar_from_eval(&ev) {
                    Some(sv) => if is_ts(sv) { None } else { Some(sv) },
                    None => None,
                },
                _ => None,
            }
        },
        EAgg::Min(_) => Some(x),
        EAgg::Max(_) => Some(x),
        EAgg::DistinctAgg(_) => None,
    }
}

pub fn ix_agg_arg<'a, 'b>(a: &'a EAgg, env: &Env<'a, 'b>, tup: &Vec<u32>, Ghost(db): Ghost<Database>) -> (r: Option<SVal<'a>>)
    requires
        env_ok(env, db),
        tuple_ok(db, env.inputs@, tup@),
    ensures
        r matches Some(v) ==> agg_arg(db, env_row(db, env, tup@), view_agg(*a)) == Ok::<Val, SqlError>(v@) && sval_ok(v),
{
    match a {
        EAgg::CountStar => Some(SVal::Null),
        EAgg::Count(e) => ev_expr(e, env, tup, Ghost(db)),
        EAgg::Sum { arg, .. } => ev_expr(arg, env, tup, Ghost(db)),
        EAgg::Min(e) => ev_expr(e, env, tup, Ghost(db)),
        EAgg::Max(e) => ev_expr(e, env, tup, Ghost(db)),
        EAgg::Avg { arg, .. } => ev_expr(arg, env, tup, Ghost(db)),
        EAgg::DistinctAgg(_) => None,
    }
}

pub open spec fn bseq(rows: Seq<Row>, ix: KIx, b: int, k: int) -> Seq<Row> {
    Seq::new(k as nat, |m: int| rows[kix_row(ix, b + m)])
}

pub open spec fn bids(ix: KIx, b: int, k: int) -> Seq<int> {
    Seq::new(k as nat, |m: int| kix_row(ix, b + m))
}

pub proof fn lemma_keep_sub(rows: Seq<Row>, idx: Seq<int>, f: spec_fn(Row) -> bool)
    requires
        forall|m: int| 0 <= m < idx.len() ==> 0 <= #[trigger] idx[m] < rows.len(),
        forall|m1: int, m2: int| 0 <= m1 < m2 < idx.len() ==> #[trigger] idx[m1] < #[trigger] idx[m2],
        forall|i: int| 0 <= i < rows.len() && f(#[trigger] rows[i]) ==> exists|m: int| 0 <= m < idx.len() && #[trigger] idx[m] == i,
    ensures
        keep(rows, f) == keep(idx.map_values(|i: int| rows[i]), f),
    decreases rows.len(),
{
    let n = rows.len();
    let sub = idx.map_values(|i: int| rows[i]);
    if n == 0 {
        if idx.len() > 0 {
            assert(0 <= idx[0] < rows.len());
        }
        assert(sub.len() == 0);
    } else {
        let rd = rows.drop_last();
        let last = n - 1;
        if idx.len() > 0 && idx[idx.len() - 1] == last {
            let id = idx.drop_last();
            assert forall|m: int| 0 <= m < id.len() implies 0 <= #[trigger] id[m] < rd.len() by {
                assert(idx[m] < idx[idx.len() - 1]);
            }
            assert forall|m1: int, m2: int| 0 <= m1 < m2 < id.len() implies #[trigger] id[m1] < #[trigger] id[m2] by {
                assert(idx[m1] < idx[m2]);
            }
            assert forall|i: int| 0 <= i < rd.len() && f(#[trigger] rd[i]) implies exists|m: int| 0 <= m < id.len() && #[trigger] id[m] == i by {
                assert(rd[i] == rows[i]);
                let m = choose|m: int| 0 <= m < idx.len() && #[trigger] idx[m] == i;
                assert(m != idx.len() - 1);
                assert(id[m] == i);
            }
            lemma_keep_sub(rd, id, f);
            let subd = id.map_values(|i: int| rd[i]);
            assert(subd =~= sub.drop_last()) by {
                assert forall|m: int| 0 <= m < subd.len() implies subd[m] == sub.drop_last()[m] by {
                    assert(id[m] < rd.len());
                    assert(rd[id[m]] == rows[id[m]]);
                }
            }
            assert(sub.last() == rows.last());
        } else {
            assert forall|m: int| 0 <= m < idx.len() implies #[trigger] idx[m] < last by {
                if m < idx.len() - 1 {
                    assert(idx[m] < idx[idx.len() - 1]);
                }
            }
            if f(rows[last]) {
                let m = choose|m: int| 0 <= m < idx.len() && #[trigger] idx[m] == last;
                assert(idx[m] < last);
            }
            assert forall|m: int| 0 <= m < idx.len() implies 0 <= #[trigger] idx[m] < rd.len() by {
                assert(idx[m] < last);
            }
            assert forall|i: int| 0 <= i < rd.len() && f(#[trigger] rd[i]) implies exists|m: int| 0 <= m < idx.len() && #[trigger] idx[m] == i by {
                assert(rd[i] == rows[i]);
            }
            lemma_keep_sub(rd, idx, f);
            let subd = idx.map_values(|i: int| rd[i]);
            assert(subd =~= sub) by {
                assert forall|m: int| 0 <= m < subd.len() implies subd[m] == sub[m] by {
                    assert(idx[m] < last);
                    assert(rd[idx[m]] == rows[idx[m]]);
                }
            }
            assert(!f(rows.last()));
        }
    }
}

/// The aggregate's value over the rows the scan keeps for the tuple's outer row (`None`: not computed here).
fn ix_aggregate<'a, 'b, 'c>(sc: &IxScan<'c>, agg: &'c EAgg, env: &Env<'a, 'b>, tup: &Vec<u32>, Ghost(db): Ghost<Database>)
    -> (r: Option<SVal<'c>>)
    requires
        env_ok(env, db),
        tuple_ok(db, env.inputs@, tup@),
        scan_wf(db, *sc),
        scan_row_ok(*sc, env_row(db, env, tup@)),
    ensures
        r matches Some(v) ==> agg_value(view_agg(*agg), ix_args(db, *sc, view_agg(*agg), env_row(db, env, tup@)))
            == Ok::<Val, SqlError>(v@) && sval_ok(v),
{
    let ghost row = env_row(db, env, tup@);
    let ghost t = sc.t as int;
    let ghost rows = db.tables[t];
    let ghost c2 = svals_view(sc.ctx2@);
    let ghost ag = view_agg(*agg);
    let ghost f = scan_match(db, *sc, row);
    let hi = sc.ctx2.len();
    let x = match read_col(env, tup, sc.opos, Ghost(db)) {
        Some(SVal::Int(x)) => x,
        _ => { return None; },
    };
    let ghost kc = sc.kpos - hi;
    let (b, e) = kix_range(&sc.kix, x, Ghost(rows), Ghost(kc));
    let ienv = Env { ctx: &sc.ctx2, tabs: env.tabs, inputs: &sc.inputs, posmap: &sc.posmap };
    let mut itup: Vec<u32> = vec![0u32];
    let mut c: i64 = 0;
    let mut s: i128 = 0;
    let mut scl: u32 = 0;
    let mut ext: SVal<'c> = SVal::Null;
    let ghost mut vs: Seq<Val> = Seq::empty();
    proof {
        assert(keep(bseq(rows, sc.kix, b as int, 0), f) =~= Seq::<Row>::empty());
        assert(args_of_rows(db, c2, ag, Seq::<Row>::empty()) =~= Seq::<Val>::empty());
        assert(crate::spec::relation::num_sum(Seq::<Val>::empty()) == (0int, 0nat));
    }
    let mut p = b;
    while p < e
        invariant
            env_ok(env, db),
            tuple_ok(db, env.inputs@, tup@),
            scan_wf(db, *sc),
            scan_row_ok(*sc, row),
            row == env_row(db, env, tup@),
            t == sc.t as int,
            rows == db.tables[t],
            c2 == svals_view(sc.ctx2@),
            ag == view_agg(*agg),
            f == scan_match(db, *sc, row),
            kc == sc.kpos - hi,
            hi == sc.ctx2@.len(),
            row[sc.opos as int] == Val::Int(x as int),
            tables_ok(ienv.tabs, db),
            ienv.ctx@ == sc.ctx2@,
            ienv.inputs@ == sc.inputs@,
            ienv.posmap@ == sc.posmap@,
            kix_facts(sc.kix, rows, kc, x as int),
            (b as int, e as int) == kbounds(sc.kix, x as int),
            itup@.len() == 1,
            b <= p <= e,
            vs == args_of_rows(db, c2, ag, keep(bseq(rows, sc.kix, b as int, p - b), f)),
            crate::agent::aggregation::general_group_by::cell_rel(ag, c as int, s as int, ext@, scl as int, vs),
            c >= 0,
            sval_ok(ext),
        decreases e - p,
    {
        let rid = kix_row_exec(&sc.kix, p);
        proof {
            assert(0 <= kix_row(sc.kix, p as int) < rows.len() && rows[kix_row(sc.kix, p as int)][kc] == Val::Int(x as int));
            assert(bseq(rows, sc.kix, b as int, p + 1 - b) =~= bseq(rows, sc.kix, b as int, p - b).push(rows[rid as int]));
            crate::link::join::lemma_keep_push(bseq(rows, sc.kix, b as int, p - b), rows[rid as int], f);
        }
        match row_matches(sc, env, tup, &ienv, &mut itup, rid, Ghost(db)) {
            Some(true) => {
                proof {
                    lemma_inner_env(db, *sc, &ienv, rid as u32);
                }
                let v = match ix_agg_arg(agg, &ienv, &itup, Ghost(db)) {
                    Some(v) => v,
                    None => { return None; },
                };
                let (c2n, s2, sc2, x2) = match agg_step(agg, c, s, scl, ext, v, Ghost(vs)) {
                    Some(st) => st,
                    None => { return None; },
                };
                proof {
                    let k0 = keep(bseq(rows, sc.kix, b as int, p - b), f);
                    assert(f(rows[rid as int]));
                    assert(agg_arg(db, c2 + rows[rid as int], ag) == Ok::<Val, SqlError>(v@));
                    assert(args_of_rows(db, c2, ag, k0.push(rows[rid as int])) =~= args_of_rows(db, c2, ag, k0).push(v@));
                    vs = vs.push(v@);
                }
                c = c2n;
                s = s2;
                scl = sc2;
                ext = x2;
            },
            Some(false) => {},
            None => { return None; },
        }
        p = p + 1;
    }
    proof {
        let idx = bids(sc.kix, b as int, e - b);
        assert forall|m: int| 0 <= m < idx.len() implies 0 <= #[trigger] idx[m] < rows.len() by {
            assert(0 <= kix_row(sc.kix, b + m) < rows.len());
        }
        assert forall|m1: int, m2: int| 0 <= m1 < m2 < idx.len() implies #[trigger] idx[m1] < #[trigger] idx[m2] by {
            assert(kix_row(sc.kix, b + m1) < kix_row(sc.kix, b + m2));
        }
        assert forall|i: int| 0 <= i < rows.len() && f(#[trigger] rows[i]) implies exists|m: int| 0 <= m < idx.len() && #[trigger] idx[m] == i by {
            assert(rows[i][kc] == Val::Int(x as int));
            let p2 = choose|p2: int| b <= p2 < e && #[trigger] kix_row(sc.kix, p2) == i;
            assert(idx[p2 - b] == i);
        }
        lemma_keep_sub(rows, idx, f);
        assert(idx.map_values(|i: int| rows[i]) =~= bseq(rows, sc.kix, b as int, e - b));
        assert(vs == ix_args(db, *sc, ag, row));
    }
    agg_final(agg, c, s, scl, ext, Ghost(vs))
}

// ------------------------------------------------------------------- totality of the lazy aggregate

/// Every argument value of the aggregate is bounded enough that its value never errs: its class `rc` and whether
/// it is a small numeric (`numb`, see `num_small`).
pub open spec fn agg_res_spec(a: Agg, ac: VClass) -> Option<(VClass, bool)> {
    let any = VClass { kind: VKind::NumAny, nullable: true };
    match a {
        Agg::CountStar => Some((VClass { kind: VKind::Int { mag: 0x7fff_ffff_ffff_ffff }, nullable: false }, false)),
        Agg::Count(_) => Some((VClass { kind: VKind::Int { mag: 0x7fff_ffff_ffff_ffff }, nullable: false }, false)),
        Agg::Sum { kind, arg } => match (kind, ac.kind) {
            (NumKind::Int4, VKind::Int { mag }) =>
                if mag <= 0x8000_0000 { Some((VClass { kind: VKind::Int { mag: 0x7fff_ffff_ffff_ffff }, nullable: true }, false)) } else { None },
            (NumKind::Int8, VKind::Int { mag }) => if mag <= 0x8000_0000_0000_0000 { Some((any, true)) } else { None },
            (NumKind::Numeric, VKind::Num { scale, digits: Some(d) }) => if d <= 27 { Some((any, true)) } else { None },
            _ => None,
        },
        Agg::Avg { kind, arg } => match (kind, ac.kind) {
            (NumKind::Int4, VKind::Int { mag }) => if mag <= 0x8000_0000_0000_0000 { Some((any, true)) } else { None },
            (NumKind::Int8, VKind::Int { mag }) => if mag <= 0x8000_0000_0000_0000 { Some((any, true)) } else { None },
            (NumKind::Numeric, VKind::Num { scale, digits: Some(d) }) => if d <= 27 && scale <= 1000 { Some((any, true)) } else { None },
            _ => None,
        },
        Agg::Min(_) => minmax_res(ac),
        Agg::Max(_) => minmax_res(ac),
        Agg::DistinctAgg(_) => None,
    }
}

pub open spec fn minmax_res(ac: VClass) -> Option<(VClass, bool)> {
    if ac.kind is Bool {
        None
    } else {
        Some((VClass { kind: ac.kind, nullable: true }, match ac.kind {
            VKind::Num { scale, digits: Some(d) } => d <= 39,
            _ => false,
        }))
    }
}

/// NULL, or a numeric whose coefficient is below `10^(39 + scale)` (absolute value below `10^39`).
pub open spec fn num_small(v: Val) -> bool {
    v is Null || (v matches Val::Num { coeff, scale } && abs(coeff) < pow10(39 + scale))
}

pub fn agg_res_exec(a: &EAgg, ac: VClass) -> (r: Option<(VClass, bool)>)
    ensures r == agg_res_spec(view_agg(*a), ac),
{
    let any = VClass { kind: VKind::NumAny, nullable: true };
    match a {
        EAgg::CountStar => Some((VClass { kind: VKind::Int { mag: 0x7fff_ffff_ffff_ffff }, nullable: false }, false)),
        EAgg::Count(_) => Some((VClass { kind: VKind::Int { mag: 0x7fff_ffff_ffff_ffff }, nullable: false }, false)),
        EAgg::Sum { kind, .. } => match (kind, ac.kind) {
            (NumKind::Int4, VKind::Int { mag }) =>
                if mag <= 0x8000_0000 { Some((VClass { kind: VKind::Int { mag: 0x7fff_ffff_ffff_ffff }, nullable: true }, false)) } else { None },
            (NumKind::Int8, VKind::Int { mag }) => if mag <= 0x8000_0000_0000_0000 { Some((any, true)) } else { None },
            (NumKind::Numeric, VKind::Num { scale, digits: Some(d) }) => if d <= 27 { Some((any, true)) } else { None },
            _ => None,
        },
        EAgg::Avg { kind, .. } => match (kind, ac.kind) {
            (NumKind::Int4, VKind::Int { mag }) => if mag <= 0x8000_0000_0000_0000 { Some((any, true)) } else { None },
            (NumKind::Int8, VKind::Int { mag }) => if mag <= 0x8000_0000_0000_0000 { Some((any, true)) } else { None },
            (NumKind::Numeric, VKind::Num { scale, digits: Some(d) }) => if d <= 27 && scale <= 1000 { Some((any, true)) } else { None },
            _ => None,
        },
        EAgg::Min(_) => minmax_res_exec(ac),
        EAgg::Max(_) => minmax_res_exec(ac),
        EAgg::DistinctAgg(_) => None,
    }
}

fn minmax_res_exec(ac: VClass) -> (r: Option<(VClass, bool)>)
    ensures r == minmax_res(ac),
{
    match ac.kind {
        VKind::Bool => None,
        VKind::Num { scale, digits: Some(d) } => Some((VClass { kind: ac.kind, nullable: true }, d <= 39)),
        _ => Some((VClass { kind: ac.kind, nullable: true }, false)),
    }
}

proof fn lemma_count_le(vs: Seq<Val>)
    ensures crate::spec::relation::count_non_null(vs) <= vs.len(),
    decreases vs.len(),
{
    if vs.len() > 0 {
        lemma_count_le(vs.drop_last());
    }
}

proof fn lemma_vals_in_drop(vs: Seq<Val>, c: VClass)
    requires crate::engine_link::classes_values::vals_in(vs, c), vs.len() > 0,
    ensures crate::engine_link::classes_values::vals_in(vs.drop_last(), c), in_class(vs.last(), c),
{
    assert forall|i: int| 0 <= i < vs.drop_last().len() implies in_class(#[trigger] vs.drop_last()[i], c) by {
        assert(vs.drop_last()[i] == vs[i]);
    }
    assert(in_class(vs[vs.len() - 1], c));
}

proof fn lemma_int_mass_le(vs: Seq<Val>, c: VClass, m: int)
    requires
        crate::engine_link::classes_values::vals_in(vs, c),
        c.kind matches VKind::Int { mag } && mag == m,
    ensures
        crate::exec::relational::domain::int_mass(vs) <= vs.len() * m,
    decreases vs.len(),
{
    if vs.len() > 0 {
        let d = vs.drop_last();
        lemma_vals_in_drop(vs, c);
        lemma_int_mass_le(d, c, m);
        let im = crate::exec::relational::domain::int_mass(vs);
        assert(im <= d.len() * m + m);
        assert(d.len() * m + m == vs.len() * m) by (nonlinear_arith) requires vs.len() == d.len() + 1;
    }
}

proof fn lemma_num_mass_le(vs: Seq<Val>, c: VClass, s: nat, d: nat)
    requires
        crate::engine_link::classes_values::vals_in(vs, c),
        c.kind matches VKind::Num { scale, digits: Some(dd) } && scale == s && dd == d,
    ensures
        crate::exec::relational::domain::num_mass_at(vs, s) <= vs.len() * pow10(d),
    decreases vs.len(),
{
    if vs.len() > 0 {
        let dv = vs.drop_last();
        lemma_vals_in_drop(vs, c);
        lemma_num_mass_le(dv, c, s, d);
        assert(pow10(0) == 1);
        let nm = crate::exec::relational::domain::num_mass_at(vs, s);
        assert(nm <= dv.len() * pow10(d) + pow10(d)) by {
            match vs.last() {
                Val::Num { coeff, scale } => {
                    assert(scale == s);
                    assert(abs(coeff) * pow10((s - scale) as nat) == abs(coeff));
                },
                _ => { lemma_pow10_positive(d); },
            }
        }
        assert(dv.len() * pow10(d) + pow10(d) == vs.len() * pow10(d)) by (nonlinear_arith) requires vs.len() == dv.len() + 1;
    }
}

proof fn lemma_pow10_facts()
    ensures
        pow10(27) == 1_000_000_000_000_000_000_000_000_000int,
        pow10(37) == 10_000_000_000_000_000_000_000_000_000_000_000_000int,
        pow10(39) == 1_000_000_000_000_000_000_000_000_000_000_000_000_000int,
{
    assert(pow10(27) == 1_000_000_000_000_000_000_000_000_000int) by (compute);
    assert(pow10(37) == 10_000_000_000_000_000_000_000_000_000_000_000_000int) by (compute);
    assert(pow10(39) == 1_000_000_000_000_000_000_000_000_000_000_000_000_000int) by (compute);
}

proof fn lemma_small_num(c: int, s: nat)
    requires abs(c) < pow10(39),
    ensures
        abs(c) < pow10(39 + s),
        num_in_range(c, s),
{
    lemma_pow10_monotone(39, 39 + s);
    lemma_pow10_monotone(39, numeric_int_digits_max() + s);
    crate::spec::numeric::lemma_decimal_digits_bound(abs(c), numeric_int_digits_max() + s);
}

proof fn lemma_avg_div(c1: int, s1: nat, n: int)
    requires
        n >= 1,
        s1 <= 1000,
        abs(c1) < pow10(37),
    ensures
        crate::spec::fns::div::num_div(c1, s1, n, 0) matches Ok(v) && v is Num && num_small(v),
{
    let r = crate::spec::fns::div::div_scale(c1, s1, n, 0);
    crate::bridge::fns::div::lemma_div_scale_range(c1, s1, n, 0);
    assert(s1 <= r <= 1000);
    let k = (r - s1) as nat;
    crate::bridge::fns::div::lemma_num_div_coeff_scaled(c1, s1, n, 0);
    let m1 = abs(c1);
    lemma_pow10_positive(k);
    let big = m1 * pow10(k);
    assert(big >= 0) by (nonlinear_arith) requires big == m1 * pow10(k), m1 >= 0, pow10(k) >= 1;
    assert(abs(n) == n);
    let q = crate::spec::fns::div::div_round(big, n);
    crate::bridge::fns::div::lemma_div_round_bounds(big, n);
    assert(q <= big) by (nonlinear_arith) requires 2 * n * q <= 2 * big + n, n >= 1, big >= 0, q >= 0;
    let coeff = crate::spec::fns::div::num_div_coeff(c1, s1, n, 0);
    assert(coeff == sign(c1) * sign(n) * q);
    assert(abs(coeff) <= q) by {
        assert(sign(n) == 1);
        let sc1 = sign(c1);
        let sn = sign(n);
        assert(coeff == sc1 * sn * q);
        if c1 > 0 {
            assert(sc1 == 1);
            assert(coeff == q) by (nonlinear_arith) requires coeff == sc1 * sn * q, sc1 == 1, sn == 1;
        } else if c1 == 0 {
            assert(sc1 == 0);
            assert(coeff == 0) by (nonlinear_arith) requires coeff == sc1 * sn * q, sc1 == 0;
        } else {
            assert(sc1 == -1);
            assert(coeff == -q) by (nonlinear_arith) requires coeff == sc1 * sn * q, sc1 == -1, sn == 1;
        }
    }
    crate::bridge::order::lemma_pow10_add(37, k);
    assert(big < pow10(37) * pow10(k)) by (nonlinear_arith) requires big == m1 * pow10(k), m1 < pow10(37), pow10(k) >= 1, m1 >= 0;
    assert(37 + k <= 39 + r);
    lemma_pow10_monotone(37 + k, 39 + r);
    assert(abs(coeff) < pow10(39 + r));
    lemma_pow10_monotone(39 + r, numeric_int_digits_max() + r);
    crate::spec::numeric::lemma_decimal_digits_bound(abs(coeff), numeric_int_digits_max() + r);
}

proof fn lemma_sum_total(a: Agg, vs: Seq<Val>, ac: VClass)
    requires
        a is Sum || a is Avg,
        crate::engine_link::classes_values::vals_in(vs, ac),
        vs.len() < 0x1_0000_0000,
        agg_res_spec(a, ac) is Some,
    ensures
        agg_value(a, vs) matches Ok(v) && in_class(v, agg_res_spec(a, ac)->Some_0.0)
            && (agg_res_spec(a, ac)->Some_0.1 ==> num_small(v)),
{
    lemma_pow10_facts();
    let (kind, is_avg) = match a { Agg::Sum { kind, arg } => (kind, false), Agg::Avg { kind, arg } => (kind, true), _ => (NumKind::Int4, false) };
    crate::engine_link::classes_values::lemma_all_of_kind(kind, vs, ac);
    let n = count_non_null(vs);
    lemma_count_le(vs);
    if n > 0 {
        match ac.kind {
            VKind::Int { mag } => {
                lemma_int_mass_le(vs, ac, mag as int);
                crate::link::capacity::lemma_int_sum_bound(vs);
                let x = int_sum(vs);
                assert(abs(x) <= vs.len() * mag);
                if kind is Int4 && !is_avg {
                    assert(vs.len() * mag <= 0xffff_ffff * 0x8000_0000) by (nonlinear_arith)
                        requires vs.len() <= 0xffff_ffff, mag <= 0x8000_0000, mag >= 0;
                    assert(int_in_range(IntKind::Int8, x));
                } else {
                    assert(vs.len() * mag <= 0xffff_ffff * 0x8000_0000_0000_0000) by (nonlinear_arith)
                        requires vs.len() <= 0xffff_ffff, mag <= 0x8000_0000_0000_0000, mag >= 0;
                    assert(abs(x) < pow10(37));
                    if is_avg {
                        assert(crate::spec::aggs::avg::avg_sum(kind, vs) == (x, 0nat));
                        lemma_avg_div(x, 0, n as int);
                    } else {
                        lemma_small_num(x, 0);
                    }
                }
            },
            VKind::Num { scale, digits } => {
                let d = digits->Some_0;
                lemma_num_mass_le(vs, ac, scale as nat, d as nat);
                crate::engine_link::classes_values::lemma_num_sum_scale(vs, ac, scale);
                crate::link::capacity::lemma_num_sum_bound(vs);
                let sm = num_sum(vs);
                assert(sm.1 == scale as nat);
                assert(crate::exec::relational::domain::num_max_scale(vs) == scale as nat);
                lemma_pow10_monotone(d as nat, 27);
                lemma_pow10_positive(d as nat);
                assert(vs.len() * pow10(d as nat) <= 0xffff_ffff * pow10(27)) by (nonlinear_arith)
                    requires vs.len() <= 0xffff_ffff, pow10(d as nat) <= pow10(27), pow10(d as nat) >= 0;
                assert(abs(sm.0) < pow10(37));
                lemma_small_num(sm.0, sm.1);
                if is_avg {
                    assert(crate::spec::aggs::avg::avg_sum(kind, vs) == sm);
                    lemma_avg_div(sm.0, sm.1, n as int);
                }
            },
            _ => {},
        }
    }
}

pub proof fn lemma_agg_total(a: Agg, vs: Seq<Val>, ac: VClass)
    requires
        crate::engine_link::classes_values::vals_in(vs, ac),
        vs.len() < 0x1_0000_0000,
        agg_res_spec(a, ac) is Some,
    ensures
        agg_value(a, vs) matches Ok(v) && in_class(v, agg_res_spec(a, ac)->Some_0.0)
            && (agg_res_spec(a, ac)->Some_0.1 ==> num_small(v)),
{
    lemma_count_le(vs);
    lemma_pow10_facts();
    match a {
        Agg::CountStar => {},
        Agg::Count(_) => {},
        Agg::Sum { .. } => lemma_sum_total(a, vs, ac),
        Agg::Avg { .. } => lemma_sum_total(a, vs, ac),
        Agg::Min(_) => {
            crate::engine_link::classes_values::lemma_extremum_class(false, vs, ac);
            lemma_minmax_small(crate::spec::aggs::minmax::extremum(false, vs)->Ok_0, ac);
        },
        Agg::Max(_) => {
            crate::engine_link::classes_values::lemma_extremum_class(true, vs, ac);
            lemma_minmax_small(crate::spec::aggs::minmax::extremum(true, vs)->Ok_0, ac);
        },
        Agg::DistinctAgg(_) => {},
    }
}

proof fn lemma_minmax_small(v: Val, ac: VClass)
    requires
        in_class(v, VClass { kind: ac.kind, nullable: true }),
        minmax_res(ac) is Some,
    ensures
        minmax_res(ac)->Some_0.1 ==> num_small(v),
{
    if minmax_res(ac)->Some_0.1 {
        match (v, ac.kind) {
            (Val::Num { coeff, scale }, VKind::Num { scale: s, digits: Some(d) }) => {
                lemma_pow10_monotone(d as nat, 39 + scale);
            },
            _ => {},
        }
    }
}

proof fn lemma_abs_mul(x: int, y: int)
    ensures abs(x * y) == abs(x) * abs(y), abs(y * x) == abs(x) * abs(y),
{
    assert(x * y == y * x) by (nonlinear_arith);
    if x >= 0 && y >= 0 {
        assert(x * y >= 0) by (nonlinear_arith) requires x >= 0, y >= 0;
    } else if x >= 0 && y < 0 {
        assert(x * y <= 0) by (nonlinear_arith) requires x >= 0, y < 0;
        assert(-(x * y) == x * (-y)) by (nonlinear_arith);
    } else if x < 0 && y >= 0 {
        assert(x * y <= 0) by (nonlinear_arith) requires x < 0, y >= 0;
        assert(-(x * y) == (-x) * y) by (nonlinear_arith);
    } else {
        assert(x * y > 0) by (nonlinear_arith) requires x < 0, y < 0;
        assert(x * y == (-x) * (-y)) by (nonlinear_arith);
    }
}

pub proof fn lemma_mul_total(c0: i128, s0: u32, left: bool, v: Val)
    requires
        num_small(v),
    ensures
        mul_scalar(Some((c0, s0, left)), v) matches Ok(w) && in_class(w, VClass { kind: VKind::NumAny, nullable: true }),
{
    match v {
        Val::Num { coeff, scale } => {
            lemma_pow10_facts();
            let a0 = abs(c0 as int);
            let a1 = abs(coeff);
            assert(a0 < pow10(39));
            let pr = if left { (c0 as int) * coeff } else { coeff * (c0 as int) };
            lemma_abs_mul(c0 as int, coeff);
            assert(abs(pr) == a0 * a1);
            crate::bridge::order::lemma_pow10_add(39, 39 + scale);
            lemma_pow10_positive(39 + scale);
            assert(a0 * a1 < pow10(39) * pow10(39 + scale)) by (nonlinear_arith)
                requires 0 <= a0 < pow10(39), 0 <= a1 < pow10(39 + scale);
            let sc = if left { s0 as nat + scale } else { scale + s0 as nat };
            lemma_pow10_monotone(39 + (39 + scale), numeric_int_digits_max() + sc);
            crate::spec::numeric::lemma_decimal_digits_bound(abs(pr), numeric_int_digits_max() + sc);
        },
        _ => {},
    }
}

/// The scalar's shape: the subquery's SELECT expression is absent, the aggregate column, or its product with a
/// numeric literal.
pub open spec fn mul_shape(pe: Option<Expr>, hi: nat, mul: Option<(i128, u32, bool)>) -> bool {
    match mul {
        None => pe is None || pe == Some(Expr::Col(hi)),
        Some((c0, s0, left)) => {
            let k = Expr::Lit(Literal::Num { coeff: c0 as int, scale: s0 as nat });
            &&& s0 <= 16383
            &&& pe == Some(if left {
                    Expr::Arith { op: ArithOp::Mul, kind: NumKind::Numeric, a: Box::new(k), b: Box::new(Expr::Col(hi)) }
                } else {
                    Expr::Arith { op: ArithOp::Mul, kind: NumKind::Numeric, a: Box::new(Expr::Col(hi)), b: Box::new(k) }
                })
        },
    }
}

pub proof fn lemma_mul_shape(db: Database, pe: Option<Expr>, hi: nat, mul: Option<(i128, u32, bool)>, v: Val)
    requires mul_shape(pe, hi, mul),
    ensures agg_scalar(db, pe, hi, seq![v]) == mul_scalar(mul, v),
{
    let env = crate::spec::relation::null_row(hi) + seq![v];
    assert(env.len() == hi + 1);
    assert(env[hi as int] == v);
    assert(eval_expr(db, env, Expr::Col(hi)) == Ok::<Val, SqlError>(v));
    match mul {
        None => {
            if pe is None {
                assert(seq![v][0] == v);
            }
        },
        Some((c0, s0, left)) => {
            lemma_num_in_range_small(c0 as int, s0 as nat);
            let l = Literal::Num { coeff: c0 as int, scale: s0 as nat };
            let kv = Val::Num { coeff: c0 as int, scale: s0 as nat };
            assert(s0 as nat <= crate::spec::limits::numeric_dscale_max());
            assert(lit_val(l) == Ok::<Val, SqlError>(kv));
            assert(eval_expr(db, env, Expr::Lit(l)) == Ok::<Val, SqlError>(kv));
            if left {
                let x = Expr::Arith { op: ArithOp::Mul, kind: NumKind::Numeric, a: Box::new(Expr::Lit(l)), b: Box::new(Expr::Col(hi)) };
                assert(eval_expr(db, env, x) == arith(ArithOp::Mul, NumKind::Numeric, kv, v));
            } else {
                let x = Expr::Arith { op: ArithOp::Mul, kind: NumKind::Numeric, a: Box::new(Expr::Col(hi)), b: Box::new(Expr::Lit(l)) };
                assert(eval_expr(db, env, x) == arith(ArithOp::Mul, NumKind::Numeric, v, kv));
            }
        },
    }
}

pub fn mul_of<'a>(pe: Option<&'a EExpr>, hi: usize) -> (r: Option<Option<(i128, u32, bool)>>)
    ensures r matches Some(m) ==> mul_shape(opt_view(pe), hi as nat, m),
{
    match pe {
        None => Some(None),
        Some(e) => match e {
            EExpr::Col(k) => {
                proof { assert(view_expr(*e) == Expr::Col(*k as nat)); }
                if *k == hi { Some(None) } else { None }
            },
            EExpr::Arith { op: ArithOp::Mul, kind: NumKind::Numeric, a, b } => {
                proof {
                    assert(view_expr(*e) == Expr::Arith { op: ArithOp::Mul, kind: NumKind::Numeric, a: Box::new(view_expr(**a)),
                        b: Box::new(view_expr(**b)) });
                }
                match (&**a, &**b) {
                    (EExpr::Lit(ELiteral::Num { coeff, scale }), EExpr::Col(k)) => {
                        proof {
                            assert(view_expr(**a) == Expr::Lit(Literal::Num { coeff: *coeff as int, scale: *scale as nat }));
                            assert(view_expr(**b) == Expr::Col(*k as nat));
                        }
                        if *k == hi && *scale <= 16383 { Some(Some((*coeff, *scale, true))) } else { None }
                    },
                    (EExpr::Col(k), EExpr::Lit(ELiteral::Num { coeff, scale })) => {
                        proof {
                            assert(view_expr(**b) == Expr::Lit(Literal::Num { coeff: *coeff as int, scale: *scale as nat }));
                            assert(view_expr(**a) == Expr::Col(*k as nat));
                        }
                        if *k == hi && *scale <= 16383 { Some(Some((*coeff, *scale, false))) } else { None }
                    },
                    _ => None,
                }
            },
            _ => None,
        },
    }
}

// ------------------------------------------------------------------- the lazy aggregate on one tuple

proof fn lemma_ix_agg_args<'a, 'b>(db: Database, env: &Env<'a, 'b>, tup: Seq<u32>, cls: Seq<VClass>, p: Pred, sc: IxScan<'a>,
    rmap: Seq<int>, slot: Seq<int>, e: int, rsmap: Seq<int>, qi_cols: Seq<VClass>, ag: Agg, ac: VClass)
    requires
        scan_facts(db, env, cls, p, sc, rmap, slot, e, rsmap, qi_cols),
        full_tuple(db, env.inputs@, tup),
        crate::engine_link::locality::agg_reads(ag, outer_reads(env)),
        crate::engine_link::classes::agg_arg_info(db.schema, cls + qi_cols, ag) matches Some(ai) && ai.errs is Never && ai.cls == ac,
    ensures ({
        let row = env_row(db, env, tup);
        let t = db.tables[sc.t as int];
        let kept = keep(t, scan_match(db, sc, row));
        let vs = ix_args(db, sc, ag, row);
        &&& scan_row_ok(sc, row)
        &&& crate::engine_link::classes_values::vals_in(vs, ac)
        &&& vs.len() == kept.len()
        &&& kept.len() <= t.len()
        &&& eval_query(db, row, Query::Filter { pred: p, input: Box::new(Query::Table(sc.t as nat)) }) == Ok::<Relation, SqlError>(kept)
        &&& collect(crate::exec::relational::domain::agg_args_results(db, row, kept, seq![ag]))
                == Ok::<Seq<Row>, SqlError>(vs.map_values(|v: Val| seq![v]))
    }),
{
    let row = env_row(db, env, tup);
    let t = db.tables[sc.t as int];
    let c2 = svals_view(sc.ctx2@);
    let rd = outer_reads(env);
    lemma_scan_rows(db, env, tup, cls, p, sc, rmap, slot, e, rsmap, qi_cols);
    let f = scan_match(db, sc, row);
    let kept = keep(t, f);
    crate::link::join::lemma_keep_members(t, f);
    assert(crate::spec::typing::db_wf(db)) by { assert(tables_ok(env.tabs, db)); }
    assert forall|j: int| 0 <= j < kept.len() implies t.contains(#[trigger] kept[j]) by {}
    lemma_args_kept(db, row, c2, cls, qi_cols, ag, ac, t, kept, rd);
}

pub proof fn lemma_args_kept(db: Database, row: Row, c2: Row, cls: Seq<VClass>, qi_cols: Seq<VClass>, ag: Agg, ac: VClass,
    t: Seq<Row>, kept: Seq<Row>, rd: Reads)
    requires
        crate::spec::typing::db_wf(db),
        row_in(row, cls),
        crate::engine_link::classes::rows_in(t, qi_cols),
        forall|j: int| 0 <= j < kept.len() ==> t.contains(#[trigger] kept[j]),
        env_agree(row, c2, rd),
        db_agree(db, db, rd),
        crate::engine_link::locality::agg_reads(ag, rd),
        crate::engine_link::classes::agg_arg_info(db.schema, cls + qi_cols, ag) matches Some(ai) && ai.errs is Never && ai.cls == ac,
    ensures
        crate::engine_link::classes_values::vals_in(args_of_rows(db, c2, ag, kept), ac),
        collect(crate::exec::relational::domain::agg_args_results(db, row, kept, seq![ag]))
            == Ok::<Seq<Row>, SqlError>(args_of_rows(db, c2, ag, kept).map_values(|v: Val| seq![v])),
{
    let vs = args_of_rows(db, c2, ag, kept);
    let rs = crate::exec::relational::domain::agg_args_results(db, row, kept, seq![ag]);
    let want = vs.map_values(|v: Val| seq![v]);
    assert forall|j: int| 0 <= j < kept.len() implies in_class(#[trigger] vs[j], ac) && rs[j] == Ok::<Row, SqlError>(want[j]) by {
        let r = kept[j];
        assert(t.contains(r));
        let i = choose|i: int| 0 <= i < t.len() && t[i] == r;
        assert(row_in(t[i], qi_cols));
        lemma_ix_agg_arg_one(db, row, c2, cls, qi_cols, ag, ac, r, rd);
        assert(vs[j] == agg_arg(db, c2 + r, ag)->Ok_0);
        assert(rs[j] == agg_args(db, row + r, seq![ag]));
    }
    assert forall|j: int| 0 <= j < rs.len() implies #[trigger] rs[j] == Ok::<Row, SqlError>(want[j]) by {
        assert(in_class(vs[j], ac));
    }
    crate::bridge::collect::lemma_collect_all(rs, want);
}

pub proof fn lemma_ix_agg_arg_one(db: Database, row: Row, c2: Row, cls: Seq<VClass>, qi_cols: Seq<VClass>, ag: Agg, ac: VClass,
    r: Row, rd: Reads)
    requires
        crate::spec::typing::db_wf(db),
        row_in(row, cls),
        row_in(r, qi_cols),
        env_agree(row, c2, rd),
        db_agree(db, db, rd),
        crate::engine_link::locality::agg_reads(ag, rd),
        crate::engine_link::classes::agg_arg_info(db.schema, cls + qi_cols, ag) matches Some(ai) && ai.errs is Never && ai.cls == ac,
    ensures
        agg_arg(db, c2 + r, ag) is Ok,
        in_class(agg_arg(db, c2 + r, ag)->Ok_0, ac),
        agg_args(db, row + r, seq![ag]) == Ok::<Row, SqlError>(seq![agg_arg(db, c2 + r, ag)->Ok_0]),
{
    crate::engine_link::classes_values::lemma_row_in_concat(row, cls, r, qi_cols);
    crate::engine_link::locality::lemma_env_agree_push(row, c2, r, rd);
    crate::engine_link::classes_sound::lemma_agg_arg_sound(db, row + r, cls + qi_cols, ag);
    crate::engine_link::locality::lemma_agg_local(db, db, row + r, c2 + r, ag, rd);
    let w = agg_arg(db, c2 + r, ag)->Ok_0;
    let ars = agg_arg_results(db, row + r, seq![ag]);
    lemma_agg_arg_results_index(db, row + r, seq![ag]);
    crate::bridge::collect::lemma_collect_all(ars, seq![w]);
}

pub proof fn lemma_agg_one(ag: Agg, vs: Seq<Val>, v: Val)
    requires agg_value(ag, vs) == Ok::<Val, SqlError>(v),
    ensures agg_row(seq![ag], vs.map_values(|x: Val| seq![x])) == Ok::<Row, SqlError>(seq![v]),
{
    let args = vs.map_values(|x: Val| seq![x]);
    assert(crate::spec::relation::column(args, 0) =~= vs);
    let rs = Seq::new(1, |j: int| agg_value(seq![ag][j], crate::spec::relation::column(args, j)));
    assert(rs[0] == Ok::<Val, SqlError>(v));
    crate::bridge::collect::lemma_collect_all(rs, seq![v]);
}

/// The static facts of a lazy aggregate plan (beyond the scan's): the aggregate reads no outer position and its
/// argument is total of class `ac` on (outer, inner) pairs; the value's bounds `(rc, numb)`; the scalar's shape; the
/// comparison's operand `a` is total and compares with the scalar's class.
pub open spec fn agg_plan_facts<'a, 'b>(db: Database, env: &Env<'a, 'b>, cls: Seq<VClass>, qi_cols: Seq<VClass>,
    sq: Query, p: Pred, la: IxAggPlan<'a>, pe: Option<Expr>, ac: VClass, op: CmpOp, a: EExpr, flip: bool) -> bool {
    let ag = view_agg(*la.agg);
    let hi = la.sc.ctx2@.len();
    let aq = Query::Aggregate { aggs: seq![ag], input: Box::new(Query::Filter { pred: p, input: Box::new(Query::Table(la.sc.t as nat)) }) };
    let rc = agg_res_spec(ag, ac)->Some_0.0;
    let numb = agg_res_spec(ag, ac)->Some_0.1;
    let scls = if la.mul is Some { VClass { kind: VKind::NumAny, nullable: true } } else { rc };
    &&& crate::engine_link::locality::agg_reads(ag, outer_reads(env))
    &&& crate::engine_link::classes::agg_arg_info(db.schema, cls + qi_cols, ag) matches Some(ai) && ai.errs is Never && ai.cls == ac
    &&& agg_res_spec(ag, ac) is Some
    &&& mul_shape(pe, hi, la.mul)
    &&& (la.mul is Some ==> numb && (rc.kind is NumAny || rc.kind is Num))
    &&& sq_shape(sq, aq, pe, hi)
    &&& expr_info(db.schema, cls, view_expr(a)) matches Some(info) && info.errs is Never
            && (if flip { comparable(scls.kind, info.cls.kind) } else { comparable(info.cls.kind, scls.kind) })
}

proof fn lemma_ix_agg_tuple<'a, 'b>(db: Database, env: &Env<'a, 'b>, tup: Seq<u32>, cls: Seq<VClass>, p: Pred,
    rmap: Seq<int>, slot: Seq<int>, e: int, rsmap: Seq<int>, qi_cols: Seq<VClass>, sq: Query, la: IxAggPlan<'a>,
    pe: Option<Expr>, ac: VClass, op: CmpOp, a: EExpr, flip: bool)
    requires
        scan_facts(db, env, cls, p, la.sc, rmap, slot, e, rsmap, qi_cols),
        agg_plan_facts(db, env, cls, qi_cols, sq, p, la, pe, ac, op, a, flip),
        full_tuple(db, env.inputs@, tup),
    ensures
        ixagg_ok(db, env_row(db, env, tup), cmp_view(op, view_expr(a), sq, flip), op, a, flip, la),
        eval_pred(db, env_row(db, env, tup), cmp_view(op, view_expr(a), sq, flip)) is Ok,
{
    let row = env_row(db, env, tup);
    let sc = la.sc;
    let ag = view_agg(*la.agg);
    let hi = sc.ctx2@.len();
    let t = db.tables[sc.t as int];
    let fq = Query::Filter { pred: p, input: Box::new(Query::Table(sc.t as nat)) };
    let aq = Query::Aggregate { aggs: seq![ag], input: Box::new(fq) };
    let (rc, numb) = agg_res_spec(ag, ac)->Some_0;
    let scls = if la.mul is Some { VClass { kind: VKind::NumAny, nullable: true } } else { rc };
    lemma_ix_agg_args(db, env, tup, cls, p, sc, rmap, slot, e, rsmap, qi_cols, ag, ac);
    lemma_scan_rows(db, env, tup, cls, p, sc, rmap, slot, e, rsmap, qi_cols);
    let kept = keep(t, scan_match(db, sc, row));
    let vs = ix_args(db, sc, ag, row);
    lemma_agg_total(ag, vs, ac);
    let v = agg_value(ag, vs)->Ok_0;
    lemma_agg_one(ag, vs, v);
    crate::engine_link::ops::lemma_eval_op(db, row, aq);
    assert(eval_query(db, row, aq) == Ok::<Relation, SqlError>(seq![seq![v]]));
    lemma_mul_shape(db, pe, hi, la.mul, v);
    match la.mul {
        Some((c0, s0, left)) => { lemma_mul_total(c0, s0, left, v); },
        None => {},
    }
    let s = mul_scalar(la.mul, v)->Ok_0;
    assert(in_class(s, scls));
    assert(agg_scalar(db, pe, row.len(), seq![v]) == Ok::<Val, SqlError>(s));
    lemma_scalar(db, row, sq, aq, pe, seq![v], s);
    assert(row_in(row, cls));
    let info = expr_info(db.schema, cls, view_expr(a))->Some_0;
    assert(crate::spec::typing::db_wf(db)) by { assert(tables_ok(env.tabs, db)); }
    lemma_expr_sound(db, row, cls, view_expr(a));
    let va = eval_expr(db, row, view_expr(a))->Ok_0;
    lemma_cmp_value(db, row, op, view_expr(a), sq, flip, va, s);
    if flip {
        lemma_comparable(op, s, scls, va, info.cls);
    } else {
        lemma_comparable(op, va, info.cls, s, scls);
    }
}

/// A comparison with a correlated scalar aggregate over one base table with a key index of the inner key column:
/// per tuple, the aggregate over the outer key's bucket (no precomputation).
fn plan_ix_agg<'a, 'b>(env: &Env<'a, 'b>, op: CmpOp, a: &'a EExpr, sq: &'a EQuery, flip: bool, cls: &Vec<VClass>,
    Ghost(db): Ghost<Database>, Ghost(pv): Ghost<Pred>) -> (r: SubEntry<'a>)
    requires
        env_ok(env, db),
        forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==> #[trigger] row_in(env_row(db, env, tup), cls@),
        pv == cmp_view(op, view_expr(*a), view_query(*sq), flip),
    ensures
        sub_entry_ok(db, env, pv, r),
        entry_total(db, env, pv, r),
{
    let c = env.ctx.len();
    let info = match total_info(cls, a) {
        Some(i) => i,
        None => { return SubEntry::Plain; },
    };
    let aq: &'a EQuery = match sq {
        EQuery::Project { input, .. } => &**input,
        _ => sq,
    };
    let (aggs, filt): (&'a Vec<EAgg>, &'a EQuery) = match aq {
        EQuery::Aggregate { aggs, input } => (aggs, &**input),
        _ => { return SubEntry::Plain; },
    };
    let (pred, tree): (&'a EPred, &'a EQuery) = match filt {
        EQuery::Filter { pred, input } => (pred, &**input),
        _ => { return SubEntry::Plain; },
    };
    if aggs.len() != 1 {
        return SubEntry::Plain;
    }
    let agg: &'a EAgg = &aggs[0];
    let (sc, w, Ghost(g)) = match plan_scan(env, pred, tree, cls, Ghost(db)) {
        Some(x) => x,
        None => { return SubEntry::Plain; },
    };
    let hi = sc.ctx2.len();
    proof {
        assert(null_ctx_ok(env, sc.ctx2@));
    }
    let pe: Option<&'a EExpr> = match sq {
        EQuery::Project { exprs, .. } => {
            if exprs.len() != 1 || !crate::agent::planning::column_references::expr_avoids(&exprs[0], 0, hi) {
                return SubEntry::Plain;
            }
            Some(&exprs[0])
        },
        _ => None,
    };
    if !crate::agent::planning::column_references::agg_avoids(agg, c, hi) {
        return SubEntry::Plain;
    }
    let sch = schema_exec();
    let qi = match crate::engine_link::classes_exec::query_info_exec(&sch, cls, tree) {
        Some(q) => q,
        None => { return SubEntry::Plain; },
    };
    let icls = crate::engine_link::classes_exec_ops::concat_classes(cls, &qi.cols);
    let ai = match crate::engine_link::classes_exec::agg_arg_info_exec(&sch, &icls, agg) {
        Some(x) => x,
        None => { return SubEntry::Plain; },
    };
    let never = match ai.errs {
        Errs::Never => true,
        _ => false,
    };
    if !never {
        return SubEntry::Plain;
    }
    let (rc, numb) = match agg_res_exec(agg, ai.cls) {
        Some(x) => x,
        None => { return SubEntry::Plain; },
    };
    let mul = match mul_of(pe, hi) {
        Some(m) => m,
        None => { return SubEntry::Plain; },
    };
    let scls = match mul {
        Some(_) => {
            let numk = match rc.kind {
                VKind::NumAny => true,
                VKind::Num { .. } => true,
                _ => false,
            };
            if !numb || !numk {
                return SubEntry::Plain;
            }
            VClass { kind: VKind::NumAny, nullable: true }
        },
        None => rc,
    };
    let okc = if flip { comparable_exec(scls.kind, info.cls.kind) } else { comparable_exec(info.cls.kind, scls.kind) };
    if !okc {
        return SubEntry::Plain;
    }
    let ghost tv = view_query(*tree);
    let ghost ag = view_agg(*agg);
    let ghost gaq = Query::Aggregate { aggs: seq![ag], input: Box::new(Query::Filter { pred: view_pred(*pred), input: Box::new(tv) }) };
    proof {
        assert(view_aggs(aggs@) =~= seq![ag]);
        assert(view_query(*filt) == Query::Filter { pred: view_pred(*pred), input: Box::new(tv) });
        assert(view_query(*aq) == gaq);
        match sq {
            EQuery::Project { exprs, input } => {
                assert(view_exprs(exprs@) =~= seq![view_expr(exprs@[0])]);
                assert(view_query(*sq) == Query::Project { exprs: view_exprs(exprs@), input: Box::new(view_query(*aq)) });
            },
            _ => { assert(aq == sq); },
        }
        assert(sq_shape(view_query(*sq), gaq, opt_view(pe), hi as nat));
        assert(qi.cols@ == g.4);
    }
    let la = IxAggPlan { sc, agg, mul };
    proof {
        assert(agg_plan_facts(db, env, cls@, g.4, view_query(*sq), view_pred(*pred), la, opt_view(pe), ai.cls, op, *a, flip));
        assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) implies
            #[trigger] ixagg_ok(db, env_row(db, env, tup), pv, op, *a, flip, la) by {
            lemma_ix_agg_tuple(db, env, tup, cls@, view_pred(*pred), g.0, g.1, g.2, g.3, g.4, view_query(*sq), la,
                opt_view(pe), ai.cls, op, *a, flip);
        }
        assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) implies
            #[trigger] eval_pred(db, env_row(db, env, tup), pv) is Ok by {
            lemma_ix_agg_tuple(db, env, tup, cls@, view_pred(*pred), g.0, g.1, g.2, g.3, g.4, view_query(*sq), la,
                opt_view(pe), ai.cls, op, *a, flip);
        }
    }
    SubEntry::IxAgg { op, e: a, flip, la, pre: None }
}

// ------------------------------------------------------------------------------------------- planning

/// The plan of one conjunct (`Plain` when no precomputed form applies).
fn plan_one<'a, 'b>(fuel: u64, env: &Env<'a, 'b>, workers: usize, dispatch: &mut Dispatch, p: &'a EPred, cls: &Vec<VClass>,
    leaves: &Vec<&'a EQuery>, Ghost(db): Ghost<Database>) -> (r: SubEntry<'a>)
    requires
        1 <= workers <= MAX_WORKERS,
        env_ok(env, db),
        forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==> #[trigger] row_in(env_row(db, env, tup), cls@),
        crate::agent::subqueries::derived_table_reuse::leaves_ok(db, env, leaves@),
    ensures
        sub_entry_ok(db, env, view_pred(*p), r),
        entry_total(db, env, view_pred(*p), r),
    decreases fuel, 3nat,
{
    let c = env.ctx.len();
    let ctx2 = null_ctx(env);
    let hi = ctx2.len();
    match p {
        EPred::Exists(q) => {
            if query_avoids(q, c, hi) {
                return plan_exists_once(fuel, env, workers, dispatch, q, false, &ctx2, Ghost(db), Ghost(view_pred(*p)));
            }
            match plan_ix_semi(env, q, false, cls, Ghost(db), Ghost(view_pred(*p))) {
                SubEntry::Plain => {},
                r => { return r; },
            }
            match plan_exists_corr(fuel, env, workers, dispatch, q, false, &ctx2, cls, Ghost(db), Ghost(view_pred(*p))) {
                SubEntry::Plain => plan_semi_corr(fuel, env, workers, dispatch, q, false, &ctx2, cls, Ghost(db), Ghost(view_pred(*p))),
                r => r,
            }
        },
        EPred::Not(inner) => match &**inner {
            EPred::Exists(q) => {
                proof { assert(view_pred(**inner) == Pred::Exists(Box::new(view_query(**q)))); }
                if query_avoids(q, c, hi) {
                    return plan_exists_once(fuel, env, workers, dispatch, q, true, &ctx2, Ghost(db), Ghost(view_pred(*p)));
                }
                match plan_ix_semi(env, q, true, cls, Ghost(db), Ghost(view_pred(*p))) {
                    SubEntry::Plain => {},
                    r => { return r; },
                }
                match plan_exists_corr(fuel, env, workers, dispatch, q, true, &ctx2, cls, Ghost(db), Ghost(view_pred(*p))) {
                    SubEntry::Plain => plan_semi_corr(fuel, env, workers, dispatch, q, true, &ctx2, cls, Ghost(db), Ghost(view_pred(*p))),
                    r => r,
                }
            },
            EPred::AnyCmp { op: CmpOp::Eq, e, q } => {
                proof { assert(view_pred(**inner) == Pred::AnyCmp { op: CmpOp::Eq, e: view_expr(*e), q: Box::new(view_query(**q)) }); }
                if query_avoids(q, c, hi) {
                    return plan_in_once(fuel, env, workers, dispatch, e, q, true, &ctx2, cls, Ghost(db), Ghost(view_pred(*p)));
                }
                SubEntry::Plain
            },
            _ => SubEntry::Plain,
        },
        EPred::AnyCmp { op: CmpOp::Eq, e, q } => {
            if query_avoids(q, c, hi) {
                return plan_in_once(fuel, env, workers, dispatch, e, q, false, &ctx2, cls, Ghost(db), Ghost(view_pred(*p)));
            }
            SubEntry::Plain
        },
        EPred::Cmp { op, a, b } => {
            match b {
                EExpr::Subquery(q) => {
                    proof { assert(view_expr(*b) == Expr::Subquery(Box::new(view_query(**q)))); }
                    if query_avoids(q, c, hi) {
                        match crate::agent::subqueries::derived_table_reuse::plan_cmp_reuse(env, *op, a, q, false, &ctx2, cls, leaves, Ghost(db), Ghost(view_pred(*p))) {
                            SubEntry::Plain => {},
                            r => { return r; },
                        }
                        return plan_cmp_once(fuel, env, workers, dispatch, *op, a, q, false, &ctx2, cls, Ghost(db), Ghost(view_pred(*p)));
                    }
                    match plan_ix_agg(env, *op, a, q, false, cls, Ghost(db), Ghost(view_pred(*p))) {
                        SubEntry::Plain => {},
                        r => { return r; },
                    }
                    match crate::agent::subqueries::indexed_correlated_aggregates::plan_magg(fuel, env, workers, dispatch, *op, a, q, false, &ctx2, cls, Ghost(db), Ghost(view_pred(*p))) {
                        SubEntry::Plain => {},
                        r => { return r; },
                    }
                    match plan_agg_corr(fuel, env, workers, dispatch, *op, a, q, false, &ctx2, cls, Ghost(db), Ghost(view_pred(*p))) {
                        SubEntry::Plain => {},
                        r => { return r; },
                    }
                    return crate::agent::subqueries::memoized_subqueries::plan_memo_cmp(fuel, env, workers, dispatch, *op, a, q, false, cls, Ghost(db), Ghost(view_pred(*p)));
                },
                _ => {},
            }
            match a {
                EExpr::Subquery(q) => {
                    proof { assert(view_expr(*a) == Expr::Subquery(Box::new(view_query(**q)))); }
                    if query_avoids(q, c, hi) {
                        match crate::agent::subqueries::derived_table_reuse::plan_cmp_reuse(env, *op, b, q, true, &ctx2, cls, leaves, Ghost(db), Ghost(view_pred(*p))) {
                            SubEntry::Plain => {},
                            r => { return r; },
                        }
                        return plan_cmp_once(fuel, env, workers, dispatch, *op, b, q, true, &ctx2, cls, Ghost(db), Ghost(view_pred(*p)));
                    }
                    match plan_ix_agg(env, *op, b, q, true, cls, Ghost(db), Ghost(view_pred(*p))) {
                        SubEntry::Plain => {},
                        r => { return r; },
                    }
                    match crate::agent::subqueries::indexed_correlated_aggregates::plan_magg(fuel, env, workers, dispatch, *op, b, q, true, &ctx2, cls, Ghost(db), Ghost(view_pred(*p))) {
                        SubEntry::Plain => {},
                        r => { return r; },
                    }
                    match plan_agg_corr(fuel, env, workers, dispatch, *op, b, q, true, &ctx2, cls, Ghost(db), Ghost(view_pred(*p))) {
                        SubEntry::Plain => {},
                        r => { return r; },
                    }
                    crate::agent::subqueries::memoized_subqueries::plan_memo_cmp(fuel, env, workers, dispatch, *op, b, q, true, cls, Ghost(db), Ghost(view_pred(*p)))
                },
                _ => SubEntry::Plain,
            }
        },
        _ => SubEntry::Plain,
    }
}

/// The evaluation plans of a block's conjuncts: subqueries evaluated once or decorrelated where possible, `Plain`
/// otherwise. `cls` are the classes of the block's environment rows.
pub fn plan_subs<'a, 'b>(fuel: u64, env: &Env<'a, 'b>, workers: usize, dispatch: &mut Dispatch, conjs: &Vec<&'a EPred>, cls: &Vec<VClass>, Ghost(db): Ghost<Database>) -> (s: Subs<'a>)
    requires
        1 <= workers <= MAX_WORKERS,
        env_ok(env, db),
        forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==> #[trigger] row_in(env_row(db, env, tup), cls@),
    ensures
        subs_ok(db, env, conjs@, &s),
    decreases fuel, 5nat,
{
    let leaves: Vec<&'a EQuery> = Vec::new();
    plan_subs_l(fuel, env, workers, dispatch, conjs, cls, &leaves, Ghost(db))
}

/// `plan_subs` with the leaves of the block's first inputs (`derived_table_reuse`: a derived table the block holds materialized
/// is not evaluated again for a scalar subquery over it).
pub fn plan_subs_l<'a, 'b>(fuel: u64, env: &Env<'a, 'b>, workers: usize, dispatch: &mut Dispatch, conjs: &Vec<&'a EPred>,
    cls: &Vec<VClass>, leaves: &Vec<&'a EQuery>, Ghost(db): Ghost<Database>) -> (s: Subs<'a>)
    requires
        1 <= workers <= MAX_WORKERS,
        env_ok(env, db),
        forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==> #[trigger] row_in(env_row(db, env, tup), cls@),
        crate::agent::subqueries::derived_table_reuse::leaves_ok(db, env, leaves@),
    ensures
        subs_ok(db, env, conjs@, &s),
    decreases fuel, 4nat,
{
    let n = conjs.len();
    let mut entries: Vec<SubEntry<'a>> = Vec::with_capacity(n);
    let mut j: usize = 0;
    while j < n
        invariant
            1 <= workers <= MAX_WORKERS,
            env_ok(env, db),
            forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==> #[trigger] row_in(env_row(db, env, tup), cls@),
            crate::agent::subqueries::derived_table_reuse::leaves_ok(db, env, leaves@),
            n == conjs@.len(),
            j <= n,
            entries@.len() == j,
            forall|x: int| 0 <= x < j ==> sub_entry_ok(db, env, view_pred(*conjs@[x]), #[trigger] entries@[x]),
            forall|x: int| 0 <= x < j ==> entry_total(db, env, view_pred(*conjs@[x]), #[trigger] entries@[x]),
        decreases n - j,
    {
        // A correlated scalar aggregate over a product first tries its inner block restricted to the outer keys of
        // the block's candidate rows (`indexed_correlated_aggregates::plan_magg_dom`, `semi_join_reduction`).
        let e = match crate::agent::subqueries::indexed_correlated_aggregates::plan_magg_dom(fuel, env, workers, dispatch, conjs, j, cls, Ghost(db)) {
            SubEntry::Plain => plan_one(fuel, env, workers, dispatch, conjs[j], cls, leaves, Ghost(db)),
            r => r,
        };
        let ghost before = entries@;
        entries.push(e);
        proof {
            assert forall|x: int| 0 <= x < j + 1 implies sub_entry_ok(db, env, view_pred(*conjs@[x]), #[trigger] entries@[x])
                && entry_total(db, env, view_pred(*conjs@[x]), entries@[x]) by {
                if x < j {
                    assert(entries@[x] == before[x]);
                }
            }
        }
        j = j + 1;
    }
    let entries = crate::agent::subqueries::batched::candidate_row_answers::add_pres(env, conjs, entries, workers, dispatch, Ghost(db));
    Subs { entries }
}

/// The position of `r` in `ids` (binary search; `None` when not found, e.g. `ids` not sorted).
pub fn find_id(ids: &Vec<u32>, r: u32) -> (x: Option<usize>)
    ensures x matches Some(i) ==> i < ids@.len() && ids@[i as int] == r,
{
    let mut lo: usize = 0;
    let mut hi: usize = ids.len();
    while lo < hi
        invariant lo <= hi <= ids@.len(),
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        let v = ids[mid];
        if v == r {
            return Some(mid);
        } else if v < r {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    None
}

pub fn is_full<'a, 'b>(env: &Env<'a, 'b>, tup: &Vec<u32>, Ghost(db): Ghost<Database>) -> (r: bool)
    requires tuple_ok(db, env.inputs@, tup@),
    ensures r ==> full_tuple(db, env.inputs@, tup@),
{
    let n = tup.len();
    let mut k: usize = 0;
    while k < n
        invariant
            n == tup@.len(),
            tuple_ok(db, env.inputs@, tup@),
            k <= n,
            forall|j: int| 0 <= j < k ==> #[trigger] tup@[j] != NULL_ID,
        decreases n - k,
    {
        if tup[k] == NULL_ID {
            return false;
        }
        k = k + 1;
    }
    true
}

/// A lazy EXISTS plan on a full tuple: from the precomputed answers, else a typed or generic probe.
fn ev_ixsemi<'a, 'b, 'c>(sc: &IxScan<'c>, neg: bool, pre: &Option<SemiPre>, env: &Env<'a, 'b>, tup: &Vec<u32>,
    Ghost(db): Ghost<Database>, Ghost(p): Ghost<Pred>) -> (r: Option<Truth>)
    requires
        env_ok(env, db),
        tuple_ok(db, env.inputs@, tup@),
        full_tuple(db, env.inputs@, tup@),
        scan_wf(db, *sc),
        ixsemi_ok(db, env_row(db, env, tup@), p, *sc, neg),
        *pre matches Some(pr) ==> semi_pre_ok(db, env, p, pr),
    ensures
        r matches Some(t) ==> eval_pred(db, env_row(db, env, tup@), p) == Ok::<Truth, SqlError>(t),
{
    match pre {
        Some(pr) => {
            if pr.k < tup.len() {
                let r = tup[pr.k] as usize;
                if r < pr.st.len() {
                    let s = pr.st[r];
                    if s != 0 {
                        return Some(if s == 2 { Truth::True } else { Truth::False });
                    }
                }
            }
        },
        None => {},
    }
    let typed = match &sc.ty {
        Some(ty) => ty_probe(sc, ty, env, tup, Ghost(db)),
        None => None,
    };
    let h = match typed {
        Some(h) => h,
        None => ix_probe(sc, env, tup, Ghost(db))?,
    };
    Some(if h != neg { Truth::True } else { Truth::False })
}

/// A lazy aggregate plan on a full tuple: from the precomputed scalars, else the aggregate over the bucket.
fn ev_ixagg<'a, 'b>(op: CmpOp, e: &'a EExpr, flip: bool, la: &IxAggPlan<'a>, pre: &Option<AggPre<'a>>, env: &Env<'a, 'b>,
    tup: &Vec<u32>, Ghost(db): Ghost<Database>, Ghost(p): Ghost<Pred>) -> (r: Option<Truth>)
    requires
        env_ok(env, db),
        tuple_ok(db, env.inputs@, tup@),
        full_tuple(db, env.inputs@, tup@),
        scan_wf(db, la.sc),
        ixagg_ok(db, env_row(db, env, tup@), p, op, *e, flip, *la),
        *pre matches Some(pr) ==> agg_pre_ok(db, env, *la, pr),
    ensures
        r matches Some(t) ==> eval_pred(db, env_row(db, env, tup@), p) == Ok::<Truth, SqlError>(t),
{
    match pre {
        Some(pr) => {
            if pr.k < tup.len() {
                match find_id(&pr.ids, tup[pr.k]) {
                    Some(x) => {
                        proof {
                            assert(ixagg_scalar(db, *la, env_row(db, env, tup@)) == Ok::<Val, SqlError>(pr.vals@[x as int]@));
                        }
                        let sv = pr.vals[x];
                        let va = ev_expr(e, env, tup, Ghost(db))?;
                        let r = if flip { cmp_truth_sval(op, sv, va) } else { cmp_truth_sval(op, va, sv) };
                        return match r {
                            Ok(t) => Some(t),
                            Err(_) => None,
                        };
                    },
                    None => {},
                }
            }
        },
        None => {},
    }
    let v = ix_aggregate(&la.sc, la.agg, env, tup, Ghost(db))?;
    let sv: SVal<'a> = match la.mul {
        None => v,
        Some((c0, s0, left)) => {
            let k = SVal::Num(c0, s0);
            let m = if left { arith_sval(ArithOp::Mul, NumKind::Numeric, k, v) } else { arith_sval(ArithOp::Mul, NumKind::Numeric, v, k) };
            match m {
                Some(x) => x,
                None => { return None; },
            }
        },
    };
    let va = ev_expr(e, env, tup, Ghost(db))?;
    let r = if flip { cmp_truth_sval(op, sv, va) } else { cmp_truth_sval(op, va, sv) };
    match r {
        Ok(t) => Some(t),
        Err(_) => None,
    }
}

/// Conjunct `j` on a tuple: its truth value (`None`: not decided here). A precomputed plan answers full tuples only.
pub fn ev_conj<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, j: usize, tup: &Vec<u32>,
    Ghost(db): Ghost<Database>) -> (r: Option<Truth>)
    requires
        env_ok(env, db),
        subs_ok(db, env, conjs@, subs),
        j < conjs@.len(),
        tuple_ok(db, env.inputs@, tup@),
    ensures
        r matches Some(t) ==> eval_pred(db, env_row(db, env, tup@), view_pred(*conjs@[j as int])) == Ok::<Truth, SqlError>(t),
{
    proof {
        assert(sub_entry_ok(db, env, view_pred(*conjs@[j as int]), subs.entries@[j as int]));
    }
    match &subs.entries[j] {
        SubEntry::Plain => { return ev_pred(conjs[j], env, tup, Ghost(db)); },
        _ => {},
    }
    if !is_full(env, tup, Ghost(db)) {
        return None;
    }
    match &subs.entries[j] {
        SubEntry::Plain => ev_pred(conjs[j], env, tup, Ghost(db)),
        SubEntry::Const(t) => Some(*t),
        SubEntry::InSet { key, set, neg } => {
            proof {
                assert(in_set_ok(db, env_row(db, env, tup@), view_pred(*conjs@[j as int]), **key, *set, *neg));
            }
            let v = ev_expr(key, env, tup, Ghost(db))?;
            match v {
                SVal::Int(x) => {
                    let h = set_contains(set, x);
                    Some(if h != *neg { Truth::True } else { Truth::False })
                },
                _ => None,
            }
        },
        SubEntry::CmpConst { op, e, c, flip } => {
            proof {
                assert(cmp_const_ok(db, env_row(db, env, tup@), view_pred(*conjs@[j as int]), *op, **e, *c, *flip));
                reveal(cmp_const_ok);
            }
            let v = ev_expr(e, env, tup, Ghost(db))?;
            let r = if *flip { cmp_truth_sval(*op, *c, v) } else { cmp_truth_sval(*op, v, *c) };
            match r {
                Ok(t) => Some(t),
                Err(_) => None,
            }
        },
        SubEntry::Lookup { op, e, flip, lk } => {
            proof {
                assert(lookup_ok(db, env_row(db, env, tup@), view_pred(*conjs@[j as int]), *op, **e, *flip, *lk));
                reveal(lookup_ok);
            }
            let found = find_group(lk, env, tup, Ghost(db))?;
            let v = ev_expr(e, env, tup, Ghost(db))?;
            let sc = match found {
                Some(q) => lk.scal[q],
                None => lk.dflt,
            };
            let r = if *flip { cmp_truth_sval(*op, sc, v) } else { cmp_truth_sval(*op, v, sc) };
            match r {
                Ok(t) => Some(t),
                Err(_) => None,
            }
        },
        SubEntry::Semi { key, ix, res, neg } => {
            proof {
                assert(semi_ok(db, env_row(db, env, tup@), view_pred(*conjs@[j as int]), **key, *ix, res@, *neg));
            }
            let v = ev_expr(key, env, tup, Ghost(db))?;
            match v {
                SVal::Int(x) => {
                    let h = semi_probe(ix, res, x, env, tup, Ghost(db))?;
                    Some(if h != *neg { Truth::True } else { Truth::False })
                },
                _ => None,
            }
        },
        SubEntry::IxSemi { sc, neg, pre } => {
            proof {
                assert(ixsemi_ok(db, env_row(db, env, tup@), view_pred(*conjs@[j as int]), *sc, *neg));
                assert(*pre matches Some(pr) ==> semi_pre_ok(db, env, view_pred(*conjs@[j as int]), pr));
            }
            ev_ixsemi(sc, *neg, pre, env, tup, Ghost(db), Ghost(view_pred(*conjs@[j as int])))
        },
        SubEntry::IxAgg { op, e, flip, la, pre } => {
            proof {
                assert(ixagg_ok(db, env_row(db, env, tup@), view_pred(*conjs@[j as int]), *op, **e, *flip, *la));
                assert(*pre matches Some(pr) ==> agg_pre_ok(db, env, *la, pr));
            }
            ev_ixagg(*op, e, *flip, la, pre, env, tup, Ghost(db), Ghost(view_pred(*conjs@[j as int])))
        },
        SubEntry::MAgg { op, e, flip, ma } => {
            proof {
                assert(crate::agent::planning::subquery_conjunct_plans::magg_ok(db, env_row(db, env, tup@), view_pred(*conjs@[j as int]), *op, **e, *flip, *ma));
            }
            crate::agent::subqueries::indexed_correlated_aggregates::magg_eval(ma, *op, e, *flip, env, tup, Ghost(db), Ghost(view_pred(*conjs@[j as int])))
        },
        SubEntry::MemoCmp { op, e, flip, mm } => {
            let c = crate::agent::subqueries::memoized_subqueries::memo_val(mm, env, tup, Ghost(db))?;
            proof {
                assert(cmp_const_ok(db, env_row(db, env, tup@), view_pred(*conjs@[j as int]), *op, **e, c, *flip));
                reveal(cmp_const_ok);
            }
            let v = ev_expr(e, env, tup, Ghost(db))?;
            let r = if *flip { cmp_truth_sval(*op, c, v) } else { cmp_truth_sval(*op, v, c) };
            match r {
                Ok(t) => Some(t),
                Err(_) => None,
            }
        },
    }
}

} // verus!
