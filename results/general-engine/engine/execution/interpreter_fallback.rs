//! The general path: SQLSpec's verified interpreter over a database in which only the tables the statement reads are
//! materialized (the others are empty). By locality (`engine_link::locality::lemma_query_local`) the statement has the
//! same outcome and capacity domain there as on the bound database.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::spec::order::*;
use crate::spec::typing::db_wf;
use crate::schema::schema_spec;
use crate::exec::value::*;
use crate::exec::ast::*;
use crate::exec::relational::schema::{EDatabase, view_rows, db_ts_ok, lemma_db_wf_ts_ok, rows_ts_ok};
use crate::exec::relational::entry::exec_ordered;
use crate::exec::relational::domain::fits_query;
use crate::gendb_entry::schema_exec::schema_exec;
use crate::gendb_entry::{outcome_ok, Answer};
use crate::gendb_entry::runtime::QueryError;
use crate::flat_tables::TABLE_COUNT;
use crate::bridge::order::lemma_denote_top_ok;
use crate::engine_link::locality::*;

verus! {

pub open spec fn only_tables(used: Seq<bool>) -> Reads {
    Reads { n: 0, ctx: |i: nat| true, tables: |t: nat| t < used.len() && used[t as int] }
}

/// Mark every base table the query (at any depth) reads.
fn mark_query(q: &EQuery, used: &mut Vec<bool>)
    requires old(used)@.len() == TABLE_COUNT,
    ensures final(used)@.len() == TABLE_COUNT,
    decreases q, 0nat,
{
    match q {
        EQuery::Table(t) => {
            if *t < TABLE_COUNT {
                used.set(*t, true);
            }
        },
        EQuery::Filter { pred, input } => { mark_pred(pred, used); mark_query(input, used); },
        EQuery::Project { exprs, input } => { mark_exprs(exprs, used); mark_query(input, used); },
        EQuery::Product { left, right } => { mark_query(left, used); mark_query(right, used); },
        EQuery::LeftJoin { left, right, on } => { mark_query(left, used); mark_query(right, used); mark_pred(on, used); },
        EQuery::Aggregate { aggs, input } => { mark_aggs(aggs, used); mark_query(input, used); },
        EQuery::GroupBy { keys, aggs, input } => { mark_exprs(keys, used); mark_aggs(aggs, used); mark_query(input, used); },
        EQuery::Distinct(input) => mark_query(input, used),
    }
}

fn mark_pred(p: &EPred, used: &mut Vec<bool>)
    requires old(used)@.len() == TABLE_COUNT,
    ensures final(used)@.len() == TABLE_COUNT,
    decreases p, 0nat,
{
    match p {
        EPred::Cmp { op, a, b } => { mark_expr(a, used); mark_expr(b, used); },
        EPred::And(a, b) | EPred::Or(a, b) => { mark_pred(a, used); mark_pred(b, used); },
        EPred::Not(a) => mark_pred(a, used),
        EPred::IsNull(e) | EPred::OfBool(e) => mark_expr(e, used),
        EPred::Exists(q) => mark_query(q, used),
        EPred::AnyCmp { op, e, q } => { mark_expr(e, used); mark_query(q, used); },
    }
}

fn mark_expr(e: &EExpr, used: &mut Vec<bool>)
    requires old(used)@.len() == TABLE_COUNT,
    ensures final(used)@.len() == TABLE_COUNT,
    decreases e, 0nat,
{
    match e {
        EExpr::Col(_) | EExpr::Lit(_) => {},
        EExpr::Neg { arg, .. } | EExpr::Cast { arg, .. } | EExpr::AddInterval { arg, .. } => mark_expr(arg, used),
        EExpr::Arith { a, b, .. } => { mark_expr(a, used); mark_expr(b, used); },
        EExpr::Call { args, .. } => mark_exprs(args, used),
        EExpr::If { cond, then_e, else_e } => { mark_pred(cond, used); mark_expr(then_e, used); mark_expr(else_e, used); },
        EExpr::Subquery(q) => mark_query(q, used),
    }
}

fn mark_exprs(es: &Vec<EExpr>, used: &mut Vec<bool>)
    requires old(used)@.len() == TABLE_COUNT,
    ensures final(used)@.len() == TABLE_COUNT,
    decreases es, 1nat,
{
    let n = es.len();
    let mut i: usize = 0;
    while i < n
        invariant n == es@.len(), i <= n, used@.len() == TABLE_COUNT,
        decreases n - i,
    {
        mark_expr(&es[i], used);
        i = i + 1;
    }
}

fn mark_agg(a: &EAgg, used: &mut Vec<bool>)
    requires old(used)@.len() == TABLE_COUNT,
    ensures final(used)@.len() == TABLE_COUNT,
    decreases a, 0nat,
{
    match a {
        EAgg::CountStar => {},
        EAgg::Count(e) | EAgg::Min(e) | EAgg::Max(e) => mark_expr(e, used),
        EAgg::Sum { arg, .. } | EAgg::Avg { arg, .. } => mark_expr(arg, used),
        EAgg::DistinctAgg(inner) => mark_agg(inner, used),
    }
}

fn mark_aggs(aggs: &Vec<EAgg>, used: &mut Vec<bool>)
    requires old(used)@.len() == TABLE_COUNT,
    ensures final(used)@.len() == TABLE_COUNT,
    decreases aggs, 1nat,
{
    let n = aggs.len();
    let mut i: usize = 0;
    while i < n
        invariant n == aggs@.len(), i <= n, used@.len() == TABLE_COUNT,
        decreases n - i,
    {
        mark_agg(&aggs[i], used);
        i = i + 1;
    }
}

// --------------------------------------------------------------------------------- checked: reads only marked tables

fn table_ok_in(t: usize, used: &Vec<bool>) -> (r: bool)
    ensures r ==> (t as nat) < used@.len() && used@[t as int],
{
    t < used.len() && used[t]
}

pub fn query_in(q: &EQuery, used: &Vec<bool>) -> (r: bool)
    ensures r ==> query_reads(view_query(*q), only_tables(used@)),
    decreases q, 0nat,
{
    match q {
        EQuery::Table(t) => table_ok_in(*t, used),
        EQuery::Filter { pred, input } => pred_in(pred, used) && query_in(input, used),
        EQuery::Project { exprs, input } => exprs_in(exprs, used) && query_in(input, used),
        EQuery::Product { left, right } => query_in(left, used) && query_in(right, used),
        EQuery::LeftJoin { left, right, on } => query_in(left, used) && query_in(right, used) && pred_in(on, used),
        EQuery::Aggregate { aggs, input } => aggs_in(aggs, used) && query_in(input, used),
        EQuery::GroupBy { keys, aggs, input } => exprs_in(keys, used) && aggs_in(aggs, used) && query_in(input, used),
        EQuery::Distinct(input) => query_in(input, used),
    }
}

pub fn pred_in(p: &EPred, used: &Vec<bool>) -> (r: bool)
    ensures r ==> pred_reads(view_pred(*p), only_tables(used@)),
    decreases p, 0nat,
{
    match p {
        EPred::Cmp { op, a, b } => expr_in(a, used) && expr_in(b, used),
        EPred::And(a, b) => pred_in(a, used) && pred_in(b, used),
        EPred::Or(a, b) => pred_in(a, used) && pred_in(b, used),
        EPred::Not(a) => pred_in(a, used),
        EPred::IsNull(e) => expr_in(e, used),
        EPred::OfBool(e) => expr_in(e, used),
        EPred::Exists(q) => query_in(q, used),
        EPred::AnyCmp { op, e, q } => expr_in(e, used) && query_in(q, used),
    }
}

pub fn expr_in(e: &EExpr, used: &Vec<bool>) -> (r: bool)
    ensures r ==> expr_reads(view_expr(*e), only_tables(used@)),
    decreases e, 0nat,
{
    match e {
        EExpr::Col(i) => true,
        EExpr::Lit(_) => true,
        EExpr::Neg { kind, arg } => expr_in(arg, used),
        EExpr::Arith { op, kind, a, b } => expr_in(a, used) && expr_in(b, used),
        EExpr::Cast { cast, arg } => expr_in(arg, used),
        EExpr::AddInterval { arg, .. } => expr_in(arg, used),
        EExpr::Call { f, args } => exprs_in(args, used),
        EExpr::If { cond, then_e, else_e } => pred_in(cond, used) && expr_in(then_e, used) && expr_in(else_e, used),
        EExpr::Subquery(q) => query_in(q, used),
    }
}

pub fn exprs_in(es: &Vec<EExpr>, used: &Vec<bool>) -> (r: bool)
    ensures r ==> exprs_reads(view_exprs(es@), only_tables(used@)),
    decreases es, 1nat,
{
    let ghost rd = only_tables(used@);
    let ghost ves = view_exprs(es@);
    proof {
        lemma_view_exprs_index(es@);
        assert(ves.take(0) =~= Seq::<Expr>::empty());
    }
    let n = es.len();
    let mut i: usize = 0;
    while i < n
        invariant
            n == es@.len(),
            i <= n,
            ves == view_exprs(es@),
            rd == only_tables(used@),
            ves.len() == n,
            forall|j: int| 0 <= j < n ==> #[trigger] ves[j] == view_expr(es@[j]),
            exprs_reads(ves.take(i as int), rd),
        decreases n - i,
    {
        if !expr_in(&es[i], used) {
            return false;
        }
        proof {
            let t = ves.take(i as int + 1);
            assert(t.drop_last() =~= ves.take(i as int));
            assert(t.last() == ves[i as int]);
            assert(expr_reads(t.last(), rd));
            assert(exprs_reads(t, rd));
        }
        i = i + 1;
    }
    proof {
        assert(ves.take(n as int) =~= ves);
    }
    true
}

pub fn agg_in(a: &EAgg, used: &Vec<bool>) -> (r: bool)
    ensures r ==> agg_reads(view_agg(*a), only_tables(used@)),
    decreases a, 0nat,
{
    match a {
        EAgg::CountStar => true,
        EAgg::Count(e) => expr_in(e, used),
        EAgg::Sum { kind, arg } => expr_in(arg, used),
        EAgg::Min(e) => expr_in(e, used),
        EAgg::Max(e) => expr_in(e, used),
        EAgg::Avg { kind, arg } => expr_in(arg, used),
        EAgg::DistinctAgg(inner) => agg_in(inner, used),
    }
}

pub fn aggs_in(aggs: &Vec<EAgg>, used: &Vec<bool>) -> (r: bool)
    ensures r ==> aggs_reads(view_aggs(aggs@), only_tables(used@)),
    decreases aggs, 1nat,
{
    let ghost rd = only_tables(used@);
    let ghost vas = view_aggs(aggs@);
    proof {
        lemma_view_aggs_index(aggs@);
        assert(vas.take(0) =~= Seq::<Agg>::empty());
    }
    let n = aggs.len();
    let mut i: usize = 0;
    while i < n
        invariant
            n == aggs@.len(),
            i <= n,
            vas == view_aggs(aggs@),
            rd == only_tables(used@),
            vas.len() == n,
            forall|j: int| 0 <= j < n ==> #[trigger] vas[j] == view_agg(aggs@[j]),
            aggs_reads(vas.take(i as int), rd),
        decreases n - i,
    {
        if !agg_in(&aggs[i], used) {
            return false;
        }
        proof {
            let t = vas.take(i as int + 1);
            assert(t.drop_last() =~= vas.take(i as int));
            assert(t.last() == vas[i as int]);
            assert(agg_reads(t.last(), rd));
            assert(aggs_reads(t, rd));
        }
        i = i + 1;
    }
    proof {
        assert(vas.take(n as int) =~= vas);
    }
    true
}

// --------------------------------------------------------------------------------- the general path

pub fn interpret(tabs: &crate::agent::storage_access::base_tables::Tables, q: &EOrderedQuery, Ghost(db): Ghost<Database>) -> (r: Answer)
    requires
        crate::agent::storage_access::base_tables::tables_ok(tabs, db),
        crate::gendb_entry::supported(view_ordered(*q)),
    ensures
        outcome_ok(db, view_ordered(*q), Ok::<Answer, QueryError>(r)),
{
    proof {
        assert(db.tables.len() == db.schema.len()) by { assert(db_wf(db)); }
        lemma_db_wf_ts_ok(db);
        lemma_denote_top_ok(db, view_ordered(*q));
    }
    let mut used: Vec<bool> = Vec::new();
    let mut t: usize = 0;
    while t < TABLE_COUNT
        invariant t <= TABLE_COUNT, used@.len() == t,
        decreases TABLE_COUNT - t,
    {
        used.push(false);
        t = t + 1;
    }
    mark_query(&q.body, &mut used);
    let local = query_in(&q.body, &used);
    if !local {
        // Not expected (marking covers every table read): every table.
        let mut k: usize = 0;
        while k < TABLE_COUNT
            invariant k <= TABLE_COUNT, used@.len() == TABLE_COUNT, forall|j: int| 0 <= j < k ==> used@[j],
            decreases TABLE_COUNT - k,
        {
            used.set(k, true);
            k = k + 1;
        }
    }
    proof {
        assert(local ==> query_reads(view_ordered(*q).body, only_tables(used@)));
        assert(!local ==> forall|j: int| 0 <= j < TABLE_COUNT ==> used@[j]);
    }
    let mut tables: Vec<Vec<ERow>> = Vec::new();
    let mut k: usize = 0;
    while k < TABLE_COUNT
        invariant
            crate::agent::storage_access::base_tables::tables_ok(tabs, db),
            db.tables.len() == TABLE_COUNT,
            used@.len() == TABLE_COUNT,
            k <= TABLE_COUNT,
            tables@.len() == k,
            forall|j: int| 0 <= j < k ==> view_rows((#[trigger] tables@[j])@) == if used@[j] { db.tables[j] } else { Seq::<Row>::empty() },
        decreases TABLE_COUNT - k,
    {
        if used[k] {
            let rows = crate::agent::storage_access::base_tables::materialize_from(tabs, k, Ghost(db));
            tables.push(rows);
        } else {
            let rows: Vec<ERow> = Vec::new();
            proof { assert(view_rows(rows@) =~= Seq::<Row>::empty()); }
            tables.push(rows);
        }
        k = k + 1;
    }
    let edb = EDatabase { schema: schema_exec(), tables };
    let ghost db2 = edb@;
    proof {
        assert(db2.schema == db.schema);
        assert(db2.tables.len() == db.tables.len());
        assert forall|j: int| 0 <= j < db2.tables.len() implies #[trigger] db2.tables[j] == (if used@[j] { db.tables[j] } else { Seq::<Row>::empty() }) by {
            assert(db2.tables[j] == view_rows(tables@[j]@));
        }
        assert(db_ts_ok(db2)) by {
            assert forall|j: int| 0 <= j < db2.tables.len() implies rows_ts_ok(#[trigger] db2.tables[j]) by {
                if used@[j] {
                    assert(rows_ts_ok(db.tables[j]));
                } else {
                    assert(db2.tables[j] =~= Seq::<Row>::empty());
                }
            }
        }
        let r = only_tables(used@);
        if local {
            assert(db_agree(db, db2, r)) by {
                assert forall|j: int| 0 <= j < db.tables.len() && (r.tables)(j as nat) implies #[trigger] db.tables[j] == db2.tables[j] by {
                    assert(used@[j]);
                }
            }
            assert(env_agree(Seq::<Val>::empty(), Seq::<Val>::empty(), r));
            lemma_query_local(db, db2, Seq::empty(), Seq::empty(), view_ordered(*q).body, r);
        } else {
            assert(db2.tables =~= db.tables);
            assert(db2 == db);
        }
        assert(denote_top(db2, view_ordered(*q)) == denote_top(db, view_ordered(*q)));
        assert(fits_query(db2, Seq::empty(), view_ordered(*q).body) == fits_query(db, Seq::empty(), view_ordered(*q).body));
    }
    match exec_ordered(&edb, q) {
        Ok(Ok(rows)) => {
            proof {
                assert(crate::link::query::view_rows(rows@) =~= view_rows(rows@));
            }
            Answer::Rows(rows)
        },
        Ok(Err(e)) => Answer::SqlError(e),
        Err(_) => Answer::Capacity,
    }
}

} // verus!
