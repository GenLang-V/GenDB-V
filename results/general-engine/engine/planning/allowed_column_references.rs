//! Column-reference analysis at any depth against an explicit set of allowed environment positions: `allow[i]`
//! says whether position `i < allow.len()` may be read (positions from `allow.len()` on are rows that nested
//! evaluation appends, always allowed). Each check is stated as the toolkit's locality predicate
//! (`engine_link::locality`) for any `Reads` whose context set agrees with `allow` and which allows every table.
//! The collectors mark which positions of a range a node reads (nested subqueries included); they carry no proof:
//! a mask they build is only trusted after the checks accept it.
use vstd::prelude::*;
use crate::spec::ast::*;
use crate::exec::ast::*;
use crate::engine_link::locality::*;

verus! {

/// `allow` lists exactly the context positions `r` may read below `r.n`, and `r` reads any table.
pub open spec fn allow_ok(allow: Seq<bool>, r: Reads) -> bool {
    &&& r.n == allow.len()
    &&& forall|i: int| 0 <= i < allow.len() ==> #[trigger] allow[i] == (r.ctx)(i as nat)
    &&& forall|t: nat| #[trigger] (r.tables)(t)
}

pub fn expr_rd(e: &EExpr, allow: &Vec<bool>, Ghost(r): Ghost<Reads>) -> (b: bool)
    requires allow_ok(allow@, r),
    ensures b ==> expr_reads(view_expr(*e), r),
    decreases e, 0nat,
{
    match e {
        EExpr::Col(i) => {
            if *i >= allow.len() {
                true
            } else {
                proof { assert(allow@[*i as int] == (r.ctx)(*i as nat)); }
                allow[*i]
            }
        },
        EExpr::Lit(_) => true,
        EExpr::Neg { kind, arg } => expr_rd(arg, allow, Ghost(r)),
        EExpr::Arith { op, kind, a, b } => expr_rd(a, allow, Ghost(r)) && expr_rd(b, allow, Ghost(r)),
        EExpr::Cast { cast, arg } => expr_rd(arg, allow, Ghost(r)),
        EExpr::AddInterval { arg, .. } => expr_rd(arg, allow, Ghost(r)),
        EExpr::Call { f, args } => exprs_rd(args, allow, Ghost(r)),
        EExpr::If { cond, then_e, else_e } =>
            pred_rd(cond, allow, Ghost(r)) && expr_rd(then_e, allow, Ghost(r)) && expr_rd(else_e, allow, Ghost(r)),
        EExpr::Subquery(q) => query_rd(q, allow, Ghost(r)),
    }
}

pub fn exprs_rd(es: &Vec<EExpr>, allow: &Vec<bool>, Ghost(r): Ghost<Reads>) -> (b: bool)
    requires allow_ok(allow@, r),
    ensures b ==> exprs_reads(view_exprs(es@), r),
    decreases es, 1nat,
{
    let ghost ves = view_exprs(es@);
    proof {
        lemma_view_exprs_index(es@);
        assert(ves.take(0) =~= Seq::<Expr>::empty());
    }
    let n = es.len();
    let mut i: usize = 0;
    while i < n
        invariant
            allow_ok(allow@, r),
            n == es@.len(),
            i <= n,
            ves == view_exprs(es@),
            ves.len() == n,
            forall|j: int| 0 <= j < n ==> #[trigger] ves[j] == view_expr(es@[j]),
            exprs_reads(ves.take(i as int), r),
        decreases n - i,
    {
        if !expr_rd(&es[i], allow, Ghost(r)) {
            return false;
        }
        proof {
            let t = ves.take(i as int + 1);
            assert(t.drop_last() =~= ves.take(i as int));
            assert(t.last() == ves[i as int]);
            assert(expr_reads(t.last(), r));
            assert(exprs_reads(t, r));
        }
        i = i + 1;
    }
    proof {
        assert(ves.take(n as int) =~= ves);
    }
    true
}

pub fn pred_rd(p: &EPred, allow: &Vec<bool>, Ghost(r): Ghost<Reads>) -> (b: bool)
    requires allow_ok(allow@, r),
    ensures b ==> pred_reads(view_pred(*p), r),
    decreases p, 0nat,
{
    match p {
        EPred::Cmp { op, a, b } => expr_rd(a, allow, Ghost(r)) && expr_rd(b, allow, Ghost(r)),
        EPred::And(a, b) => pred_rd(a, allow, Ghost(r)) && pred_rd(b, allow, Ghost(r)),
        EPred::Or(a, b) => pred_rd(a, allow, Ghost(r)) && pred_rd(b, allow, Ghost(r)),
        EPred::Not(a) => pred_rd(a, allow, Ghost(r)),
        EPred::IsNull(e) => expr_rd(e, allow, Ghost(r)),
        EPred::OfBool(e) => expr_rd(e, allow, Ghost(r)),
        EPred::Exists(q) => query_rd(q, allow, Ghost(r)),
        EPred::AnyCmp { op, e, q } => expr_rd(e, allow, Ghost(r)) && query_rd(q, allow, Ghost(r)),
    }
}

pub fn agg_rd(a: &EAgg, allow: &Vec<bool>, Ghost(r): Ghost<Reads>) -> (b: bool)
    requires allow_ok(allow@, r),
    ensures b ==> agg_reads(view_agg(*a), r),
    decreases a, 0nat,
{
    match a {
        EAgg::CountStar => true,
        EAgg::Count(e) => expr_rd(e, allow, Ghost(r)),
        EAgg::Sum { kind, arg } => expr_rd(arg, allow, Ghost(r)),
        EAgg::Min(e) => expr_rd(e, allow, Ghost(r)),
        EAgg::Max(e) => expr_rd(e, allow, Ghost(r)),
        EAgg::Avg { kind, arg } => expr_rd(arg, allow, Ghost(r)),
        EAgg::DistinctAgg(inner) => agg_rd(inner, allow, Ghost(r)),
    }
}

pub fn aggs_rd(aggs: &Vec<EAgg>, allow: &Vec<bool>, Ghost(r): Ghost<Reads>) -> (b: bool)
    requires allow_ok(allow@, r),
    ensures b ==> aggs_reads(view_aggs(aggs@), r),
    decreases aggs, 1nat,
{
    let ghost vas = view_aggs(aggs@);
    proof {
        lemma_view_aggs_index(aggs@);
        assert(vas.take(0) =~= Seq::<Agg>::empty());
    }
    let n = aggs.len();
    let mut i: usize = 0;
    while i < n
        invariant
            allow_ok(allow@, r),
            n == aggs@.len(),
            i <= n,
            vas == view_aggs(aggs@),
            vas.len() == n,
            forall|j: int| 0 <= j < n ==> #[trigger] vas[j] == view_agg(aggs@[j]),
            aggs_reads(vas.take(i as int), r),
        decreases n - i,
    {
        if !agg_rd(&aggs[i], allow, Ghost(r)) {
            return false;
        }
        proof {
            let t = vas.take(i as int + 1);
            assert(t.drop_last() =~= vas.take(i as int));
            assert(t.last() == vas[i as int]);
            assert(agg_reads(t.last(), r));
            assert(aggs_reads(t, r));
        }
        i = i + 1;
    }
    proof {
        assert(vas.take(n as int) =~= vas);
    }
    true
}

pub fn query_rd(q: &EQuery, allow: &Vec<bool>, Ghost(r): Ghost<Reads>) -> (b: bool)
    requires allow_ok(allow@, r),
    ensures b ==> query_reads(view_query(*q), r),
    decreases q, 0nat,
{
    match q {
        EQuery::Table(t) => {
            proof { assert((r.tables)(*t as nat)); }
            true
        },
        EQuery::Filter { pred, input } => pred_rd(pred, allow, Ghost(r)) && query_rd(input, allow, Ghost(r)),
        EQuery::Project { exprs, input } => exprs_rd(exprs, allow, Ghost(r)) && query_rd(input, allow, Ghost(r)),
        EQuery::Product { left, right } => query_rd(left, allow, Ghost(r)) && query_rd(right, allow, Ghost(r)),
        EQuery::LeftJoin { left, right, on } =>
            query_rd(left, allow, Ghost(r)) && query_rd(right, allow, Ghost(r)) && pred_rd(on, allow, Ghost(r)),
        EQuery::Aggregate { aggs, input } => aggs_rd(aggs, allow, Ghost(r)) && query_rd(input, allow, Ghost(r)),
        EQuery::GroupBy { keys, aggs, input } =>
            exprs_rd(keys, allow, Ghost(r)) && aggs_rd(aggs, allow, Ghost(r)) && query_rd(input, allow, Ghost(r)),
        EQuery::Distinct(input) => query_rd(input, allow, Ghost(r)),
    }
}

// ------------------------------------------------------------------------------------------- collectors

/// Marks `out[i - lo]` for every position `lo <= i < lo + out.len()` the expression references (at any depth).
pub fn col_expr(e: &EExpr, lo: usize, out: &mut Vec<bool>)
    ensures final(out)@.len() == old(out)@.len(),
    decreases e, 0nat,
{
    match e {
        EExpr::Col(i) => {
            if *i >= lo && *i - lo < out.len() {
                out.set(*i - lo, true);
            }
        },
        EExpr::Lit(_) => {},
        EExpr::Neg { kind, arg } => col_expr(arg, lo, out),
        EExpr::Arith { op, kind, a, b } => {
            col_expr(a, lo, out);
            col_expr(b, lo, out);
        },
        EExpr::Cast { cast, arg } => col_expr(arg, lo, out),
        EExpr::AddInterval { arg, .. } => col_expr(arg, lo, out),
        EExpr::Call { f, args } => col_exprs(args, lo, out),
        EExpr::If { cond, then_e, else_e } => {
            col_pred(cond, lo, out);
            col_expr(then_e, lo, out);
            col_expr(else_e, lo, out);
        },
        EExpr::Subquery(q) => col_query(q, lo, out),
    }
}

pub fn col_exprs(es: &Vec<EExpr>, lo: usize, out: &mut Vec<bool>)
    ensures final(out)@.len() == old(out)@.len(),
    decreases es, 1nat,
{
    let n = es.len();
    let mut i: usize = 0;
    while i < n
        invariant n == es@.len(), i <= n, out@.len() == old(out)@.len(),
        decreases n - i,
    {
        col_expr(&es[i], lo, out);
        i = i + 1;
    }
}

pub fn col_pred(p: &EPred, lo: usize, out: &mut Vec<bool>)
    ensures final(out)@.len() == old(out)@.len(),
    decreases p, 0nat,
{
    match p {
        EPred::Cmp { op, a, b } => {
            col_expr(a, lo, out);
            col_expr(b, lo, out);
        },
        EPred::And(a, b) => {
            col_pred(a, lo, out);
            col_pred(b, lo, out);
        },
        EPred::Or(a, b) => {
            col_pred(a, lo, out);
            col_pred(b, lo, out);
        },
        EPred::Not(a) => col_pred(a, lo, out),
        EPred::IsNull(e) => col_expr(e, lo, out),
        EPred::OfBool(e) => col_expr(e, lo, out),
        EPred::Exists(q) => col_query(q, lo, out),
        EPred::AnyCmp { op, e, q } => {
            col_expr(e, lo, out);
            col_query(q, lo, out);
        },
    }
}

pub fn col_agg(a: &EAgg, lo: usize, out: &mut Vec<bool>)
    ensures final(out)@.len() == old(out)@.len(),
    decreases a, 0nat,
{
    match a {
        EAgg::CountStar => {},
        EAgg::Count(e) => col_expr(e, lo, out),
        EAgg::Sum { kind, arg } => col_expr(arg, lo, out),
        EAgg::Min(e) => col_expr(e, lo, out),
        EAgg::Max(e) => col_expr(e, lo, out),
        EAgg::Avg { kind, arg } => col_expr(arg, lo, out),
        EAgg::DistinctAgg(inner) => col_agg(inner, lo, out),
    }
}

pub fn col_aggs(aggs: &Vec<EAgg>, lo: usize, out: &mut Vec<bool>)
    ensures final(out)@.len() == old(out)@.len(),
    decreases aggs, 1nat,
{
    let n = aggs.len();
    let mut i: usize = 0;
    while i < n
        invariant n == aggs@.len(), i <= n, out@.len() == old(out)@.len(),
        decreases n - i,
    {
        col_agg(&aggs[i], lo, out);
        i = i + 1;
    }
}

pub fn col_query(q: &EQuery, lo: usize, out: &mut Vec<bool>)
    ensures final(out)@.len() == old(out)@.len(),
    decreases q, 0nat,
{
    match q {
        EQuery::Table(_) => {},
        EQuery::Filter { pred, input } => {
            col_pred(pred, lo, out);
            col_query(input, lo, out);
        },
        EQuery::Project { exprs, input } => {
            col_exprs(exprs, lo, out);
            col_query(input, lo, out);
        },
        EQuery::Product { left, right } => {
            col_query(left, lo, out);
            col_query(right, lo, out);
        },
        EQuery::LeftJoin { left, right, on } => {
            col_query(left, lo, out);
            col_query(right, lo, out);
            col_pred(on, lo, out);
        },
        EQuery::Aggregate { aggs, input } => {
            col_aggs(aggs, lo, out);
            col_query(input, lo, out);
        },
        EQuery::GroupBy { keys, aggs, input } => {
            col_exprs(keys, lo, out);
            col_aggs(aggs, lo, out);
            col_query(input, lo, out);
        },
        EQuery::Distinct(input) => col_query(input, lo, out),
    }
}

} // verus!
