//! Column-reference analysis at any depth: whether an expression, condition, aggregate or query refers to no
//! environment position in `[lo, hi)` (nested subqueries included), stated as the toolkit's locality predicate
//! (`engine_link::locality`) for `skip_range(lo, hi)`, so that its outcome does not depend on those positions.
use vstd::prelude::*;
use crate::spec::ast::*;
use crate::exec::ast::*;
use crate::engine_link::locality::*;
use crate::spec::value::*;
use crate::spec::eval::*;

verus! {

pub open spec fn skip_range(lo: nat, hi: nat) -> Reads {
    Reads { n: hi, ctx: |i: nat| i < lo, tables: |t: nat| true }
}

pub fn expr_avoids(e: &EExpr, lo: usize, hi: usize) -> (r: bool)
    ensures r ==> expr_reads(view_expr(*e), skip_range(lo as nat, hi as nat)),
    decreases e, 0nat,
{
    match e {
        EExpr::Col(i) => *i < lo || *i >= hi,
        EExpr::Lit(_) => true,
        EExpr::Neg { kind, arg } => expr_avoids(arg, lo, hi),
        EExpr::Arith { op, kind, a, b } => expr_avoids(a, lo, hi) && expr_avoids(b, lo, hi),
        EExpr::Cast { cast, arg } => expr_avoids(arg, lo, hi),
        EExpr::AddInterval { arg, .. } => expr_avoids(arg, lo, hi),
        EExpr::Call { f, args } => exprs_avoid(args, lo, hi),
        EExpr::If { cond, then_e, else_e } =>
            pred_avoids(cond, lo, hi) && expr_avoids(then_e, lo, hi) && expr_avoids(else_e, lo, hi),
        EExpr::Subquery(q) => query_avoids(q, lo, hi),
    }
}

pub fn exprs_avoid(es: &Vec<EExpr>, lo: usize, hi: usize) -> (r: bool)
    ensures r ==> exprs_reads(view_exprs(es@), skip_range(lo as nat, hi as nat)),
    decreases es, 1nat,
{
    let ghost rd = skip_range(lo as nat, hi as nat);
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
            rd == skip_range(lo as nat, hi as nat),
            ves.len() == n,
            forall|j: int| 0 <= j < n ==> #[trigger] ves[j] == view_expr(es@[j]),
            exprs_reads(ves.take(i as int), rd),
        decreases n - i,
    {
        if !expr_avoids(&es[i], lo, hi) {
            return false;
        }
        proof {
            let t = ves.take(i as int + 1);
            assert(t.drop_last() =~= ves.take(i as int));
            assert(t.last() == ves[i as int]);
            assert(expr_reads(view_expr(es@[i as int]), rd));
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

pub fn pred_avoids(p: &EPred, lo: usize, hi: usize) -> (r: bool)
    ensures r ==> pred_reads(view_pred(*p), skip_range(lo as nat, hi as nat)),
    decreases p, 0nat,
{
    match p {
        EPred::Cmp { op, a, b } => expr_avoids(a, lo, hi) && expr_avoids(b, lo, hi),
        EPred::And(a, b) => pred_avoids(a, lo, hi) && pred_avoids(b, lo, hi),
        EPred::Or(a, b) => pred_avoids(a, lo, hi) && pred_avoids(b, lo, hi),
        EPred::Not(a) => pred_avoids(a, lo, hi),
        EPred::IsNull(e) => expr_avoids(e, lo, hi),
        EPred::OfBool(e) => expr_avoids(e, lo, hi),
        EPred::Exists(q) => query_avoids(q, lo, hi),
        EPred::AnyCmp { op, e, q } => expr_avoids(e, lo, hi) && query_avoids(q, lo, hi),
    }
}

pub fn agg_avoids(a: &EAgg, lo: usize, hi: usize) -> (r: bool)
    ensures r ==> agg_reads(view_agg(*a), skip_range(lo as nat, hi as nat)),
    decreases a, 0nat,
{
    match a {
        EAgg::CountStar => true,
        EAgg::Count(e) => expr_avoids(e, lo, hi),
        EAgg::Sum { kind, arg } => expr_avoids(arg, lo, hi),
        EAgg::Min(e) => expr_avoids(e, lo, hi),
        EAgg::Max(e) => expr_avoids(e, lo, hi),
        EAgg::Avg { kind, arg } => expr_avoids(arg, lo, hi),
        EAgg::DistinctAgg(inner) => agg_avoids(inner, lo, hi),
    }
}

pub fn aggs_avoid(aggs: &Vec<EAgg>, lo: usize, hi: usize) -> (r: bool)
    ensures r ==> aggs_reads(view_aggs(aggs@), skip_range(lo as nat, hi as nat)),
    decreases aggs, 1nat,
{
    let ghost rd = skip_range(lo as nat, hi as nat);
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
            rd == skip_range(lo as nat, hi as nat),
            vas.len() == n,
            forall|j: int| 0 <= j < n ==> #[trigger] vas[j] == view_agg(aggs@[j]),
            aggs_reads(vas.take(i as int), rd),
        decreases n - i,
    {
        if !agg_avoids(&aggs[i], lo, hi) {
            return false;
        }
        proof {
            let t = vas.take(i as int + 1);
            assert(t.drop_last() =~= vas.take(i as int));
            assert(t.last() == vas[i as int]);
            assert(agg_reads(view_agg(aggs@[i as int]), rd));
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

pub fn query_avoids(q: &EQuery, lo: usize, hi: usize) -> (r: bool)
    ensures r ==> query_reads(view_query(*q), skip_range(lo as nat, hi as nat)),
    decreases q, 0nat,
{
    match q {
        EQuery::Table(_) => true,
        EQuery::Filter { pred, input } => pred_avoids(pred, lo, hi) && query_avoids(input, lo, hi),
        EQuery::Project { exprs, input } => exprs_avoid(exprs, lo, hi) && query_avoids(input, lo, hi),
        EQuery::Product { left, right } => query_avoids(left, lo, hi) && query_avoids(right, lo, hi),
        EQuery::LeftJoin { left, right, on } =>
            query_avoids(left, lo, hi) && query_avoids(right, lo, hi) && pred_avoids(on, lo, hi),
        EQuery::Aggregate { aggs, input } => aggs_avoid(aggs, lo, hi) && query_avoids(input, lo, hi),
        EQuery::GroupBy { keys, aggs, input } =>
            exprs_avoid(keys, lo, hi) && aggs_avoid(aggs, lo, hi) && query_avoids(input, lo, hi),
        EQuery::Distinct(input) => query_avoids(input, lo, hi),
    }
}

/// The expression reads environment positions below `n` only and holds no subquery.
pub open spec fn eshort(e: Expr, n: nat) -> bool
    decreases e, 0nat,
{
    match e {
        Expr::Col(i) => i < n,
        Expr::Lit(_) => true,
        Expr::Neg { kind, arg } => eshort(*arg, n),
        Expr::Arith { op, kind, a, b } => eshort(*a, n) && eshort(*b, n),
        Expr::Cast { cast, arg } => eshort(*arg, n),
        Expr::AddInterval { arg, months, days, micros } => eshort(*arg, n),
        Expr::Call { f, args } => eshorts(args, n),
        Expr::If { cond, then_e, else_e } => pshort(*cond, n) && eshort(*then_e, n) && eshort(*else_e, n),
        Expr::Subquery(q) => false,
    }
}

pub open spec fn eshorts(es: Seq<Expr>, n: nat) -> bool
    decreases es, 1nat,
{
    es.len() == 0 || (eshorts(es.drop_last(), n) && eshort(es.last(), n))
}

/// The condition reads environment positions below `n` only and holds no subquery.
pub open spec fn pshort(p: Pred, n: nat) -> bool
    decreases p,
{
    match p {
        Pred::Cmp { op, a, b } => eshort(a, n) && eshort(b, n),
        Pred::And(a, b) => pshort(*a, n) && pshort(*b, n),
        Pred::Or(a, b) => pshort(*a, n) && pshort(*b, n),
        Pred::Not(a) => pshort(*a, n),
        Pred::IsNull(e) => eshort(e, n),
        Pred::OfBool(e) => eshort(e, n),
        Pred::Exists(q) => false,
        Pred::AnyCmp { op, e, q } => false,
    }
}

pub proof fn lemma_eshorts_index(es: Seq<Expr>, n: nat, i: int)
    requires eshorts(es, n), 0 <= i < es.len(),
    ensures eshort(es[i], n),
    decreases es.len(),
{
    if i < es.len() - 1 {
        lemma_eshorts_index(es.drop_last(), n, i);
        assert(es.drop_last()[i] == es[i]);
    }
}

pub proof fn lemma_expr_prefix(db: Database, x: Row, z: Row, e: Expr)
    requires eshort(e, x.len()),
    ensures eval_expr(db, x, e) == eval_expr(db, x + z, e),
    decreases e, 0nat,
{
    match e {
        Expr::Col(i) => {
            assert((x + z)[i as int] == x[i as int]);
        },
        Expr::Lit(_) => {},
        Expr::Neg { kind, arg } => lemma_expr_prefix(db, x, z, *arg),
        Expr::Arith { op, kind, a, b } => {
            lemma_expr_prefix(db, x, z, *a);
            lemma_expr_prefix(db, x, z, *b);
        },
        Expr::Cast { cast, arg } => lemma_expr_prefix(db, x, z, *arg),
        Expr::AddInterval { arg, months, days, micros } => lemma_expr_prefix(db, x, z, *arg),
        Expr::Call { f, args } => lemma_exprs_prefix(db, x, z, args),
        Expr::If { cond, then_e, else_e } => {
            lemma_pred_prefix(db, x, z, *cond);
            lemma_expr_prefix(db, x, z, *then_e);
            lemma_expr_prefix(db, x, z, *else_e);
        },
        Expr::Subquery(q) => {},
    }
}

pub proof fn lemma_exprs_prefix(db: Database, x: Row, z: Row, es: Seq<Expr>)
    requires eshorts(es, x.len()),
    ensures eval_exprs(db, x, es) == eval_exprs(db, x + z, es),
    decreases es, 1nat,
{
    let (ra, rb) = (expr_results(db, x, es), expr_results(db, x + z, es));
    assert forall|i: int| 0 <= i < es.len() implies #[trigger] ra[i] == rb[i] by {
        lemma_eshorts_index(es, x.len(), i);
        lemma_expr_prefix(db, x, z, es[i]);
    }
    assert(ra =~= rb);
}

pub proof fn lemma_pred_prefix(db: Database, x: Row, z: Row, p: Pred)
    requires pshort(p, x.len()),
    ensures eval_pred(db, x, p) == eval_pred(db, x + z, p),
    decreases p, 0nat,
{
    match p {
        Pred::Cmp { op, a, b } => {
            lemma_expr_prefix(db, x, z, a);
            lemma_expr_prefix(db, x, z, b);
        },
        Pred::And(a, b) => {
            lemma_pred_prefix(db, x, z, *a);
            lemma_pred_prefix(db, x, z, *b);
        },
        Pred::Or(a, b) => {
            lemma_pred_prefix(db, x, z, *a);
            lemma_pred_prefix(db, x, z, *b);
        },
        Pred::Not(a) => lemma_pred_prefix(db, x, z, *a),
        Pred::IsNull(e) => lemma_expr_prefix(db, x, z, e),
        Pred::OfBool(e) => lemma_expr_prefix(db, x, z, e),
        Pred::Exists(q) => {},
        Pred::AnyCmp { op, e, q } => {},
    }
}

pub fn expr_short(e: &EExpr, n: usize) -> (r: bool)
    ensures r ==> eshort(view_expr(*e), n as nat),
    decreases e, 0nat,
{
    match e {
        EExpr::Col(i) => *i < n,
        EExpr::Lit(_) => true,
        EExpr::Neg { kind, arg } => expr_short(arg, n),
        EExpr::Arith { op, kind, a, b } => expr_short(a, n) && expr_short(b, n),
        EExpr::Cast { cast, arg } => expr_short(arg, n),
        EExpr::AddInterval { arg, .. } => expr_short(arg, n),
        EExpr::Call { f, args } => exprs_short(args, n),
        EExpr::If { cond, then_e, else_e } => pred_short(cond, n) && expr_short(then_e, n) && expr_short(else_e, n),
        EExpr::Subquery(q) => false,
    }
}

pub fn exprs_short(es: &Vec<EExpr>, n: usize) -> (r: bool)
    ensures r ==> eshorts(view_exprs(es@), n as nat),
    decreases es, 1nat,
{
    let ghost ves = view_exprs(es@);
    proof {
        lemma_view_exprs_index(es@);
        assert(ves.take(0) =~= Seq::<Expr>::empty());
    }
    let ne = es.len();
    let mut i: usize = 0;
    while i < ne
        invariant
            ne == es@.len(),
            i <= ne,
            ves == view_exprs(es@),
            ves.len() == ne,
            forall|j: int| 0 <= j < ne ==> #[trigger] ves[j] == view_expr(es@[j]),
            eshorts(ves.take(i as int), n as nat),
        decreases ne - i,
    {
        if !expr_short(&es[i], n) {
            return false;
        }
        proof {
            let t = ves.take(i as int + 1);
            assert(t.drop_last() =~= ves.take(i as int));
            assert(t.last() == ves[i as int]);
        }
        i = i + 1;
    }
    proof {
        assert(ves.take(ne as int) =~= ves);
    }
    true
}

pub fn pred_short(p: &EPred, n: usize) -> (r: bool)
    ensures r ==> pshort(view_pred(*p), n as nat),
    decreases p, 0nat,
{
    match p {
        EPred::Cmp { op, a, b } => expr_short(a, n) && expr_short(b, n),
        EPred::And(a, b) => pred_short(a, n) && pred_short(b, n),
        EPred::Or(a, b) => pred_short(a, n) && pred_short(b, n),
        EPred::Not(a) => pred_short(a, n),
        EPred::IsNull(e) => expr_short(e, n),
        EPred::OfBool(e) => expr_short(e, n),
        EPred::Exists(q) => false,
        EPred::AnyCmp { .. } => false,
    }
}

} // verus!
