//! An uncorrelated scalar MIN / MAX subquery over a derived table that the block already holds materialized (a
//! common table expression read twice: `FROM t, cte WHERE x = (SELECT MAX(col) FROM cte)`). The subquery's FROM is
//! the block input's leaf with its column references moved past the block's row (positions are absolute: the leaf
//! is evaluated in the block's context, the subquery in the context extended by the block's row), which
//! `implied_predicates::eq_query` recognizes structurally as `engine_link::remap::remap_query` through the identity of the context. By
//! `lemma_query_remap` the subquery's FROM has the leaf's rows, so the aggregate is computed over the materialized
//! input's column (a bag of those rows: MIN / MAX of exact values of one family do not depend on their order,
//! `engine_link::order_free`) instead of evaluating the derived table again.
use vstd::prelude::*;
use crate::spec::types::*;
use crate::spec::int::*;
use crate::spec::value::*;
use crate::spec::scalar::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::exec::ast::*;
use crate::engine_link::colmap::id_map;
use crate::engine_link::remap::*;
use crate::engine_link::classes::{VClass, ExprInfo, row_in, in_class, expr_info, comparable};
use crate::engine_link::classes_exec_ops::{const_class_exec, comparable_exec};
use crate::engine_link::classes_values::lemma_const_class;
use crate::engine_link::locality::query_reads;
use crate::agent::values::sql_values::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::subqueries::subquery_plans::{
    lemma_agg_one, agg_step, agg_final, null_ctx_ok, outer_reads, cmp_view, lemma_cmp_plan, total_info
};
use crate::spec::relation::{agg_value, agg_row, collect};
use crate::agent::planning::subquery_conjunct_plans::{SubEntry, entry_total, sub_entry_ok};
use crate::agent::planning::implied_predicates::eq_query;

verus! {

// ------------------------------------------------------------------------------------------- small enums

// ------------------------------------------------------------------------------------------- remapped equality

// ------------------------------------------------------------------------------------------- the plan

/// The block's first inputs come from the leaves `leaves` (evaluated in the block's context).
pub open spec fn leaves_ok<'a, 'b>(db: Database, env: &Env<'a, 'b>, leaves: Seq<&'a EQuery>) -> bool {
    &&& leaves.len() <= env.inputs@.len()
    &&& forall|k: int| 0 <= k < leaves.len() ==> leaf_ok(db, svals_view(env.ctx@), view_query(*leaves[k]), #[trigger] &env.inputs@[k])
}

pub open spec fn col_vals(rows: Seq<Row>, j: int) -> Seq<Val> {
    rows.map_values(|r: Row| r[j])
}

proof fn lemma_leaf_rows(db: Database, x: Row, y: Row, lk: Query, lq: Query, c: nat, hi: nat, rows0: Seq<Row>)
    requires
        x.len() == c,
        y.len() == hi,
        c <= hi,
        forall|i: int| 0 <= i < c ==> #[trigger] x[i] == y[i],
        lq == remap_query(lk, id_map(c), hi),
        bag_ok(db, x, lk, rows0),
    ensures
        bag_ok(db, y, lq, rows0),
{
    hide(eval_query);
    let m = id_map(c);
    let rd = remap_reads(m, hi);
    assert(env_mapped(x, y, m, hi)) by {
        assert forall|i: int| 0 <= i < x.len() && crate::engine_link::locality::col_read_ok(i as nat, rd)
            implies #[trigger] x[i] == y[remap_col(m, hi, i as nat) as int] by {
            assert(remap_col(m, hi, i as nat) == i as nat);
        }
    }
    assert(reads_all(rd)) by {
        assert forall|i: nat| #[trigger] crate::engine_link::locality::col_read_ok(i, rd) by {
            if i < rd.n {
                assert(m[i as int] == i);
            }
        }
        assert forall|t: nat| #[trigger] crate::engine_link::remap::table_ok(t, rd) by {}
    }
    lemma_query_reads_all(lk, rd);
    lemma_query_remap(db, x, y, lk, m, hi);
}

#[verifier::spinoff_prover]
proof fn lemma_agg_bag(db: Database, y: Row, lq: Query, hi: nat, ag: Agg, j: nat, rows0: Seq<Row>, w: nat, v: Val)
    requires
        y.len() == hi,
        bag_ok(db, y, lq, rows0),
        forall|i: int| 0 <= i < rows0.len() ==> (#[trigger] rows0[i]).len() == w,
        j < w,
        ag == Agg::Max(Expr::Col(hi + j)) || ag == Agg::Min(Expr::Col(hi + j)),
        crate::engine_link::order_free::agg_order_free(ag, col_vals(rows0, j as int)),
        agg_value(ag, col_vals(rows0, j as int)) == Ok::<Val, SqlError>(v),
    ensures
        eval_query(db, y, Query::Aggregate { aggs: seq![ag], input: Box::new(lq) }) == Ok::<Relation, SqlError>(seq![seq![v]]),
{
    hide(eval_query);
    let t = eval_query(db, y, lq)->Ok_0;
    t.to_multiset_ensures();
    rows0.to_multiset_ensures();
    // Every row of the query has width `w`.
    assert forall|i: int| 0 <= i < t.len() implies (#[trigger] t[i]).len() == w by {
        assert(t.contains(t[i]));
        assert(t.to_multiset().count(t[i]) > 0);
        assert(rows0.to_multiset().count(t[i]) > 0);
        assert(rows0.contains(t[i]));
        let i2 = choose|i2: int| 0 <= i2 < rows0.len() && rows0[i2] == t[i];
        assert(rows0[i2].len() == w);
    }
    let vt = col_vals(t, j as int);
    let args = vt.map_values(|z: Val| seq![z]);
    let ars = crate::exec::relational::domain::agg_args_results(db, y, t, seq![ag]);
    assert forall|i: int| 0 <= i < ars.len() implies #[trigger] ars[i] == Ok::<Row, SqlError>(args[i]) by {
        let env = y + t[i];
        assert(env[(hi + j) as int] == t[i][j as int]);
        assert(agg_arg(db, env, ag) == Ok::<Val, SqlError>(t[i][j as int]));
        let rs1 = agg_arg_results(db, env, seq![ag]);
        assert(rs1[0] == Ok::<Val, SqlError>(t[i][j as int]));
        crate::bridge::collect::lemma_collect_all(rs1, seq![t[i][j as int]]);
        assert(args[i] == seq![vt[i]]);
    }
    crate::bridge::collect::lemma_collect_all(ars, args);
    // The aggregate does not depend on the order of the values.
    crate::engine_link::bag::lemma_map_bag(rows0, t, |r: Row| r[j as int]);
    assert(col_vals(rows0, j as int) =~= rows0.map_values(|r: Row| r[j as int]));
    assert(vt =~= t.map_values(|r: Row| r[j as int]));
    crate::engine_link::order_free::lemma_agg_value_bag(ag, col_vals(rows0, j as int), vt);
    lemma_agg_one(ag, vt, v);
    crate::engine_link::ops::lemma_eval_op(db, y, Query::Aggregate { aggs: seq![ag], input: Box::new(lq) });
}

/// `sv` is the value of aggregate `agg` (MIN or MAX) over column `j` of `m0`, which is order free (opaque: its
/// quantifiers are revealed only where `lemma_reuse_plan` needs them).
#[verifier::opaque]
pub open spec fn col_agg_ok<'a>(agg: EAgg, m0: &MRel<'a>, j: usize, sv: SVal<'a>) -> bool {
    &&& crate::engine_link::order_free::agg_order_free(view_agg(agg), col_vals(mrel_rows(m0), j as int))
    &&& agg_value(view_agg(agg), col_vals(mrel_rows(m0), j as int)) == Ok::<Val, SqlError>(sv@)
}

/// MIN / MAX over column `j` of a materialized relation (`None`: not computed here, or values whose order may
/// matter): the value, order-free over the column.
fn col_agg<'a>(agg: &EAgg, m0: &MRel<'a>, j: usize) -> (r: Option<SVal<'a>>)
    requires
        mrel_wf(m0),
        j < m0.width,
        view_agg(*agg) is Max || view_agg(*agg) is Min,
    ensures
        r matches Some(sv) ==> sval_ok(sv) && col_agg_ok(*agg, m0, j, sv),
{
    reveal(col_agg_ok);
    let ghost rows0 = mrel_rows(m0);
    let ghost ag = view_agg(*agg);
    let colv: &Vec<SVal<'a>> = &m0.cols[j];
    let n = m0.len;
    proof { assert(colv@.len() == n); }
    let mut cnt: i64 = 0;
    let mut s: i128 = 0;
    let mut scl: u32 = 0;
    let mut ext: SVal<'a> = SVal::Null;
    let ghost mut vs: Seq<Val> = Seq::empty();
    let mut fam: u8 = 0;
    let mut fsc: u32 = 0;
    proof {
        assert(crate::spec::relation::num_sum(Seq::<Val>::empty()) == (0int, 0nat));
        assert(col_vals(rows0.take(0), j as int) =~= Seq::<Val>::empty());
    }
    let mut r: usize = 0;
    while r < n
        invariant
            mrel_wf(m0),
            j < m0.width,
            *colv == m0.cols@[j as int],
            n == m0.len,
            colv@.len() == n,
            rows0 == mrel_rows(m0),
            ag == view_agg(*agg),
            r <= n,
            vs == col_vals(rows0.take(r as int), j as int),
            crate::agent::aggregation::general_group_by::cell_rel(ag, cnt as int, s as int, ext@, scl as int, vs),
            cnt >= 0,
            sval_ok(ext),
            fam == 0 || fam == 1 || fam == 2 || fam == 3 || fam == 255,
            crate::agent::subqueries::indexed_correlated_aggregates::fam_ok(vs, fam, fsc),
            fam == 0 ==> forall|i: int| 0 <= i < vs.len() ==> (#[trigger] vs[i]) is Null,
        decreases n - r,
    {
        let v = colv[r];
        proof { assert(sval_ok(m0.cols@[j as int]@[r as int])); }
        let ghost fam0 = fam;
        let ghost fsc0 = fsc;
        let (f2, s2) = match v {
            SVal::Null => (fam, fsc),
            SVal::Int(_) => (1u8, 0u32),
            SVal::Date(_) => (2u8, 0u32),
            SVal::Num(_, sc) => (3u8, sc),
            _ => (255u8, 0u32),
        };
        match v {
            SVal::Null => {},
            _ => {
                if fam != 0 && (f2 != fam || s2 != fsc) {
                    fam = 255;
                } else {
                    fam = f2;
                    fsc = s2;
                }
            },
        }
        let (c2n, sn, sc2, x2) = match agg_step(agg, cnt, s, scl, ext, v, Ghost(vs)) {
            Some(st) => st,
            None => { return None; },
        };
        proof {
            crate::agent::subqueries::indexed_correlated_aggregates::lemma_fam_push(vs, v@, fam0, fsc0, fam, fsc);
            assert(rows0.take(r as int + 1) =~= rows0.take(r as int).push(rows0[r as int]));
            assert(rows0[r as int][j as int] == v@);
            assert(col_vals(rows0.take(r as int + 1), j as int) =~= vs.push(v@));
            vs = vs.push(v@);
        }
        cnt = c2n;
        s = sn;
        scl = sc2;
        ext = x2;
        r = r + 1;
    }
    proof {
        assert(rows0.take(n as int) =~= rows0);
    }
    // MIN / MAX of values of one family do not depend on their order.
    if fam == 255 {
        return None;
    }
    proof {
        crate::agent::subqueries::indexed_correlated_aggregates::lemma_fam_order_free(vs, fam, fsc);
    }
    let sv = agg_final(agg, cnt, s, scl, ext, Ghost(vs))?;
    Some(sv)
}

/// The materialized input `k` whose leaf the subquery's FROM `lq` is (moved past the block's row).
fn find_leaf<'a, 'b>(env: &Env<'a, 'b>, lq: &EQuery, leaves: &Vec<&'a EQuery>, c: usize, hi: usize) -> (r: Option<usize>)
    requires leaves@.len() <= env.inputs@.len(),
    ensures
        r matches Some(k) ==> k < leaves@.len() && env.inputs@[k as int] is Mat
            && view_query(*lq) == remap_query(view_query(*leaves@[k as int]), id_map(c as nat), hi as nat),
{
    let nl = leaves.len();
    let mut k: usize = 0;
    while k < nl
        invariant
            nl == leaves@.len(),
            leaves@.len() <= env.inputs@.len(),
            k <= nl,
        decreases nl - k,
    {
        let is_mat = match &env.inputs[k] {
            Input::Mat(_) => true,
            Input::Base(_) => false,
        };
        if is_mat && eq_query(leaves[k], lq, c, hi) {
            return Some(k);
        }
        k = k + 1;
    }
    None
}

/// The plan's meaning: the subquery has the computed value, so the comparison plan answers the conjunct.
#[verifier::spinoff_prover]
proof fn lemma_reuse_plan<'a, 'b>(db: Database, env: &Env<'a, 'b>, ctx2: Seq<SVal<'a>>, cls: Seq<VClass>, op: CmpOp,
    a: &'a EExpr, q: Query, lk: Query, lq: Query, flip: bool, info: ExprInfo, m0: &MRel<'a>, j: nat, ag: Agg,
    m: &MRel<'a>, sv: SVal<'a>, cc: VClass)
    requires
        env_ok(env, db),
        null_ctx_ok(env, ctx2),
        query_reads(q, outer_reads(env)),
        forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==> #[trigger] row_in(env_row(db, env, tup), cls),
        expr_info(db.schema, cls, view_expr(*a)) == Some(info),
        info.errs is Never,
        in_class(sv@, cc),
        if flip { comparable(cc.kind, info.cls.kind) } else { comparable(info.cls.kind, cc.kind) },
        mrel_wf(m0),
        bag_ok(db, svals_view(env.ctx@), lk, mrel_rows(m0)),
        lq == remap_query(lk, id_map(env.ctx@.len() as nat), ctx2.len() as nat),
        j < m0.width,
        ag == Agg::Max(Expr::Col(ctx2.len() + j)) || ag == Agg::Min(Expr::Col(ctx2.len() + j)),
        q == (Query::Aggregate { aggs: seq![ag], input: Box::new(lq) }),
        crate::engine_link::order_free::agg_order_free(ag, col_vals(mrel_rows(m0), j as int)),
        agg_value(ag, col_vals(mrel_rows(m0), j as int)) == Ok::<Val, SqlError>(sv@),
        mrel_wf(m),
        m.len == 1 && m.width == 1 && m.cols@[0]@[0] == sv,
    ensures
        sub_entry_ok(db, env, cmp_view(op, view_expr(*a), q, flip), SubEntry::CmpConst { op, e: a, c: sv, flip }),
        entry_total(db, env, cmp_view(op, view_expr(*a), q, flip), SubEntry::CmpConst { op, e: a, c: sv, flip }),
{
    let xr = svals_view(env.ctx@);
    let yr = svals_view(ctx2);
    let c = env.ctx@.len() as nat;
    let hi = ctx2.len() as nat;
    let rows0 = mrel_rows(m0);
    assert forall|i: int| 0 <= i < c implies #[trigger] xr[i] == yr[i] by {}
    assert forall|i: int| 0 <= i < rows0.len() implies (#[trigger] rows0[i]).len() == m0.width by {}
    lemma_leaf_rows(db, xr, yr, lk, lq, c, hi, rows0);
    lemma_agg_bag(db, yr, lq, hi, ag, j, rows0, m0.width as nat, sv@);
    assert(mrel_rows(m) =~= seq![seq![sv@]]) by {
        assert(mrel_row(m, 0) =~= seq![sv@]);
    }
    assert(bag_ok(db, yr, q, mrel_rows(m)));
    lemma_cmp_plan(db, env, ctx2, cls, op, a, q, flip, info, m, sv, cc);
}

/// The subquery `q` is one MIN / MAX of position `x` over `lq`.
fn agg_shape<'a>(q: &'a EQuery) -> (r: Option<(&'a EAgg, &'a EQuery, usize)>)
    ensures
        r matches Some((agg, lq, x)) ==> (view_agg(*agg) == Agg::Max(Expr::Col(x as nat)) || view_agg(*agg) == Agg::Min(Expr::Col(x as nat)))
            && view_query(*q) == (Query::Aggregate { aggs: seq![view_agg(*agg)], input: Box::new(view_query(*lq)) }),
{
    match q {
        EQuery::Aggregate { aggs, input } => {
            if aggs.len() != 1 {
                return None;
            }
            let agg = &aggs[0];
            let lq: &'a EQuery = &**input;
            proof {
                assert(view_aggs(aggs@) =~= seq![view_agg(*agg)]);
                assert(view_query(*q) == (Query::Aggregate { aggs: view_aggs(aggs@), input: Box::new(view_query(*lq)) }));
            }
            let (e, is_max): (&'a EExpr, bool) = match agg {
                EAgg::Max(e) => (e, true),
                EAgg::Min(e) => (e, false),
                _ => { return None; },
            };
            proof {
                assert(is_max ==> view_agg(*agg) == Agg::Max(view_expr(*e)));
                assert(!is_max ==> view_agg(*agg) == Agg::Min(view_expr(*e)));
            }
            match e {
                EExpr::Col(x) => {
                    proof { assert(view_expr(*e) == Expr::Col(*x as nat)); }
                    Some((agg, lq, *x))
                },
                _ => None,
            }
        },
        _ => None,
    }
}

fn single_mrel<'a>(sv: SVal<'a>) -> (m: MRel<'a>)
    requires sval_ok(sv),
    ensures
        mrel_wf(&m),
        m.width == 1,
        m.len == 1,
        m.cols@[0]@ == seq![sv],
{
    let mut col1: Vec<SVal<'a>> = Vec::new();
    col1.push(sv);
    let mut cols: Vec<Vec<SVal<'a>>> = Vec::new();
    cols.push(col1);
    let m = MRel { width: 1, len: 1, cols };
    proof {
        assert(m.cols@[0]@ =~= seq![sv]);
    }
    m
}

/// The comparison `a op (SELECT MIN|MAX(col) FROM cte)` (`flip`: mirrored) when the block holds `cte` materialized
/// (`Plain` otherwise).
#[verifier::spinoff_prover]
pub fn plan_cmp_reuse<'a, 'b>(env: &Env<'a, 'b>, op: CmpOp, a: &'a EExpr, q: &'a EQuery, flip: bool, ctx2: &Vec<SVal<'a>>,
    cls: &Vec<VClass>, leaves: &Vec<&'a EQuery>, Ghost(db): Ghost<Database>, Ghost(p): Ghost<Pred>) -> (r: SubEntry<'a>)
    requires
        env_ok(env, db),
        null_ctx_ok(env, ctx2@),
        query_reads(view_query(*q), outer_reads(env)),
        forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==> #[trigger] row_in(env_row(db, env, tup), cls@),
        p == cmp_view(op, view_expr(*a), view_query(*q), flip),
        leaves_ok(db, env, leaves@),
    ensures
        sub_entry_ok(db, env, p, r),
        entry_total(db, env, p, r),
{
    hide(crate::agent::storage_access::base_tables::tcol_wf);
    hide(crate::agent::storage_access::base_tables::tcol_value);
    hide(eval_query);
    hide(eval_expr);
    let c = env.ctx.len();
    let hi = ctx2.len();
    let (agg, lq, x) = match agg_shape(q) {
        Some(t) => t,
        None => { return SubEntry::Plain; },
    };
    if x < hi {
        return SubEntry::Plain;
    }
    let j = x - hi;
    let k = match find_leaf(env, lq, leaves, c, hi) {
        Some(k) => k,
        None => { return SubEntry::Plain; },
    };
    reuse_tail(env, op, a, q, flip, ctx2, cls, leaves, agg, lq, x, hi, k, Ghost(db), Ghost(p))
}

/// `plan_cmp_reuse` once the subquery's shape (`agg` over `lq`, column `x`) and its leaf `k` are found.
#[verifier::spinoff_prover]
fn reuse_tail<'a, 'b>(env: &Env<'a, 'b>, op: CmpOp, a: &'a EExpr, q: &'a EQuery, flip: bool, ctx2: &Vec<SVal<'a>>,
    cls: &Vec<VClass>, leaves: &Vec<&'a EQuery>, agg: &'a EAgg, lq: &'a EQuery, x: usize, hi: usize, k: usize,
    Ghost(db): Ghost<Database>, Ghost(p): Ghost<Pred>) -> (r: SubEntry<'a>)
    requires
        env_ok(env, db),
        null_ctx_ok(env, ctx2@),
        query_reads(view_query(*q), outer_reads(env)),
        forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==> #[trigger] row_in(env_row(db, env, tup), cls@),
        p == cmp_view(op, view_expr(*a), view_query(*q), flip),
        leaves_ok(db, env, leaves@),
        hi == ctx2@.len(),
        hi <= x,
        view_agg(*agg) == Agg::Max(Expr::Col(x as nat)) || view_agg(*agg) == Agg::Min(Expr::Col(x as nat)),
        view_query(*q) == (Query::Aggregate { aggs: seq![view_agg(*agg)], input: Box::new(view_query(*lq)) }),
        k < leaves@.len(),
        env.inputs@[k as int] is Mat,
        view_query(*lq) == remap_query(view_query(*leaves@[k as int]), id_map(env.ctx@.len() as nat), hi as nat),
    ensures
        sub_entry_ok(db, env, p, r),
        entry_total(db, env, p, r),
{
    hide(crate::agent::storage_access::base_tables::tcol_wf);
    hide(crate::agent::storage_access::base_tables::tcol_value);
    hide(eval_query);
    hide(eval_expr);
    hide(mrel_rows);
    hide(col_vals);
    hide(id_map);
    hide(remap_query);
    let j = x - hi;
    let m0: &MRel<'a> = match &env.inputs[k] {
        Input::Mat(m0) => m0,
        Input::Base(_) => { return SubEntry::Plain; },
    };
    proof {
        assert(mrel_wf(m0) && bag_ok(db, svals_view(env.ctx@), view_query(*leaves@[k as int]), mrel_rows(m0))) by {
            assert(inputs_wf(db, env.inputs@));
            assert(input_wf(db, &env.inputs@[k as int]));
            assert(leaf_ok(db, svals_view(env.ctx@), view_query(*leaves@[k as int]), &env.inputs@[k as int]));
        }
    }
    if j >= m0.width {
        return SubEntry::Plain;
    }
    let info = match total_info(cls, a) {
        Some(i) => i,
        None => { return SubEntry::Plain; },
    };
    let sv = match col_agg(agg, m0, j) {
        Some(sv) => sv,
        None => { return SubEntry::Plain; },
    };
    let cc = match const_class_exec(&to_eval(sv)) {
        Some(cc) => cc,
        None => { return SubEntry::Plain; },
    };
    let okc = if flip { comparable_exec(cc.kind, info.cls.kind) } else { comparable_exec(info.cls.kind, cc.kind) };
    if !okc {
        return SubEntry::Plain;
    }
    let m = single_mrel(sv);
    proof {
        let ag = view_agg(*agg);
        assert(ag == Agg::Max(Expr::Col((hi + j) as nat)) || ag == Agg::Min(Expr::Col((hi + j) as nat)));
        lemma_const_class(sv@);
        let e = SubEntry::CmpConst { op, e: a, c: sv, flip };
        assert(sub_entry_ok(db, env, p, e) && entry_total(db, env, p, e)) by {
            reveal(col_agg_ok);
            lemma_reuse_plan(db, env, ctx2@, cls@, op, a, view_query(*q), view_query(*leaves@[k as int]), view_query(*lq), flip,
                info, m0, j as nat, ag, &m, sv, cc);
        }
    }
    SubEntry::CmpConst { op, e: a, c: sv, flip }
}

} // verus!
