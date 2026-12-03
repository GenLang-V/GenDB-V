//! Parallel GROUP BY / aggregation whose aggregates are one `COUNT(DISTINCT e)` among plain ones (COUNT(*), COUNT,
//! SUM, AVG of compiled arguments), over the tuple list of a FROM block, without hashing.
//!
//! The plain aggregates accumulate as in `computed_key_group_by::dgroup` (`run_acc` over a plan `p` whose distinct slot `jd` is a
//! COUNT(*) placeholder), the distinct count as in `count_distinct_by_sorting::cdgroup` (`run_cd` over a plan with the same keys, lows
//! and radices and no aggregates, so both give every tuple the same dense group index: `lemma_gidx_same`). The calling
//! thread builds one row per group with rows: the key row from a member, each plain aggregate from its accumulators
//! (`fin_value`), the distinct slot from the group's distinct count, which is SQLSpec's number of distinct values of
//! the group's argument column (`lemma_cd_value`: the size of its value set). The argument rows of the tuples are the
//! plan's argument rows with the distinct argument's value in slot `jd` (`mrow`, `lemma_mlist`).
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::spec::relation::*;
use crate::spec::equality::*;
use crate::spec::int::*;
use crate::exec::ast::*;
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS};
use crate::gendb_entry::work::filled;
use crate::agent::values::sql_values::*;
use crate::agent::storage_access::base_tables::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::expressions::compiled_expressions::{
    VLeaf, AExpr, leaves_ok, ax_wf, ax_typed, acompiled, NExpr, NTy, nx_clone, ax_spec, nx_spec, nx_wf
};
use crate::agent::expressions::block_evaluation::kf_span;
use crate::agent::aggregation::dense::computed_key_group_by::{
    agg_op, agg_expr, compile_agg1, GPlan, kcompiled, arow, gidx, keys_good, krow, digs, rads, plan_wf, good, aval,
    lemma_full, checks_good, all_good, kf_tag, lemma_kf_rng, lemma_kf_tag, compile_key, kfs_clone, kf_clone, key_ranges,
    make_radices, radseq, build_plan, compile_keys, run_acc, acc_ok, ing, kf_eval, kf_value, lemma_key_match,
    lemma_dcell_prefix, lemma_gcnt_bound, gcnt, gsum, gmsc, fin_value, lemma_digs_ok, lemma_gcnt_pos, lemma_members_all
};
use crate::agent::aggregation::count_distinct::count_distinct_by_sorting::{
    CPlan, dval, cgood, cplan_wf, vals_set, vset, kf_nnx, lemma_kf_dec_nonnull, lemma_dvals_len, XMAX, kx_nn_exec,
    run_cd, bok, lemma_vset_finite
};
use crate::agent::aggregation::general_group_by::{
    vals_tagged, rows_tagged, keys_of, gargs_of, args_of, lemma_members_step, lemma_column_push, lemma_dvals_count,
    lemma_tagged_exact, lemma_grid
};
use crate::engine_link::order_free::*;
use crate::engine_link::congruence::{group_key, group_args};
use crate::bridge::collect::lemma_collect_all;
use crate::exec::relational::domain::agg_value_results;
use crate::agent::aggregation::dense::dense_group_by::{lemma_group_link, cix};
use crate::agent::relations::tuple_lists::{ids_tuple, ids_len_ok, load_tuple};
use crate::agent::values::sql_values::has_tag;
use crate::agent::expressions::key_expressions::{KFn, kf_int, kf_wf};

verus! {

// =========================================================================================== compiling

/// The slot of the first `COUNT(DISTINCT e)` among the aggregates, and `e` (`None`: there is none).
pub fn distinct_slot<'q>(aggs: &'q Vec<EAgg>) -> (r: Option<(usize, &'q EExpr)>)
    ensures
        r matches Some((jd, e)) ==> jd < aggs@.len()
            && view_agg(aggs@[jd as int]) == Agg::DistinctAgg(Box::new(Agg::Count(view_expr(*e)))),
{
    let na = aggs.len();
    let mut j: usize = 0;
    while j < na
        invariant na == aggs@.len(), j <= na,
        decreases na - j,
    {
        match &aggs[j] {
            EAgg::DistinctAgg(inner) => match &**inner {
                EAgg::Count(e) => {
                    proof {
                        reveal_with_fuel(view_agg, 2);
                    }
                    return Some((j, e));
                },
                _ => {},
            },
            _ => {},
        }
        j = j + 1;
    }
    None
}

/// The aggregates but slot `jd` as in `computed_key_group_by::compile_aggs`; slot `jd` a COUNT(*) placeholder.
pub fn compile_mixed<'a>(aggs: &Vec<EAgg>, jd: usize, lv: &Vec<VLeaf<'a>>, Ghost(db): Ghost<Database>,
    Ghost(dom): Ghost<spec_fn(Seq<u32>) -> bool>, Ghost(rowf): Ghost<spec_fn(Seq<u32>) -> Row>)
    -> (r: Option<(Vec<u8>, Vec<AExpr>, Vec<u32>)>)
    requires leaves_ok(dom, rowf, lv@), jd < aggs@.len(),
    ensures
        r matches Some((ops, args, sc)) ==> {
            &&& ops@.len() == aggs@.len()
            &&& args@.len() == aggs@.len()
            &&& sc@.len() == aggs@.len()
            &&& ops@[jd as int] == 0
            &&& forall|j: int| 0 <= j < aggs@.len() && j != jd ==> #[trigger] agg_op(view_agg(aggs@[j]), ops@[j])
            &&& forall|j: int| 0 <= j < aggs@.len() ==> #[trigger] ops@[j] <= 3
            &&& forall|j: int| 0 <= j < aggs@.len() ==> ax_wf(#[trigger] args@[j])
            &&& forall|j: int| 0 <= j < aggs@.len() && ops@[j] == 2 ==> ax_typed(#[trigger] args@[j], false, 0)
            &&& forall|j: int| 0 <= j < aggs@.len() && ops@[j] == 3 ==> ax_typed(#[trigger] args@[j], true, sc@[j] as nat) && sc@[j] <= 38
            &&& forall|j: int| 0 <= j < aggs@.len() ==> #[trigger] sc@[j] <= 38
            &&& forall|j: int| 0 <= j < aggs@.len() && j != jd && ops@[j] != 0 ==>
                    #[trigger] acompiled(db, dom, rowf, agg_expr(view_agg(aggs@[j])), args@[j])
        },
{
    let na = aggs.len();
    let mut ops: Vec<u8> = Vec::with_capacity(na);
    let mut args: Vec<AExpr> = Vec::with_capacity(na);
    let mut sc: Vec<u32> = Vec::with_capacity(na);
    let mut j: usize = 0;
    while j < na
        invariant
            leaves_ok(dom, rowf, lv@),
            na == aggs@.len(),
            jd < na,
            j <= na,
            ops@.len() == j,
            args@.len() == j,
            sc@.len() == j,
            jd < j ==> ops@[jd as int] == 0,
            forall|q: int| 0 <= q < j && q != jd ==> #[trigger] agg_op(view_agg(aggs@[q]), ops@[q]),
            forall|q: int| 0 <= q < j ==> #[trigger] ops@[q] <= 3,
            forall|q: int| 0 <= q < j ==> ax_wf(#[trigger] args@[q]),
            forall|q: int| 0 <= q < j && ops@[q] == 2 ==> ax_typed(#[trigger] args@[q], false, 0),
            forall|q: int| 0 <= q < j && ops@[q] == 3 ==> ax_typed(#[trigger] args@[q], true, sc@[q] as nat) && sc@[q] <= 38,
            forall|q: int| 0 <= q < j ==> #[trigger] sc@[q] <= 38,
            forall|q: int| 0 <= q < j && q != jd && ops@[q] != 0 ==>
                #[trigger] acompiled(db, dom, rowf, agg_expr(view_agg(aggs@[q])), args@[q]),
        decreases na - j,
    {
        let (op, a, s) = if j == jd {
            (0u8, AExpr::N(NExpr::Const(0), NTy::Int), 0u32)
        } else {
            let (op, a, s) = compile_agg1(&aggs[j], lv, false, Ghost(db), Ghost(dom), Ghost(rowf))?;
            proof {
                assert(agg_op(view_agg(aggs@[j as int]), op));
            }
            (op, a, s)
        };
        let ghost ga = a;
        ops.push(op);
        args.push(a);
        sc.push(s);
        proof {
            assert(ops@[j as int] == op && args@[j as int] == ga && sc@[j as int] == s);
        }
        j = j + 1;
    }
    Some((ops, args, sc))
}

fn nxs_clone(v: &Vec<NExpr>) -> (r: Vec<NExpr>)
    ensures r@ == v@,
{
    let n = v.len();
    let mut out: Vec<NExpr> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant n == v@.len(), i <= n, out@ == v@.subrange(0, i as int),
        decreases n - i,
    {
        out.push(nx_clone(&v[i]));
        i = i + 1;
        proof { assert(out@ =~= v@.subrange(0, i as int)); }
    }
    proof { assert(v@.subrange(0, n as int) =~= v@); }
    out
}

pub fn i128s_clone(v: &Vec<i128>) -> (r: Vec<i128>)
    ensures r@ == v@,
{
    let n = v.len();
    let mut out: Vec<i128> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant n == v@.len(), i <= n, out@ == v@.subrange(0, i as int),
        decreases n - i,
    {
        out.push(v[i]);
        i = i + 1;
        proof { assert(out@ =~= v@.subrange(0, i as int)); }
    }
    proof { assert(v@.subrange(0, n as int) =~= v@); }
    out
}

pub fn usizes_clone(v: &Vec<usize>) -> (r: Vec<usize>)
    ensures r@ == v@,
{
    let n = v.len();
    let mut out: Vec<usize> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant n == v@.len(), i <= n, out@ == v@.subrange(0, i as int),
        decreases n - i,
    {
        out.push(v[i]);
        i = i + 1;
        proof { assert(out@ =~= v@.subrange(0, i as int)); }
    }
    proof { assert(v@.subrange(0, n as int) =~= v@); }
    out
}

// =========================================================================================== meaning

/// The plan `p` computes the keys and the aggregates but slot `jd`; slot `jd` is `COUNT(DISTINCT ex)` whose
/// argument the distinct plan's key computes.
pub open spec fn mbinds(db: Database, dom: spec_fn(Seq<u32>) -> bool, rowf: spec_fn(Seq<u32>) -> Row, p: GPlan, kv: Seq<Expr>,
    av: Seq<Agg>, jd: int, cp: CPlan, ex: Expr) -> bool {
    &&& kv.len() == p.nk
    &&& av.len() == p.na
    &&& 0 <= jd < p.na
    &&& p.ops@[jd] == 0
    &&& av[jd] == Agg::DistinctAgg(Box::new(Agg::Count(ex)))
    &&& kcompiled(db, dom, rowf, ex, cp.kx)
    &&& forall|i: int| 0 <= i < p.nk ==> #[trigger] kcompiled(db, dom, rowf, kv[i], p.keys@[i])
    &&& forall|j: int| 0 <= j < p.na && j != jd ==> #[trigger] agg_op(av[j], p.ops@[j])
    &&& forall|j: int| 0 <= j < p.na && j != jd && p.ops@[j] != 0 ==> #[trigger] acompiled(db, dom, rowf, agg_expr(av[j]), p.args@[j])
}

pub open spec fn mrow(p: GPlan, cp: CPlan, jd: int, t: Seq<u32>) -> Row {
    arow(p, t).update(jd, dval(cp, t))
}

pub proof fn lemma_gidx_same(p0: GPlan, p1: GPlan, t: Seq<u32>)
    requires p0.nk == p1.nk, p0.keys@ == p1.keys@, p0.lo@ == p1.lo@, p0.rad@ == p1.rad@,
    ensures
        gidx(p0, t) == gidx(p1, t),
        keys_good(p0, t) == keys_good(p1, t),
        krow(p0, t) == krow(p1, t),
{
    assert(digs(p0, t) =~= digs(p1, t));
    assert(rads(p0) =~= rads(p1));
    assert(krow(p0, t) =~= krow(p1, t));
}

pub proof fn lemma_mrow_sem(db: Database, dom: spec_fn(Seq<u32>) -> bool, rowf: spec_fn(Seq<u32>) -> Row, p: GPlan, kv: Seq<Expr>,
    av: Seq<Agg>, jd: int, cp: CPlan, ex: Expr, t: Seq<u32>)
    requires plan_wf(p), mbinds(db, dom, rowf, p, kv, av, jd, cp, ex), dom(t), good(p, t), kf_int(cp.kx, t) is Some,
    ensures
        group_input(db, rowf(t), kv, av) == Ok::<(Row, Row), SqlError>((krow(p, t), mrow(p, cp, jd, t))),
        agg_args(db, rowf(t), av) == Ok::<Row, SqlError>(mrow(p, cp, jd, t)),
{
    let row = rowf(t);
    let kr = krow(p, t);
    assert forall|i: int| 0 <= i < kv.len() implies #[trigger] eval_expr(db, row, kv[i]) == Ok::<Val, SqlError>(kr[i]) by {
        assert(kf_int(p.keys@[i], t) is Some);
        assert(kcompiled(db, dom, rowf, kv[i], p.keys@[i]));
    }
    crate::agent::relations::sources::lemma_exprs_each(db, row, kv, kr);
    let ar = mrow(p, cp, jd, t);
    let rs = agg_arg_results(db, row, av);
    lemma_agg_arg_results_index(db, row, av);
    assert forall|j: int| 0 <= j < rs.len() implies #[trigger] rs[j] == Ok::<Val, SqlError>(ar[j]) by {
        if j == jd {
            assert(agg_arg(db, row, av[j]) == agg_arg(db, row, Agg::Count(ex)));
            assert(eval_expr(db, row, ex) == Ok::<Val, SqlError>(dval(cp, t)));
        } else {
            assert(ar[j] == aval(p, j, t));
            assert(agg_op(av[j], p.ops@[j]));
            if p.ops@[j] != 0 {
                assert(ax_spec(p.args@[j], t) is Some);
                assert(acompiled(db, dom, rowf, agg_expr(av[j]), p.args@[j]));
            }
        }
    }
    lemma_collect_all(rs, ar);
}

#[verifier::spinoff_prover]
pub proof fn lemma_mone<'a>(db: Database, inputs: Seq<Input<'a>>, c: Row, rows: Seq<Row>, kv: Seq<Expr>, av: Seq<Agg>,
    dom: spec_fn(Seq<u32>) -> bool, rowf: spec_fn(Seq<u32>) -> Row, p: GPlan, jd: int, cp: CPlan, ex: Expr, iv: Seq<Vec<u32>>,
    checks: Seq<NExpr>, q: int)
    requires
        plan_wf(p),
        p.checks@ == checks,
        mbinds(db, dom, rowf, p, kv, av, jd, cp, ex),
        0 <= q < rows.len(),
        good(p, ids_tuple(iv, q)),
        kf_int(cp.kx, ids_tuple(iv, q)) is Some,
        tuple_ok(db, inputs, ids_tuple(iv, q)),
        forall|t: Seq<u32>| #![trigger dom(t)] full_tuple(db, inputs, t)
            && (forall|x: int| 0 <= x < checks.len() ==> #[trigger] nx_spec(checks[x], t) is Some) ==> dom(t),
        c + rows[q] == rowf(ids_tuple(iv, q)),
    ensures
        full_tuple(db, inputs, ids_tuple(iv, q)),
        dom(ids_tuple(iv, q)),
        group_input(db, c + rows[q], kv, av) == Ok::<(Row, Row), SqlError>((krow(p, ids_tuple(iv, q)), mrow(p, cp, jd, ids_tuple(iv, q)))),
        agg_args(db, c + rows[q], av) == Ok::<Row, SqlError>(mrow(p, cp, jd, ids_tuple(iv, q))),
        keys_of(db, c, rows, kv, av)[q] == krow(p, ids_tuple(iv, q)),
        gargs_of(db, c, rows, kv, av)[q] == mrow(p, cp, jd, ids_tuple(iv, q)),
{
    let t = ids_tuple(iv, q);
    lemma_full(db, inputs, t);
    assert(checks_good(p, t));
    assert(forall|x: int| 0 <= x < checks.len() ==> #[trigger] nx_spec(checks[x], t) is Some);
    assert(dom(t));
    lemma_mrow_sem(db, dom, rowf, p, kv, av, jd, cp, ex, t);
    assert(keys_of(db, c, rows, kv, av)[q] == group_key(db, c, kv, av)(rows[q]));
    assert(gargs_of(db, c, rows, kv, av)[q] == group_args(db, c, kv, av)(rows[q]));
}

pub proof fn lemma_mlist<'a>(db: Database, inputs: Seq<Input<'a>>, c: Row, rows: Seq<Row>, kv: Seq<Expr>, av: Seq<Agg>,
    dom: spec_fn(Seq<u32>) -> bool, rowf: spec_fn(Seq<u32>) -> Row, p: GPlan, jd: int, cp: CPlan, ex: Expr, iv: Seq<Vec<u32>>,
    checks: Seq<NExpr>, n: int)
    requires
        plan_wf(p),
        p.checks@ == checks,
        mbinds(db, dom, rowf, p, kv, av, jd, cp, ex),
        rows.len() == n,
        all_good(p, iv, 0, n),
        forall|q: int| 0 <= q < n ==> #[trigger] cgood(cp, ids_tuple(iv, q)),
        forall|q: int| 0 <= q < n ==> tuple_ok(db, inputs, #[trigger] ids_tuple(iv, q)),
        forall|t: Seq<u32>| #![trigger dom(t)] full_tuple(db, inputs, t)
            && (forall|x: int| 0 <= x < checks.len() ==> #[trigger] nx_spec(checks[x], t) is Some) ==> dom(t),
        forall|q: int| 0 <= q < n ==> c + rows[q] == rowf(#[trigger] ids_tuple(iv, q)),
    ensures
        forall|q: int| 0 <= q < n ==> full_tuple(db, inputs, #[trigger] ids_tuple(iv, q)) && dom(ids_tuple(iv, q)),
        forall|q: int| 0 <= q < n ==> #[trigger] group_input(db, c + rows[q], kv, av)
            == Ok::<(Row, Row), SqlError>((krow(p, ids_tuple(iv, q)), mrow(p, cp, jd, ids_tuple(iv, q)))),
        forall|q: int| 0 <= q < n ==> #[trigger] agg_args(db, c + rows[q], av) == Ok::<Row, SqlError>(mrow(p, cp, jd, ids_tuple(iv, q))),
        keys_of(db, c, rows, kv, av).len() == n,
        gargs_of(db, c, rows, kv, av).len() == n,
        forall|q: int| 0 <= q < n ==> #[trigger] keys_of(db, c, rows, kv, av)[q] == krow(p, ids_tuple(iv, q)),
        forall|q: int| 0 <= q < n ==> #[trigger] gargs_of(db, c, rows, kv, av)[q] == mrow(p, cp, jd, ids_tuple(iv, q)),
{
    hide(group_input);
    hide(agg_args);
    assert forall|q: int| 0 <= q < n implies full_tuple(db, inputs, #[trigger] ids_tuple(iv, q)) && dom(ids_tuple(iv, q))
        && group_input(db, c + rows[q], kv, av) == Ok::<(Row, Row), SqlError>((krow(p, ids_tuple(iv, q)), mrow(p, cp, jd, ids_tuple(iv, q))))
        && agg_args(db, c + rows[q], av) == Ok::<Row, SqlError>(mrow(p, cp, jd, ids_tuple(iv, q)))
        && keys_of(db, c, rows, kv, av)[q] == krow(p, ids_tuple(iv, q))
        && gargs_of(db, c, rows, kv, av)[q] == mrow(p, cp, jd, ids_tuple(iv, q)) by {
        assert(good(p, ids_tuple(iv, q)));
        assert(cgood(cp, ids_tuple(iv, q)));
        lemma_mone(db, inputs, c, rows, kv, av, dom, rowf, p, jd, cp, ex, iv, checks, q);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_members_vset_j(c: CPlan, iv: Seq<Vec<u32>>, ks: Seq<Row>, gargs: Seq<Row>, kr: Row, g: int, j: int, q: int)
    requires
        cplan_wf(c),
        0 <= q <= ks.len(),
        ks.len() == gargs.len(),
        forall|r: int| 0 <= r < ks.len() ==> #[trigger] row_not_distinct(ks[r], kr) == (gidx(c.p, ids_tuple(iv, r)) == g),
        forall|r: int| 0 <= r < ks.len() ==> (#[trigger] gargs[r])[j] == dval(c, ids_tuple(iv, r)),
        forall|r: int| 0 <= r < ks.len() ==> #[trigger] cgood(c, ids_tuple(iv, r)),
    ensures
        vals_set(column(group_members(ks.take(q), gargs.take(q), kr), j)) == vset(c, iv, g, q),
        vals_tagged(column(group_members(ks.take(q), gargs.take(q), kr), j), kf_tag(c.kx)),
        forall|i: int| 0 <= i < column(group_members(ks.take(q), gargs.take(q), kr), j).len() ==>
            !(#[trigger] column(group_members(ks.take(q), gargs.take(q), kr), j)[i] is Null),
    decreases q,
{
    let col = column(group_members(ks.take(q), gargs.take(q), kr), j);
    if q == 0 {
        assert(ks.take(0) =~= Seq::<Row>::empty());
        assert(col =~= Seq::<Val>::empty());
    } else {
        lemma_members_vset_j(c, iv, ks, gargs, kr, g, j, q - 1);
        lemma_members_step(ks, gargs, q - 1, kr);
        let m0 = group_members(ks.take(q - 1), gargs.take(q - 1), kr);
        let c0 = column(m0, j);
        let t = ids_tuple(iv, q - 1);
        let v = dval(c, t);
        assert(cgood(c, t));
        lemma_kf_rng(c.kx, t);
        lemma_kf_tag(c.kx, kf_int(c.kx, t)->Some_0);
        assert(kf_nnx(c.kx, kf_int(c.kx, t)->Some_0));
        lemma_kf_dec_nonnull(c.kx, kf_int(c.kx, t)->Some_0);
        if row_not_distinct(ks[q - 1], kr) {
            lemma_column_push(m0, gargs[q - 1], j);
            assert(col =~= c0.push(v)) by {
                assert(gargs[q - 1][j] == v);
            }
            assert(c0.push(v).drop_last() =~= c0);
            assert(vals_set(col) == vals_set(c0).insert(v));
            assert forall|i: int| 0 <= i < col.len() implies has_tag(#[trigger] col[i], kf_tag(c.kx)) && !(col[i] is Null) by {
                if i < c0.len() { assert(col[i] == c0[i]); }
            }
        } else {
            assert(col =~= c0);
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_cd_value(cp: CPlan, iv: Seq<Vec<u32>>, ks: Seq<Row>, gargs: Seq<Row>, kr: Row, g: int, n: int, ex: Expr,
    a: Agg, j: int, d: i64)
    requires
        cplan_wf(cp),
        ks.len() == n,
        gargs.len() == n,
        a == Agg::DistinctAgg(Box::new(Agg::Count(ex))),
        forall|r: int| 0 <= r < n ==> #[trigger] row_not_distinct(ks[r], kr) == (gidx(cp.p, ids_tuple(iv, r)) == g),
        forall|r: int| 0 <= r < n ==> (#[trigger] gargs[r])[j] == dval(cp, ids_tuple(iv, r)),
        forall|r: int| 0 <= r < n ==> #[trigger] cgood(cp, ids_tuple(iv, r)),
        d as int == vset(cp, iv, g, n).len(),
        d >= 0,
    ensures
        agg_value(a, column(group_members(ks, gargs, kr), j)) == Ok::<Val, SqlError>(Val::Int(d as int)),
        agg_order_free(a, column(group_members(ks, gargs, kr), j)),
{
    let m = group_members(ks, gargs, kr);
    assert(ks.take(n) =~= ks);
    assert(gargs.take(n) =~= gargs);
    lemma_members_vset_j(cp, iv, ks, gargs, kr, g, j, n);
    let col = column(m, j);
    lemma_dvals_len(col, kf_tag(cp.kx));
    lemma_dvals_count(col);
    assert(agg_value(a, col) == agg_value(Agg::Count(ex), distinct_vals(col)));
    assert(int_in_range(IntKind::Int8, d as int));
    assert(agg_value(a, col) == Ok::<Val, SqlError>(Val::Int(d as int)));
    lemma_tagged_exact(col, kf_tag(cp.kx));
    reveal_with_fuel(agg_order_free, 2);
    assert(agg_order_free(Agg::Count(ex), col));
}

// =========================================================================================== the path

/// The plans of a mixed GROUP BY / aggregation: the accumulation plan (distinct slot `jd` a placeholder) and the
/// distinct plan with the same keys (`None`: a key or argument that does not compile, too many groups or a range of
/// the distinct argument's integers over `XMAX`).
fn mixed_plans<'a>(n: usize, ids: &Arc<Vec<Vec<u32>>>, kfs: Vec<KFn>, aggs: &Vec<EAgg>, jd: usize, e: &EExpr,
    lv: &Vec<VLeaf<'a>>, checks: Vec<NExpr>, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>,
    Ghost(dom): Ghost<spec_fn(Seq<u32>) -> bool>, Ghost(rowf): Ghost<spec_fn(Seq<u32>) -> Row>) -> (r: Option<(GPlan, CPlan)>)
    requires
        leaves_ok(dom, rowf, lv@),
        ids_len_ok((**ids)@, n as int),
        jd < aggs@.len(),
        aggs@.len() < 0x1000,
        kfs@.len() < 0x1000,
        forall|i: int| 0 <= i < kfs@.len() ==> kf_wf(#[trigger] kfs@[i]),
        forall|c: int| 0 <= c < checks@.len() ==> nx_wf(#[trigger] checks@[c]),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some((p, cp)) ==> {
            &&& plan_wf(p)
            &&& cplan_wf(cp)
            &&& p.nk == kfs@.len() && p.keys@ == kfs@ && p.na == aggs@.len() && p.checks@ == checks@
            &&& cp.p.nk == p.nk && cp.p.keys@ == p.keys@ && cp.p.lo@ == p.lo@ && cp.p.rad@ == p.rad@ && cp.p.space == p.space
            &&& cp.p.checks@ == checks@
            &&& kcompiled(db, dom, rowf, view_expr(*e), cp.kx)
            &&& p.ops@[jd as int] == 0
            &&& forall|j: int| 0 <= j < p.na && j != jd ==> #[trigger] agg_op(view_agg(aggs@[j]), p.ops@[j])
            &&& forall|j: int| 0 <= j < p.na && j != jd && p.ops@[j] != 0 ==>
                    #[trigger] acompiled(db, dom, rowf, agg_expr(view_agg(aggs@[j])), p.args@[j])
        },
{
    let nk = kfs.len();
    let na = aggs.len();
    let kx = compile_key(e, lv, Ghost(db), Ghost(dom), Ghost(rowf))?;
    let (ops, args, sc) = compile_mixed(aggs, jd, lv, Ghost(db), Ghost(dom), Ghost(rowf))?;
    // the ranges of the key integers and of the distinct argument's integers
    let mut all = kfs_clone(&kfs);
    let ghost a0 = all@;
    all.push(kf_clone(&kx));
    proof {
        assert forall|i: int| 0 <= i < all@.len() implies kf_wf(#[trigger] all@[i]) by {
            if i < nk { assert(all@[i] == a0[i]); }
        }
    }
    // dictionary keys and argument: their code ranges, without a pass over the tuples
    let (mn, mx) = match dict_bounds(&all) {
        Some(b) => b,
        None => key_ranges(&all, ids, n, workers, dispatch)?,
    };
    let mut mnk: Vec<i128> = Vec::with_capacity(nk);
    let mut mxk: Vec<i128> = Vec::with_capacity(nk);
    let mut i: usize = 0;
    while i < nk
        invariant
            nk + 1 == mn@.len(),
            nk + 1 == mx@.len(),
            i <= nk,
            mnk@.len() == i,
            mxk@.len() == i,
        decreases nk - i,
    {
        mnk.push(mn[i]);
        mxk.push(mx[i]);
        i = i + 1;
    }
    let xlo = mn[nk];
    let xhi = mx[nk];
    if xhi < xlo || xlo < -0x1_0000_0000_0000_0000i128 || xhi > 0x1_0000_0000_0000_0000i128 {
        return None;
    }
    if xhi - xlo >= XMAX as i128 {
        return None;
    }
    let xr = (xhi - xlo + 1) as usize;
    if !kx_nn_exec(&kx, xlo, xr) {
        return None;
    }
    let (lo, rad, space) = make_radices(&mnk, &mxk)?;
    if space > 0x1000_0000 / (na + 1) {
        return None;
    }
    proof {
        assert(space * (na + 1) <= 0x1000_0000) by (nonlinear_arith) requires space as int <= 0x1000_0000int / (na as int + 1), na >= 0;
        assert(space * (0 + 1) <= 0x1000_0000) by (nonlinear_arith) requires space * (na + 1) <= 0x1000_0000, na >= 0, space >= 0;
        assert(radseq(rad@, nk as nat) == radseq(rad@, mnk@.len()));
    }
    let kfs0 = kfs_clone(&kfs);
    let lo0 = i128s_clone(&lo);
    let rad0 = usizes_clone(&rad);
    let checks0 = nxs_clone(&checks);
    let p = build_plan(nk, kfs, lo, rad, space, na, ops, args, sc, checks)?;
    let p0 = build_plan(nk, kfs0, lo0, rad0, space, 0, Vec::new(), Vec::new(), Vec::new(), checks0)?;
    let kspn = kf_span(&kx)?;
    if kspn > p0.span {
        return None;
    }
    let cp = CPlan { p: p0, kx, xlo, xr };
    Some((p, cp))
}

/// Every key is a stored dictionary column of a base input and their dictionaries span at most `DB_KEY_MAX` entry
/// combinations: few groups, so the dense grouping is tried before the hash-partitioned one (a cost rule only).
pub fn dict_few<'a, 'b>(env: &Env<'a, 'b>, keys: &Vec<EExpr>, Ghost(db): Ghost<Database>) -> (r: bool)
    requires env_ok(env, db),
{
    let nk = keys.len();
    if nk == 0 {
        return false;
    }
    let mut prod: usize = 1;
    let mut p: usize = 0;
    while p < nk
        invariant env_ok(env, db), nk == keys@.len(), p <= nk, 1 <= prod <= DB_KEY_MAX,
        decreases nk - p,
    {
        let s = match crate::agent::aggregation::dense::dense_group_by::key_src(&keys[p], env, Ghost(db)) {
            Some(s) => s,
            None => { return false; },
        };
        let (_i, _kk, c, t) = s;
        if t >= env.tabs.cols.len() || c >= env.tabs.cols[t].len() {
            return false;
        }
        let d: usize = match &env.tabs.cols[t][c] {
            TCol::Dk { codes, offs, bytes } => offs.len(),
            TCol::Dict { codes, offs, bytes } => offs.len(),
            _ => { return false; },
        };
        if d == 0 || d > DB_KEY_MAX / prod {
            return false;
        }
        proof {
            assert(prod * d <= DB_KEY_MAX) by (nonlinear_arith) requires d <= DB_KEY_MAX as int / prod as int, prod >= 1;
            assert(prod * d >= 1) by (nonlinear_arith) requires d >= 1, prod >= 1;
        }
        prod = prod * d;
        p = p + 1;
    }
    true
}

/// Largest dictionary of a key whose code range `dict_bounds` takes without a pass.
pub const DB_KEY_MAX: usize = 0x1000;

/// Largest dictionary of the distinct argument whose code range `dict_bounds` takes without a pass.
pub const DB_ARG_MAX: usize = 0x10_0000;

/// The integer ranges of the keys and (last) the distinct argument when each is a dictionary or CASE key with few
/// codes: a key's every code (the NULL code of a sorted dictionary too), the argument's non-NULL codes (`None`:
/// another key, or a dictionary too large; the ranges are then scanned). A cost rule only: the plans check every
/// tuple's codes against the ranges.
pub fn dict_bounds(all: &Vec<KFn>) -> (r: Option<(Vec<i128>, Vec<i128>)>)
    requires all@.len() >= 1,
    ensures r matches Some((mn, mx)) ==> mn@.len() == all@.len() && mx@.len() == all@.len(),
{
    let m = all.len();
    let mut mn: Vec<i128> = Vec::with_capacity(m);
    let mut mx: Vec<i128> = Vec::with_capacity(m);
    let mut i: usize = 0;
    while i < m
        invariant m == all@.len(), i <= m, mn@.len() == i, mx@.len() == i,
        decreases m - i,
    {
        let last = i + 1 == m;
        let lim = if last { DB_ARG_MAX } else { DB_KEY_MAX };
        let hi: usize = match &all[i] {
            KFn::Dk { offs, .. } => {
                let no = offs.len();
                if no < 2 || no > lim {
                    return None;
                }
                if last { no - 2 } else { no - 1 }
            },
            KFn::Dict { offs, .. } => {
                let no = offs.len();
                if no < 2 || no > lim {
                    return None;
                }
                no - 2
            },
            KFn::Case { n, .. } => {
                if *n == 0 || *n > lim {
                    return None;
                }
                *n - 1
            },
            _ => { return None; },
        };
        mn.push(0);
        mx.push(hi as i128);
        i = i + 1;
    }
    Some((mn, mx))
}

/// Parallel `GROUP BY keys` with one `COUNT(DISTINCT e)` among plain aggregates over the rows `rows` of a tuple list,
/// as `computed_key_group_by::dgroup` (`None`: another shape, or not this path).
#[verifier::spinoff_prover]
pub fn cdmix<'a, 'b>(env: &Env<'a, 'b>, n: usize, ids: &Arc<Vec<Vec<u32>>>, keys: &Vec<EExpr>, aggs: &Vec<EAgg>,
    lv: &Vec<VLeaf<'a>>, checks: Vec<NExpr>, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>,
    Ghost(dom): Ghost<spec_fn(Seq<u32>) -> bool>, Ghost(rowf): Ghost<spec_fn(Seq<u32>) -> Row>, Ghost(rows): Ghost<Seq<Row>>,
    Ghost(input): Ghost<Query>) -> (r: Option<MRel<'a>>)
    requires
        env_ok(env, db),
        ids_len_ok((**ids)@, n as int),
        (**ids)@.len() == env.inputs@.len(),
        forall|q: int| 0 <= q < n ==> tuple_ok(db, env.inputs@, #[trigger] ids_tuple((**ids)@, q)),
        n < NULL_ID,
        leaves_ok(dom, rowf, lv@),
        forall|c: int| 0 <= c < checks@.len() ==> nx_wf(#[trigger] checks@[c]),
        forall|t: Seq<u32>| #![trigger dom(t)] full_tuple(db, env.inputs@, t)
            && (forall|x: int| 0 <= x < checks@.len() ==> #[trigger] nx_spec(checks@[x], t) is Some) ==> dom(t),
        rows.len() == n,
        forall|q: int| 0 <= q < n ==> svals_view(env.ctx@) + rows[q] == rowf(#[trigger] ids_tuple((**ids)@, q)),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(m) ==> {
            &&& mrel_wf(&m)
            &&& m.width == keys@.len() + aggs@.len()
            &&& forall|q: int| 0 <= q < n ==> full_tuple(db, env.inputs@, #[trigger] ids_tuple((**ids)@, q))
                    && dom(ids_tuple((**ids)@, q))
            &&& bag_ok(db, svals_view(env.ctx@), input, rows) ==>
                    bag_ok(db, svals_view(env.ctx@), Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@),
                        input: Box::new(input) }, mrel_rows(&m))
        },
{
    let ghost c = svals_view(env.ctx@);
    let ghost kv = view_exprs(keys@);
    let ghost av = view_aggs(aggs@);
    let ghost iv = (**ids)@;
    proof {
        lemma_view_exprs_index(keys@);
        lemma_view_aggs_index(aggs@);
    }
    let nk = keys.len();
    let na = aggs.len();
    if n == 0 || nk == 0 || nk >= 0x1000 || na >= 0x1000 || na < 2 || n as u64 >= 0x1_0000_0000u64 {
        return None;
    }
    let (jd, e) = distinct_slot(aggs)?;
    let ghost ex = view_expr(*e);
    let ghost gchecks = checks@;
    let kfs = compile_keys(keys, lv, Ghost(db), Ghost(dom), Ghost(rowf))?;
    let (plan, cp) = mixed_plans(n, ids, kfs, aggs, jd, e, lv, checks, workers, dispatch, Ghost(db), Ghost(dom),
        Ghost(rowf))?;
    let ghost p = plan;
    let ghost gc = cp;
    let space = plan.space;
    proof {
        assert(av[jd as int] == view_agg(aggs@[jd as int]));
        assert(mbinds(db, dom, rowf, p, kv, av, jd as int, gc, ex));
    }
    let ap = Arc::new(plan);
    let ca = Arc::new(cp);
    let (cnt, rep, sum, msc) = run_acc(&ap, ids, n, workers, dispatch)?;
    let (dcs, _reps) = match crate::agent::aggregation::count_distinct::count_distinct_bitmaps::run_bits(&ca, ids, n, workers, dispatch) {
        Some(x) => x,
        None => run_cd(&ca, ids, n, workers, dispatch)?,
    };
    let pr: &GPlan = &*ap;
    proof {
        lemma_mlist(db, env.inputs@, c, rows, kv, av, dom, rowf, p, jd as int, gc, ex, iv, gchecks, n as int);
        assert(space * na <= 0x1000_0000) by (nonlinear_arith) requires space * (na + 1) <= 0x1000_0000, space >= 1, na >= 0;
    }
    let ghost ks = keys_of(db, c, rows, kv, av);
    let ghost gargs = gargs_of(db, c, rows, kv, av);
    let m_in = ids.len();
    let ir: &Vec<Vec<u32>> = &**ids;
    let mut tup: Vec<u32> = filled(m_in, 0u32);
    let w = nk + na;
    let mut out: Vec<Vec<SVal<'a>>> = Vec::new();
    let ghost mut pos: Seq<int> = Seq::empty();
    let ghost mut outkeys: Seq<Row> = Seq::empty();
    let ghost mut aggrows: Seq<Row> = Seq::empty();
    let ghost mut outs: Seq<Row> = Seq::empty();
    let mut g: usize = 0;
    while g < space
        invariant
            plan_wf(p),
            cplan_wf(gc),
            *pr == p,
            gc.p.nk == p.nk && gc.p.keys@ == p.keys@ && gc.p.lo@ == p.lo@ && gc.p.rad@ == p.rad@,
            space == p.space,
            nk == p.nk,
            na == p.na,
            w == nk + na,
            na == aggs@.len(),
            nk == keys@.len(),
            jd < na,
            n < NULL_ID,
            ids_len_ok(iv, n as int),
            iv == (**ids)@,
            ir@ == iv,
            m_in == iv.len(),
            tup@.len() == m_in,
            g <= space,
            acc_ok(p, iv, 0, n as int, cnt@, rep@, sum@, msc@),
            all_good(p, iv, 0, n as int),
            dcs@.len() == space,
            forall|g2: int| 0 <= g2 < space ==> #[trigger] bok(gc, iv, 0, n as int, dcs@, _reps@, g2),
            forall|q: int| 0 <= q < n ==> #[trigger] cgood(gc, ids_tuple(iv, q)),
            mbinds(db, dom, rowf, p, kv, av, jd as int, gc, ex),
            space * na <= 0x1000_0000,
            ks.len() == n,
            gargs.len() == n,
            forall|q: int| 0 <= q < n ==> full_tuple(db, env.inputs@, #[trigger] ids_tuple(iv, q)) && dom(ids_tuple(iv, q)),
            forall|q: int| 0 <= q < n ==> #[trigger] group_input(db, c + rows[q], kv, av) is Ok,
            forall|q: int| 0 <= q < n ==> #[trigger] ks[q] == krow(p, ids_tuple(iv, q)),
            forall|q: int| 0 <= q < n ==> #[trigger] gargs[q] == mrow(p, gc, jd as int, ids_tuple(iv, q)),
            forall|j: int| 0 <= j < na ==> #[trigger] av[j] == view_agg(aggs@[j]),
            av.len() == na,
            out@.len() == pos.len(),
            outkeys.len() == pos.len(),
            aggrows.len() == pos.len(),
            outs.len() == pos.len(),
            pos.len() < NULL_ID,
            pos.len() <= g,
            forall|o: int| 0 <= o < pos.len() ==> 0 <= #[trigger] pos[o] < g && cnt@[pos[o]] > 0,
            forall|o1: int, o2: int| 0 <= o1 < o2 < pos.len() ==> #[trigger] pos[o1] < #[trigger] pos[o2],
            forall|g2: int| 0 <= g2 < g && cnt@[g2] > 0 ==> exists|o: int| 0 <= o < pos.len() && #[trigger] pos[o] == g2,
            forall|o: int| 0 <= o < pos.len() ==> #[trigger] outkeys[o] == krow(p, ids_tuple(iv, rep@[pos[o]] as int)),
            forall|o: int| 0 <= o < pos.len() ==> (#[trigger] out@[o])@.len() == w && svals_ok(out@[o]@)
                && svals_view(out@[o]@) == outs[o],
            forall|o: int| 0 <= o < pos.len() ==> #[trigger] outs[o] == outkeys[o] + aggrows[o],
            forall|o: int| 0 <= o < pos.len() ==> #[trigger] agg_row(av, group_members(ks, gargs, outkeys[o]))
                == Ok::<Row, SqlError>(aggrows[o]),
            forall|o: int| 0 <= o < pos.len() ==> #[trigger] aggs_order_free(av, group_members(ks, gargs, outkeys[o])),
        decreases space - g,
    {
        if cnt[g] > 0 {
            let r = rep[g] as usize;
            proof {
                assert(0 <= rep@[g as int] < n && ing(p, iv, g as int, rep@[g as int] as int));
            }
            load_tuple(ir, r, &mut tup, Ghost(n as int));
            let ghost rt = tup@;
            proof {
                assert(rt == ids_tuple(iv, r as int));
                assert(good(p, rt));
            }
            let ghost kr = krow(p, rt);
            let mut row: Vec<SVal<'a>> = Vec::with_capacity(w);
            let mut i: usize = 0;
            while i < nk
                invariant
                    plan_wf(p),
                    *pr == p,
                    nk == p.nk,
                    tup@ == rt,
                    good(p, rt),
                    kr == krow(p, rt),
                    i <= nk,
                    row@.len() == i,
                    svals_ok(row@),
                    forall|x: int| 0 <= x < i ==> (#[trigger] row@[x])@ == kr[x],
                decreases nk - i,
            {
                let x = match kf_eval(&pr.keys[i], &tup) {
                    Some(x) => x,
                    None => { return None; },
                };
                proof {
                    lemma_kf_rng(p.keys@[i as int], rt);
                }
                let v = match kf_value(&pr.keys[i], x, &tup) {
                    Some(v) => v,
                    None => { return None; },
                };
                let ghost before = row@;
                row.push(v);
                proof {
                    assert forall|y: int| 0 <= y < row@.len() implies sval_ok(#[trigger] row@[y]) by {
                        if y < i { assert(row@[y] == before[y]); }
                    }
                }
                i = i + 1;
            }
            // the members of this group: exactly the tuples of its dense index, in both plans
            proof {
                assert forall|q: int| 0 <= q < ks.len() implies
                    #[trigger] row_not_distinct(ks[q], kr) == (gidx(p, ids_tuple(iv, q)) == g as int) by {
                    let t = ids_tuple(iv, q);
                    assert(good(p, t));
                    lemma_key_match(p, t, rt);
                }
                assert forall|q: int| 0 <= q < ks.len() implies
                    #[trigger] row_not_distinct(ks[q], kr) == (gidx(gc.p, ids_tuple(iv, q)) == g as int) by {
                    lemma_gidx_same(gc.p, p, ids_tuple(iv, q));
                }
            }
            let mut j: usize = 0;
            while j < na
                invariant
                    plan_wf(p),
                    cplan_wf(gc),
                    *pr == p,
                    nk == p.nk,
                    na == p.na,
                    w == nk + na,
                    jd < na,
                    g < space,
                    space == p.space,
                    acc_ok(p, iv, 0, n as int, cnt@, rep@, sum@, msc@),
                    all_good(p, iv, 0, n as int),
                    dcs@.len() == space,
                    forall|g2: int| 0 <= g2 < space ==> #[trigger] bok(gc, iv, 0, n as int, dcs@, _reps@, g2),
                    forall|q: int| 0 <= q < n ==> #[trigger] cgood(gc, ids_tuple(iv, q)),
                    mbinds(db, dom, rowf, p, kv, av, jd as int, gc, ex),
                    space * na <= 0x1000_0000,
                    ks.len() == n,
                    gargs.len() == n,
                    forall|q: int| 0 <= q < n ==> #[trigger] gargs[q] == mrow(p, gc, jd as int, ids_tuple(iv, q)),
                    forall|q: int| 0 <= q < ks.len() ==> #[trigger] row_not_distinct(ks[q], kr) == (gidx(p, ids_tuple(iv, q)) == g as int),
                    forall|q: int| 0 <= q < ks.len() ==> #[trigger] row_not_distinct(ks[q], kr) == (gidx(gc.p, ids_tuple(iv, q)) == g as int),
                    forall|jj: int| 0 <= jj < na ==> #[trigger] av[jj] == view_agg(aggs@[jj]),
                    av.len() == na,
                    na == aggs@.len(),
                    j <= na,
                    row@.len() == nk + j,
                    svals_ok(row@),
                    forall|x: int| 0 <= x < nk ==> (#[trigger] row@[x])@ == kr[x],
                    forall|jj: int| 0 <= jj < j ==> agg_value(av[jj], column(group_members(ks, gargs, kr), jj))
                        == Ok::<Val, SqlError>((#[trigger] row@[nk + jj])@),
                    forall|jj: int| 0 <= jj < j ==> #[trigger] agg_order_free(av[jj], column(group_members(ks, gargs, kr), jj)),
                decreases na - j,
            {
                let v = if j == jd {
                    let d = dcs[g];
                    proof {
                        assert(bok(gc, iv, 0, n as int, dcs@, _reps@, g as int));
                        lemma_vset_finite(gc, iv, g as int, n as int);
                        assert forall|q: int| 0 <= q < n implies (#[trigger] gargs[q])[jd as int] == dval(gc, ids_tuple(iv, q)) by {
                            assert(gargs[q] == mrow(p, gc, jd as int, ids_tuple(iv, q)));
                        }
                        lemma_cd_value(gc, iv, ks, gargs, kr, g as int, n as int, ex, av[jd as int], jd as int, d);
                    }
                    SVal::Int(d)
                } else {
                    proof {
                        lemma_grid(g as int, j as int, na as int, space as int);
                        assert forall|q: int| 0 <= q < ks.len() implies (#[trigger] gargs[q])[j as int] == aval(p, j as int, ids_tuple(iv, q)) by {
                            assert(gargs[q] == mrow(p, gc, jd as int, ids_tuple(iv, q)));
                        }
                        lemma_dcell_prefix(p, iv, g as int, j as int, ks, gargs, kr, n as int);
                        assert(ks.take(n as int) =~= ks);
                        assert(gargs.take(n as int) =~= gargs);
                        lemma_gcnt_bound(p, iv, 0, n as int, g as int);
                        assert(cnt@[g as int] as int == gcnt(p, iv, 0, n as int, g as int));
                        assert(sum@[cix(g as int, j as int, na as int)] as int == gsum(p, iv, 0, n as int, g as int, j as int));
                        assert(msc@[cix(g as int, j as int, na as int)] as int == gmsc(p, iv, 0, n as int, g as int, j as int));
                        assert(agg_op(av[j as int], p.ops@[j as int]));
                    }
                    let x = g * na + j;
                    match fin_value(&aggs[j], pr.ops[j], cnt[g], sum[x], msc[x], pr.sc[j], &pr.pw,
                        Ghost(column(group_members(ks, gargs, kr), j as int))) {
                        Some(v) => v,
                        None => { return None; },
                    }
                };
                let ghost before = row@;
                row.push(v);
                proof {
                    assert forall|y: int| 0 <= y < row@.len() implies sval_ok(#[trigger] row@[y]) by {
                        if y < nk + j { assert(row@[y] == before[y]); }
                    }
                    assert forall|jj: int| 0 <= jj < j + 1 implies agg_value(av[jj], column(group_members(ks, gargs, kr), jj))
                        == Ok::<Val, SqlError>((#[trigger] row@[nk + jj])@) by {
                        if jj < j { assert(row@[nk + jj] == before[nk + jj]); }
                    }
                    if j != jd {
                        assert(agg_op(av[j as int], p.ops@[j as int]));
                        assert(agg_order_free(av[j as int], column(group_members(ks, gargs, kr), j as int)));
                    }
                    assert forall|jj: int| 0 <= jj < j + 1 implies #[trigger] agg_order_free(av[jj], column(group_members(ks, gargs, kr), jj)) by {
                    }
                }
                j = j + 1;
            }
            let ghost arow_o = Seq::new(na as nat, |jj: int| row@[nk + jj]@);
            proof {
                let vr = agg_value_results(av, group_members(ks, gargs, kr));
                assert forall|jj: int| 0 <= jj < vr.len() implies #[trigger] vr[jj] == Ok::<Val, SqlError>(arow_o[jj]) by {}
                lemma_collect_all(vr, arow_o);
                crate::bridge::collect::lemma_collect_pointwise::<Val>();
                assert(agg_row(av, group_members(ks, gargs, kr)) == collect(vr));
                assert(svals_view(row@) =~= kr + arow_o);
            }
            let ghost op = pos;
            out.push(row);
            proof {
                pos = pos.push(g as int);
                outkeys = outkeys.push(kr);
                aggrows = aggrows.push(arow_o);
                outs = outs.push(kr + arow_o);
                assert forall|g2: int| 0 <= g2 < g + 1 && cnt@[g2] > 0 implies exists|o: int| 0 <= o < pos.len() && #[trigger] pos[o] == g2 by {
                    if g2 < g {
                        let o = choose|o: int| 0 <= o < op.len() && #[trigger] op[o] == g2;
                        assert(pos[o] == g2);
                    } else {
                        assert(pos[op.len() as int] == g2);
                    }
                }
            }
        }
        g = g + 1;
    }
    let ghost np = pos.len();
    let m = crate::agent::relations::sources::rows_to_mrel(out, w, Ghost(outs));
    proof {
        assert forall|o: int| 0 <= o < np implies #[trigger] mrel_rows(&m)[o] == outkeys[o] + aggrows[o] by {}
        // every key of the list is an output key, every output key a key of the list, no output key twice
        assert forall|q: int| 0 <= q < n implies outkeys.contains(#[trigger] ks[q]) by {
            let t = ids_tuple(iv, q);
            assert(good(p, t));
            lemma_digs_ok(p, t);
            let gq = gidx(p, t);
            assert(ing(p, iv, gq, q));
            lemma_gcnt_pos(p, iv, 0, n as int, gq, q);
            assert(cnt@[gq] > 0);
            let o = choose|o: int| 0 <= o < pos.len() && #[trigger] pos[o] == gq;
            let rt = ids_tuple(iv, rep@[gq] as int);
            assert(ing(p, iv, gq, rep@[gq] as int));
            lemma_key_match(p, t, rt);
            assert(outkeys[o] == ks[q]);
        }
        assert forall|o: int| 0 <= o < np implies ks.contains(#[trigger] outkeys[o]) by {
            let r = rep@[pos[o]] as int;
            assert(0 <= r < n);
            assert(ks[r] == outkeys[o]);
        }
        assert forall|o1: int, o2: int| 0 <= o1 < np && 0 <= o2 < np && o1 != o2 implies outkeys[o1] != outkeys[o2] by {
            let t1 = ids_tuple(iv, rep@[pos[o1]] as int);
            let t2 = ids_tuple(iv, rep@[pos[o2]] as int);
            assert(ing(p, iv, pos[o1], rep@[pos[o1]] as int));
            assert(ing(p, iv, pos[o2], rep@[pos[o2]] as int));
            lemma_key_match(p, t1, t2);
            if o1 < o2 { assert(pos[o1] < pos[o2]); } else { assert(pos[o2] < pos[o1]); }
        }
        let tags = Seq::new(nk as nat, |i: int| kf_tag(p.keys@[i]));
        assert(rows_tagged(ks, n as int, tags)) by {
            assert forall|q: int, i: int| 0 <= q < n && 0 <= i < tags.len() implies has_tag(#[trigger] ks[q][i], tags[i]) by {
                let t = ids_tuple(iv, q);
                assert(good(p, t));
                assert(kf_int(p.keys@[i], t) is Some);
                lemma_kf_rng(p.keys@[i], t);
                lemma_kf_tag(p.keys@[i], kf_int(p.keys@[i], t)->Some_0);
            }
        }
        if bag_ok(db, c, input, rows) {
            assert forall|q: int| 0 <= q < rows.len() implies #[trigger] group_input(db, c + rows[q], kv, av) is Ok by {}
            lemma_group_link(db, c, rows, input, kv, av, tags, outkeys, aggrows, mrel_rows(&m));
        }
    }
    Some(m)
}

/// The facts `agg_slot` reads (opaque: the caller's loop carries them as one).
#[verifier::opaque]
pub open spec fn slot_ok(p: GPlan, gc: CPlan, jd: int, n: int, iv: Seq<Vec<u32>>, cnt: Seq<i64>, rep: Seq<u32>, sum: Seq<i128>,
    msc: Seq<u32>, dcs: Seq<i64>, reps: Seq<u32>, db: Database, dom: spec_fn(Seq<u32>) -> bool, rowf: spec_fn(Seq<u32>) -> Row,
    kv: Seq<Expr>, av: Seq<Agg>, ex: Expr, ks: Seq<Row>, gargs: Seq<Row>, aggs: Seq<EAgg>) -> bool {
    &&& plan_wf(p)
    &&& cplan_wf(gc)
    &&& p.space == 1
    &&& gc.p.space == 1
    &&& 0 <= jd < p.na
    &&& p.na == aggs.len()
    &&& acc_ok(p, iv, 0, n, cnt, rep, sum, msc)
    &&& all_good(p, iv, 0, n)
    &&& dcs.len() == 1
    &&& bok(gc, iv, 0, n, dcs, reps, 0)
    &&& (forall|q: int| 0 <= q < n ==> #[trigger] cgood(gc, ids_tuple(iv, q)))
    &&& mbinds(db, dom, rowf, p, kv, av, jd, gc, ex)
    &&& ks.len() == n
    &&& gargs.len() == n
    &&& (forall|q: int| 0 <= q < n ==> #[trigger] gargs[q] == mrow(p, gc, jd, ids_tuple(iv, q)))
    &&& (forall|q: int| 0 <= q < ks.len() ==> #[trigger] row_not_distinct(ks[q], Seq::<Val>::empty()) == (gidx(p, ids_tuple(iv, q)) == 0))
    &&& (forall|q: int| 0 <= q < ks.len() ==> #[trigger] row_not_distinct(ks[q], Seq::<Val>::empty()) == (gidx(gc.p, ids_tuple(iv, q)) == 0))
    &&& group_members(ks, gargs, Seq::<Val>::empty()) == gargs
    &&& av.len() == p.na
    &&& (forall|jj: int| 0 <= jj < av.len() ==> #[trigger] av[jj] == view_agg(aggs[jj]))
}

/// Aggregate `j`'s value over all the list's rows (the single group of an aggregation without GROUP BY).
#[verifier::spinoff_prover]
fn agg_slot<'a>(aggs: &Vec<EAgg>, j: usize, jd: usize, pr: &GPlan, cnt: &Vec<i64>, rep: &Vec<u32>, sum: &Vec<i128>,
    msc: &Vec<u32>, dcs: &Vec<i64>, Ghost(reps): Ghost<Seq<u32>>, Ghost(n): Ghost<int>, Ghost(iv): Ghost<Seq<Vec<u32>>>,
    Ghost(gc): Ghost<CPlan>, Ghost(db): Ghost<Database>, Ghost(dom): Ghost<spec_fn(Seq<u32>) -> bool>,
    Ghost(rowf): Ghost<spec_fn(Seq<u32>) -> Row>, Ghost(kv): Ghost<Seq<Expr>>, Ghost(av): Ghost<Seq<Agg>>, Ghost(ex): Ghost<Expr>,
    Ghost(ks): Ghost<Seq<Row>>, Ghost(gargs): Ghost<Seq<Row>>) -> (r: Option<SVal<'a>>)
    requires
        slot_ok(*pr, gc, jd as int, n, iv, cnt@, rep@, sum@, msc@, dcs@, reps, db, dom, rowf, kv, av, ex, ks, gargs, aggs@),
        j < pr.na,
    ensures
        r matches Some(v) ==> agg_value(av[j as int], column(gargs, j as int)) == Ok::<Val, SqlError>(v@) && sval_ok(v)
            && agg_order_free(av[j as int], column(gargs, j as int)),
{
    proof {
        reveal(slot_ok);
    }
    let ghost p = *pr;
    let ghost e0 = Seq::<Val>::empty();
    let na = pr.na;
    if j == jd {
        let d = dcs[0];
        proof {
            assert forall|q: int| 0 <= q < n implies (#[trigger] gargs[q])[jd as int] == dval(gc, ids_tuple(iv, q)) by {
                assert(gargs[q] == mrow(p, gc, jd as int, ids_tuple(iv, q)));
            }
            lemma_cd_value(gc, iv, ks, gargs, e0, 0, n, ex, av[jd as int], jd as int, d);
        }
        Some(SVal::Int(d))
    } else {
        proof {
            lemma_grid(0, j as int, na as int, 1);
            assert forall|q: int| 0 <= q < ks.len() implies (#[trigger] gargs[q])[j as int] == aval(p, j as int, ids_tuple(iv, q)) by {
                assert(gargs[q] == mrow(p, gc, jd as int, ids_tuple(iv, q)));
            }
            lemma_dcell_prefix(p, iv, 0, j as int, ks, gargs, e0, n);
            lemma_gcnt_bound(p, iv, 0, n, 0);
            assert(ks.take(n) =~= ks);
            assert(gargs.take(n) =~= gargs);
            assert(cnt@[0] as int == gcnt(p, iv, 0, n, 0));
            assert(sum@[cix(0, j as int, na as int)] as int == gsum(p, iv, 0, n, 0, j as int));
            assert(msc@[cix(0, j as int, na as int)] as int == gmsc(p, iv, 0, n, 0, j as int));
            assert(agg_op(av[j as int], p.ops@[j as int]));
            assert(cix(0, j as int, na as int) == j as int);
            assert(agg_order_free(av[j as int], column(gargs, j as int)));
        }
        fin_value(&aggs[j], pr.ops[j], cnt[0], sum[j], msc[j], pr.sc[j], &pr.pw, Ghost(column(gargs, j as int)))
    }
}

/// Parallel aggregation without GROUP BY (exactly one row) with one `COUNT(DISTINCT e)` among plain aggregates over
/// the rows `rows` of a tuple list, as `cdmix` with no key (`None`: another shape, or not this path).
#[verifier::spinoff_prover]
pub fn cdmix_agg<'a, 'b>(env: &Env<'a, 'b>, n: usize, ids: &Arc<Vec<Vec<u32>>>, aggs: &Vec<EAgg>, lv: &Vec<VLeaf<'a>>,
    checks: Vec<NExpr>, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>,
    Ghost(dom): Ghost<spec_fn(Seq<u32>) -> bool>, Ghost(rowf): Ghost<spec_fn(Seq<u32>) -> Row>, Ghost(rows): Ghost<Seq<Row>>,
    Ghost(input): Ghost<Query>) -> (r: Option<MRel<'a>>)
    requires
        env_ok(env, db),
        ids_len_ok((**ids)@, n as int),
        (**ids)@.len() == env.inputs@.len(),
        forall|q: int| 0 <= q < n ==> tuple_ok(db, env.inputs@, #[trigger] ids_tuple((**ids)@, q)),
        n < NULL_ID,
        leaves_ok(dom, rowf, lv@),
        forall|c: int| 0 <= c < checks@.len() ==> nx_wf(#[trigger] checks@[c]),
        forall|t: Seq<u32>| #![trigger dom(t)] full_tuple(db, env.inputs@, t)
            && (forall|x: int| 0 <= x < checks@.len() ==> #[trigger] nx_spec(checks@[x], t) is Some) ==> dom(t),
        rows.len() == n,
        forall|q: int| 0 <= q < n ==> svals_view(env.ctx@) + rows[q] == rowf(#[trigger] ids_tuple((**ids)@, q)),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(m) ==> {
            &&& mrel_wf(&m)
            &&& m.width == aggs@.len()
            &&& forall|q: int| 0 <= q < n ==> full_tuple(db, env.inputs@, #[trigger] ids_tuple((**ids)@, q))
                    && dom(ids_tuple((**ids)@, q))
            &&& bag_ok(db, svals_view(env.ctx@), input, rows) ==>
                    bag_ok(db, svals_view(env.ctx@), Query::Aggregate { aggs: view_aggs(aggs@), input: Box::new(input) }, mrel_rows(&m))
        },
{
    let ghost c = svals_view(env.ctx@);
    let ghost kv = Seq::<Expr>::empty();
    let ghost av = view_aggs(aggs@);
    let ghost iv = (**ids)@;
    proof {
        lemma_view_aggs_index(aggs@);
    }
    let na = aggs.len();
    if n == 0 || na >= 0x1000 || n as u64 >= 0x1_0000_0000u64 {
        return None;
    }
    let (jd, e) = distinct_slot(aggs)?;
    let ghost ex = view_expr(*e);
    let ghost gchecks = checks@;
    let kfs: Vec<KFn> = Vec::new();
    let (plan, cp) = mixed_plans(n, ids, kfs, aggs, jd, e, lv, checks, workers, dispatch, Ghost(db), Ghost(dom),
        Ghost(rowf))?;
    let ghost p = plan;
    let ghost gc = cp;
    if plan.space != 1 {
        return None;
    }
    proof {
        assert(av[jd as int] == view_agg(aggs@[jd as int]));
        assert(mbinds(db, dom, rowf, p, kv, av, jd as int, gc, ex));
    }
    let ap = Arc::new(plan);
    let ca = Arc::new(cp);
    let (cnt, rep, sum, msc) = run_acc(&ap, ids, n, workers, dispatch)?;
    let (dcs, _reps) = match crate::agent::aggregation::count_distinct::count_distinct_bitmaps::run_bits(&ca, ids, n, workers, dispatch) {
        Some(x) => x,
        None => run_cd(&ca, ids, n, workers, dispatch)?,
    };
    let pr: &GPlan = &*ap;
    proof {
        lemma_mlist(db, env.inputs@, c, rows, kv, av, dom, rowf, p, jd as int, gc, ex, iv, gchecks, n as int);
    }
    let ghost ks = keys_of(db, c, rows, kv, av);
    let ghost gargs = gargs_of(db, c, rows, kv, av);
    let ghost args_r = args_of(db, c, rows, av);
    let ghost e0 = Seq::<Val>::empty();
    proof {
        assert forall|q: int| 0 <= q < n implies #[trigger] ks[q] == e0 by {
            assert(ks[q] == krow(p, ids_tuple(iv, q)));
            assert(krow(p, ids_tuple(iv, q)) =~= e0);
        }
        assert forall|q: int| 0 <= q < ks.len() implies #[trigger] row_not_distinct(ks[q], e0) == (gidx(p, ids_tuple(iv, q)) == 0) by {
            assert(ks[q] == e0);
            assert(digs(p, ids_tuple(iv, q)) =~= Seq::<int>::empty());
            crate::bridge::equality::lemma_row_not_distinct_refl(e0);
        }
        assert forall|q: int| 0 <= q < ks.len() implies #[trigger] row_not_distinct(ks[q], e0) == (gidx(gc.p, ids_tuple(iv, q)) == 0) by {
            lemma_gidx_same(gc.p, p, ids_tuple(iv, q));
        }
        lemma_members_all(ks, gargs, e0, n as int);
        assert(ks.take(n as int) =~= ks);
        assert(gargs.take(n as int) =~= gargs);
        assert(args_r =~= gargs) by {
            assert forall|q: int| 0 <= q < n implies args_r[q] == gargs[q] by {
                assert(agg_args(db, c + rows[q], av) == Ok::<Row, SqlError>(mrow(p, gc, jd as int, ids_tuple(iv, q))));
            }
        }
    }
    proof {
        reveal(slot_ok);
        assert(bok(gc, iv, 0, n as int, dcs@, _reps@, 0));
        assert(slot_ok(p, gc, jd as int, n as int, iv, cnt@, rep@, sum@, msc@, dcs@, _reps@, db, dom, rowf, kv, av, ex, ks, gargs, aggs@));
    }
    let mut out: Vec<Vec<SVal<'a>>> = Vec::with_capacity(na);
    let mut j: usize = 0;
    while j < na
        invariant
            slot_ok(p, gc, jd as int, n as int, iv, cnt@, rep@, sum@, msc@, dcs@, _reps@, db, dom, rowf, kv, av, ex, ks, gargs, aggs@),
            *pr == p,
            na == p.na,
            gargs == args_r,
            av.len() == na,
            na == aggs@.len(),
            j <= na,
            out@.len() == j,
            forall|jj: int| 0 <= jj < j ==> (#[trigger] out@[jj])@.len() == 1
                && agg_value(av[jj], column(args_r, jj)) == Ok::<Val, SqlError>(out@[jj]@[0]@) && sval_ok(out@[jj]@[0]),
            forall|jj: int| 0 <= jj < j ==> #[trigger] agg_order_free(av[jj], column(args_r, jj)),
        decreases na - j,
    {
        let v = match agg_slot(aggs, j, jd, pr, &cnt, &rep, &sum, &msc, &dcs, Ghost(_reps@), Ghost(n as int), Ghost(iv), Ghost(gc),
            Ghost(db), Ghost(dom), Ghost(rowf), Ghost(kv), Ghost(av), Ghost(ex), Ghost(ks), Ghost(gargs)) {
            Some(v) => v,
            None => { return None; },
        };
        let mut col: Vec<SVal<'a>> = Vec::with_capacity(1);
        col.push(v);
        out.push(col);
        j = j + 1;
    }
    let m = MRel { width: na, len: 1, cols: out };
    proof {
        let fin = |g: int, jj: int| column(args_r, jj);
        assert forall|jj: int| 0 <= jj < av.len() implies #[trigger] agg_order_free(av[jj], fin(0, jj)) by {}
        assert forall|q: int| 0 <= q < rows.len() implies #[trigger] agg_args(db, c + rows[q], av) is Ok by {}
        if bag_ok(db, c, input, rows) {
            crate::agent::aggregation::general_group_by::lemma_aggregate_out(db, c, rows, input, av, args_r, fin, &m);
        }
        assert(mrel_wf(&m)) by {
            assert forall|cc: int, i: int| 0 <= cc < m.width && 0 <= i < m.len implies sval_ok(#[trigger] m.cols@[cc]@[i]) by {}
        }
    }
    Some(m)
}

} // verus!
