//! GROUP BY on the left key of an index LEFT JOIN, counted per left row: `GROUP BY #x` with every aggregate COUNT(*)
//! or COUNT of an integer column of the right table, over `left LEFT JOIN t ON #x = #y AND <conditions on t alone>`
//! (the shape `index_left_join` takes). When the left keys are integers, strictly increasing in left order (so every left
//! row is its own group), each group is one left row with its matches: no pair list is built. Worker tasks walk each
//! left row's key-index bucket and count the rows whose pass flag is set (`m`); COUNT(*) of the group is `max(m, 1)`
//! (the NULL-padded row of an unmatched left row counts), COUNT(right column) is `m` (the padding is NULL). The
//! result is the selected aggregate's value per group with the groups' rows as a ghost list, proved bag-equal to the
//! GROUP BY over `left_join_rows` (`dense_group_by::lemma_group_link`): the input of `derived_table_counts::vals_count_group` for a
//! GROUP BY over that GROUP BY's aggregate. Any failed check answers `None` (the caller evaluates generally).
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::spec::int::*;
use crate::spec::relation::*;
use crate::spec::equality::*;
use crate::exec::ast::*;
use crate::engine_link::classes_exec::pred_total_exec;
use crate::engine_link::order_free::*;
use crate::engine_link::congruence::{group_key, group_args};
use crate::gendb_entry::schema_exec::schema_exec;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::work::put;
use crate::flat_tables::TABLE_COUNT;
use crate::bridge::collect::lemma_collect_all;
use std::sync::Arc;
use crate::agent::values::sql_values::*;
use crate::agent::storage_access::base_tables::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::storage_access::key_indexes::*;
use crate::agent::joins::left::left_join::{
    PROBE_MIN_ROWS, lemma_rows_width, int_keys, concat_posmap, tuple_classes, key_eq_pred, all_conj_true, truth_matrix,
    lemma_left_join_link
};
use crate::agent::joins::left::index_left_join::{
    bm, lemma_bucket_all, lemma_bm_bound, gather_rows, lemma_bm_step, KeySrc, ks_wf, ks_keys, ks_nuls, key_at, ks_count,
    ks_clone, ix_plan, key_column, KeyCol, key_row_ok, keys_given, table_posmap, right_filter, lemma_ix_total, cur_has,
    likes_pass, pass_flags, lemma_ix_truth
};
use crate::agent::joins::left::right_row_pass_flags::{flags_ok, flag_at};
use crate::agent::aggregation::general_group_by::{keys_of, gargs_of, rows_tagged};
use crate::agent::aggregation::dense::dense_group_by::{lemma_group_link, vals_col};
use crate::agent::aggregation::derived_table_counts::{ikey, lemma_ikey_nd};
use crate::schema::schema_spec;
use crate::agent::support::chunk_bounds::{chunk_lo, lemma_cbnd};
use crate::agent::relations::sources::{Src, src_ok};
use crate::agent::values::sql_values::has_tag;

verus! {

// ------------------------------------------------------------------------------------------- counting aggregates

/// `a` is COUNT(*) or COUNT of environment position `p` with `lo <= p < hi`.
pub open spec fn cnt_agg(a: Agg, lo: int, hi: int) -> bool {
    match a {
        Agg::CountStar => true,
        Agg::Count(Expr::Col(p)) => lo <= p < hi,
        _ => false,
    }
}

/// The argument of a counting aggregate in environment row `env` (COUNT(*): `Null`, ignored).
pub open spec fn cnt_arg(a: Agg, env: Row) -> Val {
    match a {
        Agg::Count(Expr::Col(p)) => env[p as int],
        _ => Val::Null,
    }
}

pub open spec fn cnt_args(av: Seq<Agg>, env: Row) -> Row {
    Seq::new(av.len(), |j: int| cnt_arg(av[j], env))
}

/// A COUNT of a right column reads an integer in right row `r` (`base`: the right row's first position).
pub open spec fn cnt_rint(a: Agg, r: Row, base: int) -> bool {
    match a {
        Agg::Count(Expr::Col(p)) => r[p - base] is Int,
        _ => true,
    }
}

/// The value of a counting aggregate over a left row with `m` matches.
pub open spec fn cnt_val(a: Agg, m: int) -> int {
    match a {
        Agg::CountStar => if m == 0 { 1 } else { m },
        _ => m,
    }
}

pub open spec fn cnt_aggrow(av: Seq<Agg>, m: int) -> Row {
    Seq::new(av.len(), |j: int| Val::Int(cnt_val(av[j], m)))
}

/// The selected value as the tasks compute it (`star`: COUNT(*)).
pub open spec fn sel_cnt(star: bool, m: int) -> int {
    if star && m == 0 { 1 } else { m }
}

pub open spec fn kinc(keys: Seq<i64>, i: int) -> bool {
    keys[i] < keys[i + 1]
}

/// The number of passing rows of left row `i`'s key bucket.
pub open spec fn cm(keys: Seq<i64>, ix: KIx, ps: Seq<bool>, i: int) -> int {
    bm(ix, ps, kbounds(ix, keys[i] as int).0, kbounds(ix, keys[i] as int).1).len() as int
}

pub open spec fn cj_keys(keys: Seq<i64>) -> Seq<Row> {
    Seq::new(keys.len(), |i: int| ikey(keys[i] as int))
}

pub open spec fn cj_rows(keys: Seq<i64>, ix: KIx, ps: Seq<bool>, av: Seq<Agg>) -> Seq<Row> {
    Seq::new(keys.len(), |i: int| ikey(keys[i] as int) + cnt_aggrow(av, cm(keys, ix, ps, i)))
}

pub proof fn lemma_cnt_input(db: Database, env: Row, kv: Seq<Expr>, av: Seq<Agg>, x: nat, k: int, lo: int, hi: int)
    requires
        kv == seq![Expr::Col(x)],
        x < env.len(),
        env[x as int] == Val::Int(k),
        hi <= env.len(),
        forall|j: int| 0 <= j < av.len() ==> #[trigger] cnt_agg(av[j], lo, hi),
    ensures
        group_input(db, env, kv, av) == Ok::<(Row, Row), SqlError>((ikey(k), cnt_args(av, env))),
{
    lemma_eval_exprs_step(db, env, kv);
    assert(kv.drop_last() =~= Seq::<Expr>::empty());
    lemma_eval_exprs_empty(db, env);
    assert(kv.last() == Expr::Col(x));
    assert(Seq::<Val>::empty().push(Val::Int(k)) =~= ikey(k));
    let rs = agg_arg_results(db, env, av);
    lemma_agg_arg_results_index(db, env, av);
    assert forall|j: int| 0 <= j < rs.len() implies #[trigger] rs[j] == Ok::<Val, SqlError>(cnt_args(av, env)[j]) by {
        assert(cnt_agg(av[j], lo, hi));
        match av[j] {
            Agg::CountStar => {},
            Agg::Count(e) => {
                match e {
                    Expr::Col(p) => {
                        assert(eval_expr(db, env, e) == Ok::<Val, SqlError>(env[p as int]));
                    },
                    _ => {},
                }
            },
            _ => {},
        }
    }
    lemma_collect_all(rs, cnt_args(av, env));
}

pub proof fn lemma_count_nn(vs: Seq<Val>)
    ensures
        (forall|q: int| 0 <= q < vs.len() ==> !(#[trigger] vs[q] is Null)) ==> count_non_null(vs) == vs.len(),
        (forall|q: int| 0 <= q < vs.len() ==> (#[trigger] vs[q] is Null)) ==> count_non_null(vs) == 0,
    decreases vs.len(),
{
    if vs.len() > 0 {
        let d = vs.drop_last();
        lemma_count_nn(d);
        assert forall|q: int| 0 <= q < d.len() implies d[q] == vs[q] by {}
        if forall|q: int| 0 <= q < vs.len() ==> !(#[trigger] vs[q] is Null) {
            assert forall|q: int| 0 <= q < d.len() implies !(#[trigger] d[q] is Null) by {
                assert(d[q] == vs[q]);
            }
            assert(!(vs[vs.len() - 1] is Null));
        }
        if forall|q: int| 0 <= q < vs.len() ==> (#[trigger] vs[q] is Null) {
            assert forall|q: int| 0 <= q < d.len() implies (#[trigger] d[q] is Null) by {
                assert(d[q] == vs[q]);
            }
            assert(vs[vs.len() - 1] is Null);
        }
    }
}

// ------------------------------------------------------------------------------------------- group members

pub proof fn lemma_members_concat(ks1: Seq<Row>, a1: Seq<Row>, ks2: Seq<Row>, a2: Seq<Row>, k: Row)
    requires
        ks1.len() == a1.len(),
        ks2.len() == a2.len(),
    ensures
        group_members(ks1 + ks2, a1 + a2, k) == group_members(ks1, a1, k) + group_members(ks2, a2, k),
    decreases ks2.len(),
{
    if ks2.len() == 0 {
        assert(ks1 + ks2 =~= ks1);
        assert(a1 + a2 =~= a1);
        assert(group_members(ks1, a1, k) + Seq::<Row>::empty() =~= group_members(ks1, a1, k));
    } else {
        lemma_members_concat(ks1, a1, ks2.drop_last(), a2.drop_last(), k);
        assert((ks1 + ks2).drop_last() =~= ks1 + ks2.drop_last());
        assert((a1 + a2).drop_last() =~= a1 + a2.drop_last());
        assert((ks1 + ks2).last() == ks2.last());
        assert((a1 + a2).last() == a2.last());
        let m1 = group_members(ks1, a1, k);
        let m2 = group_members(ks2.drop_last(), a2.drop_last(), k);
        assert((m1 + m2).push(a2.last()) =~= m1 + m2.push(a2.last()));
    }
}

pub proof fn lemma_members_uniform(ks: Seq<Row>, args: Seq<Row>, k0: Row, k: Row)
    requires
        ks.len() == args.len(),
        forall|q: int| 0 <= q < ks.len() ==> #[trigger] ks[q] == k0,
    ensures
        group_members(ks, args, k) == if row_not_distinct(k0, k) { args } else { Seq::<Row>::empty() },
    decreases ks.len(),
{
    if ks.len() > 0 {
        let kd = ks.drop_last();
        assert forall|q: int| 0 <= q < kd.len() implies #[trigger] kd[q] == k0 by {
            assert(kd[q] == ks[q]);
        }
        lemma_members_uniform(kd, args.drop_last(), k0, k);
        assert(ks.last() == k0);
        if row_not_distinct(k0, k) {
            assert(args.drop_last().push(args.last()) =~= args);
        }
    } else {
        assert(args =~= Seq::<Row>::empty());
    }
}

// ------------------------------------------------------------------------------------------- the counted join

/// The facts of the counted join: left rows with strictly increasing integer keys at position `x`, the right rows
/// with an index of column `cr` and pass flags `ps`, the ON truths (`True`: same key and passing), counting
/// aggregates (a counted right column holds integers) and the one key `#x`.
pub open spec fn cj_ok(c: Row, lrows: Seq<Row>, rrows: Seq<Row>, tm: Seq<Seq<Truth>>, w: nat, keys: Seq<i64>, ix: KIx,
    ps: Seq<bool>, cr: int, x: nat, wl: nat, kv: Seq<Expr>, av: Seq<Agg>) -> bool {
    &&& keys.len() == lrows.len()
    &&& tm.len() == lrows.len()
    &&& rrows.len() < NULL_ID
    &&& kix_ok(ix, rrows, cr)
    &&& ps.len() == rrows.len()
    &&& 0 <= cr
    &&& kv == seq![Expr::Col(x)]
    &&& c.len() <= x < c.len() + wl
    &&& forall|i: int| 0 <= i < lrows.len() ==> (#[trigger] lrows[i]).len() == wl && (c + lrows[i])[x as int] == Val::Int(keys[i] as int)
    &&& forall|j: int| 0 <= j < rrows.len() ==> (#[trigger] rrows[j]).len() == w
    &&& forall|i: int| 0 <= i < tm.len() ==> (#[trigger] tm[i]).len() == rrows.len()
    &&& forall|i: int, j: int| 0 <= i < lrows.len() && 0 <= j < rrows.len() ==>
            (#[trigger] tm[i][j] is True) == (rrows[j][cr] == Val::Int(keys[i] as int) && ps[j])
    &&& forall|i: int, k: int| 0 <= i < k < lrows.len() ==> #[trigger] keys[i] < #[trigger] keys[k]
    &&& forall|q: int| 0 <= q < av.len() ==> #[trigger] cnt_agg(av[q], (c.len() + wl) as int, (c.len() + wl + w) as int)
    &&& forall|q: int, j: int| 0 <= q < av.len() && 0 <= j < rrows.len() ==> #[trigger] cnt_rint(av[q], rrows[j], (c.len() + wl) as int)
}

/// A counted column of environment row `env` is NULL exactly when the left row has no match (`m == 0`).
pub open spec fn cnt_nn(a: Agg, env: Row, m: int) -> bool {
    match a {
        Agg::Count(Expr::Col(p)) => (env[p as int] is Null) == (m == 0),
        _ => true,
    }
}

pub proof fn lemma_bm_len(ix: KIx, ps: Seq<bool>, b: int, k: int)
    requires b <= k,
    ensures bm(ix, ps, b, k).len() <= k - b,
    decreases k - b,
{
    if k > b {
        lemma_bm_len(ix, ps, b, k - 1);
    }
}

pub proof fn lemma_cj_rows(c: Row, lrows: Seq<Row>, rrows: Seq<Row>, tm: Seq<Seq<Truth>>, w: nat, keys: Seq<i64>,
    ix: KIx, ps: Seq<bool>, cr: int, x: nat, wl: nat, kv: Seq<Expr>, av: Seq<Agg>, i: int)
    requires
        cj_ok(c, lrows, rrows, tm, w, keys, ix, ps, cr, x, wl, kv, av),
        0 <= i < lrows.len(),
    ensures
        ({
            let b = left_join_one(lrows[i], rrows, tm[i], w);
            let m = cm(keys, ix, ps, i);
            &&& 0 <= m < NULL_ID
            &&& b.len() == if m == 0 { 1 } else { m }
            &&& forall|q: int| 0 <= q < b.len() ==> (c + #[trigger] b[q]).len() == c.len() + wl + w
                    && (c + b[q])[x as int] == Val::Int(keys[i] as int)
                    && forall|jj: int| 0 <= jj < av.len() ==> #[trigger] cnt_nn(av[jj], c + b[q], m)
        }),
{
    let l = lrows[i];
    let t = tm[i];
    let v = keys[i] as int;
    let base = (c.len() + wl) as int;
    let b = left_join_one(l, rrows, t, w);
    let (kb, ke) = kbounds(ix, v);
    let mm = bm(ix, ps, kb, ke);
    assert(kix_facts(ix, rrows, cr, v));
    assert forall|j: int| 0 <= j < rrows.len() implies (#[trigger] t[j] is True) == (rrows[j][cr] == Val::Int(v) && ps[j]) by {
        assert(tm[i][j] == t[j]);
    }
    lemma_bucket_all(rrows, t, ix, ps, cr, v);
    lemma_bm_bound(ix, ps, rrows, cr, v, ke);
    lemma_bm_len(ix, ps, kb, ke);
    let matched = keep_true(rrows, t);
    assert(matched == gather_rows(rrows, mm));
    let m = mm.len() as int;
    assert(m == cm(keys, ix, ps, i));
    assert(l.len() == wl);
    assert((c + l)[x as int] == Val::Int(v));
    assert forall|q: int| 0 <= q < b.len() implies (c + #[trigger] b[q]).len() == base + w
        && (c + b[q])[x as int] == Val::Int(v)
        && forall|jj: int| 0 <= jj < av.len() ==> #[trigger] cnt_nn(av[jj], c + b[q], m) by {
        if m == 0 {
            assert(b[q] == l + null_row(w));
        } else {
            let r = rrows[mm[q] as int];
            assert(b[q] == l + r);
            assert(r.len() == w);
        }
        assert((c + b[q])[x as int] == (c + l)[x as int]);
        assert forall|jj: int| 0 <= jj < av.len() implies #[trigger] cnt_nn(av[jj], c + b[q], m) by {
            assert(cnt_agg(av[jj], base, base + w as int));
            match av[jj] {
                Agg::Count(e) => {
                    match e {
                        Expr::Col(p) => {
                            if m == 0 {
                                assert((c + b[q])[p as int] == null_row(w)[p - base]);
                            } else {
                                let jr = mm[q] as int;
                                let r = rrows[jr];
                                assert((c + b[q])[p as int] == r[p - base]);
                                assert(cnt_rint(av[jj], rrows[jr], base));
                            }
                        },
                        _ => {},
                    }
                },
                _ => {},
            }
        }
    }
}

pub proof fn lemma_cnt_col(av: Seq<Agg>, envs: Seq<Row>, args: Seq<Row>, m: int, j: int, lo: int, hi: int)
    requires
        0 <= j < av.len(),
        cnt_agg(av[j], lo, hi),
        0 <= m < NULL_ID,
        envs.len() == if m == 0 { 1 } else { m },
        args.len() == envs.len(),
        forall|q: int| 0 <= q < envs.len() ==> #[trigger] args[q] == cnt_args(av, envs[q]),
        forall|q: int| 0 <= q < envs.len() ==> #[trigger] cnt_nn(av[j], envs[q], m),
    ensures
        agg_value(av[j], column(args, j)) == Ok::<Val, SqlError>(Val::Int(cnt_val(av[j], m))),
        agg_order_free(av[j], column(args, j)),
{
    let col = column(args, j);
    assert(col.len() == envs.len());
    assert forall|q: int| 0 <= q < col.len() implies #[trigger] col[q] == cnt_arg(av[j], envs[q]) by {
        assert(args[q] == cnt_args(av, envs[q]));
    }
    lemma_count_nn(col);
    match av[j] {
        Agg::CountStar => {
            assert(int_in_range(IntKind::Int8, envs.len() as int));
        },
        Agg::Count(e) => {
            match e {
                Expr::Col(p) => {
                    if m == 0 {
                        assert forall|q: int| 0 <= q < col.len() implies (#[trigger] col[q] is Null) by {
                            assert(cnt_nn(av[j], envs[q], m));
                        }
                    } else {
                        assert forall|q: int| 0 <= q < col.len() implies !(#[trigger] col[q] is Null) by {
                            assert(cnt_nn(av[j], envs[q], m));
                        }
                    }
                    assert(int_in_range(IntKind::Int8, m));
                },
                _ => {},
            }
        },
        _ => {},
    }
}

pub proof fn lemma_cj_block(db: Database, c: Row, lrows: Seq<Row>, rrows: Seq<Row>, tm: Seq<Seq<Truth>>, w: nat, keys: Seq<i64>,
    ix: KIx, ps: Seq<bool>, cr: int, x: nat, wl: nat, kv: Seq<Expr>, av: Seq<Agg>, i: int)
    requires
        cj_ok(c, lrows, rrows, tm, w, keys, ix, ps, cr, x, wl, kv, av),
        0 <= i < lrows.len(),
    ensures
        ({
            let b = left_join_one(lrows[i], rrows, tm[i], w);
            &&& b.len() >= 1
            &&& forall|q: int| 0 <= q < b.len() ==> #[trigger] group_input(db, c + b[q], kv, av)
                    == Ok::<(Row, Row), SqlError>((ikey(keys[i] as int), cnt_args(av, c + b[q])))
            &&& agg_row(av, gargs_of(db, c, b, kv, av)) == Ok::<Row, SqlError>(cnt_aggrow(av, cm(keys, ix, ps, i)))
            &&& aggs_order_free(av, gargs_of(db, c, b, kv, av))
        }),
{
    let v = keys[i] as int;
    let base = (c.len() + wl) as int;
    let b = left_join_one(lrows[i], rrows, tm[i], w);
    let m = cm(keys, ix, ps, i);
    lemma_cj_rows(c, lrows, rrows, tm, w, keys, ix, ps, cr, x, wl, kv, av, i);
    assert forall|q: int| 0 <= q < b.len() implies #[trigger] group_input(db, c + b[q], kv, av)
        == Ok::<(Row, Row), SqlError>((ikey(v), cnt_args(av, c + b[q]))) by {
        lemma_cnt_input(db, c + b[q], kv, av, x, v, base, base + w as int);
    }
    let args = gargs_of(db, c, b, kv, av);
    let envs = Seq::new(b.len(), |q: int| c + b[q]);
    assert forall|q: int| 0 <= q < envs.len() implies #[trigger] args[q] == cnt_args(av, envs[q]) by {
        assert(group_input(db, c + b[q], kv, av) == Ok::<(Row, Row), SqlError>((ikey(v), cnt_args(av, c + b[q]))));
    }
    let vr = Seq::new(av.len(), |j: int| agg_value(av[j], column(args, j)));
    assert forall|j: int| 0 <= j < vr.len() implies #[trigger] vr[j] == Ok::<Val, SqlError>(cnt_aggrow(av, m)[j])
        && agg_order_free(av[j], column(args, j)) by {
        assert forall|q: int| 0 <= q < envs.len() implies #[trigger] cnt_nn(av[j], envs[q], m) by {
            assert(envs[q] == c + b[q]);
        }
        lemma_cnt_col(av, envs, args, m, j, base, base + w as int);
    }
    lemma_collect_all(vr, cnt_aggrow(av, m));
    assert(agg_row(av, args) == collect(vr));
    assert forall|j: int| 0 <= j < av.len() implies #[trigger] agg_order_free(av[j], column(args, j)) by {
        assert(vr[j] == agg_value(av[j], column(args, j)));
    }
}

pub proof fn lemma_cj_prefix(db: Database, c: Row, lrows: Seq<Row>, rrows: Seq<Row>, tm: Seq<Seq<Truth>>, w: nat, keys: Seq<i64>,
    ix: KIx, ps: Seq<bool>, cr: int, x: nat, wl: nat, kv: Seq<Expr>, av: Seq<Agg>, k: int)
    requires
        cj_ok(c, lrows, rrows, tm, w, keys, ix, ps, cr, x, wl, kv, av),
        0 <= k <= lrows.len(),
    ensures
        ({
            let rows = left_join_rows(lrows.take(k), rrows, tm.take(k), w);
            let ks = keys_of(db, c, rows, kv, av);
            let args = gargs_of(db, c, rows, kv, av);
            &&& forall|q: int| 0 <= q < rows.len() ==> #[trigger] group_input(db, c + rows[q], kv, av) is Ok
                    && cj_keys(keys).contains(ks[q])
            &&& forall|i: int| 0 <= i < lrows.len() ==> #[trigger] group_members(ks, args, ikey(keys[i] as int))
                    == if i < k { gargs_of(db, c, left_join_one(lrows[i], rrows, tm[i], w), kv, av) } else { Seq::<Row>::empty() }
            &&& forall|i: int| 0 <= i < k ==> ks.contains(#[trigger] ikey(keys[i] as int))
        }),
    decreases k,
{
    let rows = left_join_rows(lrows.take(k), rrows, tm.take(k), w);
    let ks = keys_of(db, c, rows, kv, av);
    let args = gargs_of(db, c, rows, kv, av);
    if k == 0 {
        assert(lrows.take(0).len() == 0);
        assert(rows =~= Seq::<Row>::empty());
        assert forall|i: int| 0 <= i < lrows.len() implies #[trigger] group_members(ks, args, ikey(keys[i] as int))
            == Seq::<Row>::empty() by {
            assert(ks.len() == 0);
        }
    } else {
        lemma_cj_prefix(db, c, lrows, rrows, tm, w, keys, ix, ps, cr, x, wl, kv, av, k - 1);
        let r0 = left_join_rows(lrows.take(k - 1), rrows, tm.take(k - 1), w);
        let ks0 = keys_of(db, c, r0, kv, av);
        let a0 = gargs_of(db, c, r0, kv, av);
        let b = left_join_one(lrows[k - 1], rrows, tm[k - 1], w);
        let kb = keys_of(db, c, b, kv, av);
        let ab = gargs_of(db, c, b, kv, av);
        let li = lrows.take(k);
        let ti = tm.take(k);
        assert(li.drop_last() =~= lrows.take(k - 1));
        assert(ti.drop_last() =~= tm.take(k - 1));
        assert(li.last() == lrows[k - 1]);
        assert(ti.last() == tm[k - 1]);
        assert(rows == r0 + b);
        assert(ks =~= ks0 + kb);
        assert(args =~= a0 + ab);
        lemma_cj_block(db, c, lrows, rrows, tm, w, keys, ix, ps, cr, x, wl, kv, av, k - 1);
        let k0 = ikey(keys[k - 1] as int);
        assert forall|q: int| 0 <= q < kb.len() implies #[trigger] kb[q] == k0 by {
            assert(group_input(db, c + b[q], kv, av) == Ok::<(Row, Row), SqlError>((k0, cnt_args(av, c + b[q]))));
        }
        assert(cj_keys(keys)[k - 1] == k0);
        // rows and keys
        assert forall|q: int| 0 <= q < rows.len() implies #[trigger] group_input(db, c + rows[q], kv, av) is Ok
            && cj_keys(keys).contains(ks[q]) by {
            if q < r0.len() {
                assert(rows[q] == r0[q]);
                assert(ks[q] == ks0[q]);
                assert(group_input(db, c + r0[q], kv, av) is Ok);
            } else {
                let q2 = q - r0.len();
                assert(rows[q] == b[q2]);
                assert(ks[q] == kb[q2]);
                assert(group_input(db, c + b[q2], kv, av) is Ok);
            }
        }
        // members
        assert forall|i: int| 0 <= i < lrows.len() implies #[trigger] group_members(ks, args, ikey(keys[i] as int))
            == if i < k { gargs_of(db, c, left_join_one(lrows[i], rrows, tm[i], w), kv, av) } else { Seq::<Row>::empty() } by {
            let ki = ikey(keys[i] as int);
            lemma_members_concat(ks0, a0, kb, ab, ki);
            lemma_members_uniform(kb, ab, k0, ki);
            lemma_ikey_nd(keys[k - 1] as int, keys[i] as int);
            assert(group_members(ks0, a0, ki) == if i < k - 1 { gargs_of(db, c, left_join_one(lrows[i], rrows, tm[i], w), kv, av) }
                else { Seq::<Row>::empty() });
            if i < k - 1 {
                assert(keys[i] < keys[k - 1]);
                assert(group_members(ks, args, ki) =~= group_members(ks0, a0, ki));
            } else if i == k - 1 {
                assert(group_members(ks, args, ki) =~= ab);
            } else {
                assert(keys[k - 1] < keys[i]);
                assert(group_members(ks, args, ki) =~= Seq::<Row>::empty());
            }
        }
        // every key so far occurs
        assert forall|i: int| 0 <= i < k implies ks.contains(#[trigger] ikey(keys[i] as int)) by {
            if i < k - 1 {
                assert(ks0.contains(ikey(keys[i] as int)));
                let q = choose|q: int| 0 <= q < ks0.len() && ks0[q] == ikey(keys[i] as int);
                assert(ks[q] == ks0[q]);
            } else {
                assert(kb[0] == k0);
                assert(ks[r0.len() as int] == kb[0]);
            }
        }
    }
}

pub proof fn lemma_cj_tags(ks: Seq<Row>, keys: Seq<i64>, tags: Seq<(u8, u32)>)
    requires
        tags == seq![(2u8, 0u32)],
        forall|q: int| 0 <= q < ks.len() ==> cj_keys(keys).contains(#[trigger] ks[q]),
    ensures
        rows_tagged(ks, ks.len() as int, tags),
{
    let outkeys = cj_keys(keys);
    assert forall|q: int| 0 <= q < ks.len() implies (#[trigger] ks[q]).len() == tags.len() by {
        assert(outkeys.contains(ks[q]));
    }
    assert forall|q: int, p: int| 0 <= q < ks.len() && 0 <= p < tags.len() implies has_tag(#[trigger] ks[q][p], tags[p]) by {
        assert(outkeys.contains(ks[q]));
        let i = choose|i: int| 0 <= i < outkeys.len() && outkeys[i] == ks[q];
        assert(p == 0);
        assert(ks[q][0] == Val::Int(keys[i] as int));
    }
}

pub proof fn lemma_cj_nodup(keys: Seq<i64>)
    requires
        forall|i: int, k: int| 0 <= i < k < keys.len() ==> #[trigger] keys[i] < #[trigger] keys[k],
    ensures
        cj_keys(keys).no_duplicates(),
{
    let outkeys = cj_keys(keys);
    assert forall|i: int, k: int| 0 <= i < outkeys.len() && 0 <= k < outkeys.len() && i != k implies outkeys[i] != outkeys[k] by {
        if i < k {
            assert(keys[i] < keys[k]);
        } else {
            assert(keys[k] < keys[i]);
        }
        assert(outkeys[i][0] == Val::Int(keys[i] as int));
        assert(outkeys[k][0] == Val::Int(keys[k] as int));
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_cj_group(db: Database, c: Row, input: Query, lrows: Seq<Row>, rrows: Seq<Row>, tm: Seq<Seq<Truth>>, w: nat,
    keys: Seq<i64>, ix: KIx, ps: Seq<bool>, cr: int, x: nat, wl: nat, kv: Seq<Expr>, av: Seq<Agg>)
    requires
        cj_ok(c, lrows, rrows, tm, w, keys, ix, ps, cr, x, wl, kv, av),
        bag_ok(db, c, input, left_join_rows(lrows, rrows, tm, w)),
    ensures
        bag_ok(db, c, Query::GroupBy { keys: kv, aggs: av, input: Box::new(input) }, cj_rows(keys, ix, ps, av)),
{
    hide(group_input);
    hide(eval_exprs);
    hide(agg_args);
    hide(left_join_rows);
    let n = lrows.len() as int;
    lemma_cj_prefix(db, c, lrows, rrows, tm, w, keys, ix, ps, cr, x, wl, kv, av, n);
    assert(lrows.take(n) =~= lrows);
    assert(tm.take(n) =~= tm);
    let rows = left_join_rows(lrows, rrows, tm, w);
    let ks = keys_of(db, c, rows, kv, av);
    let args = gargs_of(db, c, rows, kv, av);
    let outkeys = cj_keys(keys);
    let aggrows = Seq::new(n as nat, |i: int| cnt_aggrow(av, cm(keys, ix, ps, i)));
    let mrows = cj_rows(keys, ix, ps, av);
    let tags = seq![(2u8, 0u32)];
    lemma_cj_tags(ks, keys, tags);
    lemma_cj_nodup(keys);
    assert forall|o: int| 0 <= o < outkeys.len() implies ks.contains(#[trigger] outkeys[o]) by {
        assert(ks.contains(ikey(keys[o] as int)));
    }
    assert forall|q: int| 0 <= q < rows.len() implies outkeys.contains(#[trigger] ks[q]) by {}
    assert forall|o: int| 0 <= o < outkeys.len() implies #[trigger] mrows[o] == outkeys[o] + aggrows[o] by {}
    assert forall|o: int|
        #![trigger agg_row(av, group_members(ks, args, outkeys[o]))]
        #![trigger aggs_order_free(av, group_members(ks, args, outkeys[o]))]
        0 <= o < outkeys.len() implies agg_row(av, group_members(ks, args, outkeys[o])) == Ok::<Row, SqlError>(aggrows[o])
        && aggs_order_free(av, group_members(ks, args, outkeys[o])) by {
        assert(group_members(ks, args, ikey(keys[o] as int)) == gargs_of(db, c, left_join_one(lrows[o], rrows, tm[o], w), kv, av));
        lemma_cj_block(db, c, lrows, rrows, tm, w, keys, ix, ps, cr, x, wl, kv, av, o);
    }
    lemma_group_link(db, c, rows, input, kv, av, tags, outkeys, aggrows, mrows);
}

// ------------------------------------------------------------------------------------------- counting tasks

fn bucket_count(ix: &KIx, kv: i64, Ghost(rows): Ghost<Seq<Row>>, Ghost(cr): Ghost<int>, has: bool, flags: &Vec<Vec<u64>>,
    Ghost(ps): Ghost<Seq<bool>>) -> (m: u64)
    requires
        kix_ok(*ix, rows, cr),
        flags_ok(has, flags@, ps),
        ps.len() == rows.len(),
    ensures
        m as int == bm(*ix, ps, kbounds(*ix, kv as int).0, kbounds(*ix, kv as int).1).len(),
        m <= rows.len(),
    no_unwind
{
    let (b, e) = kix_range(ix, kv, Ghost(rows), Ghost(cr));
    let mut m: u64 = 0;
    let mut p: usize = b;
    while p < e
        invariant
            kix_ok(*ix, rows, cr),
            flags_ok(has, flags@, ps),
            ps.len() == rows.len(),
            (b as int, e as int) == kbounds(*ix, kv as int),
            kix_facts(*ix, rows, cr, kv as int),
            b <= p <= e,
            e <= rows.len(),
            m as int == bm(*ix, ps, b as int, p as int).len(),
            m <= p - b,
        decreases e - p,
    {
        proof {
            assert(0 <= kix_row(*ix, p as int) < rows.len());
            lemma_bm_step(*ix, ps, b as int, p as int);
        }
        let r = kix_row_exec(ix, p);
        if flag_at(has, flags, Ghost(ps), r) {
            m = m + 1;
        }
        p = p + 1;
    }
    m
}

/// The selected counts of left rows `lo .. hi` into `out[0 .. hi - lo]`; `false`: a NULL key, or keys not strictly
/// increasing inside the range.
fn cnt_range(ks: &KeySrc, Ghost(keys): Ghost<Seq<i64>>, Ghost(nul): Ghost<Seq<bool>>, ix: &KIx, Ghost(rows): Ghost<Seq<Row>>,
    Ghost(cr): Ghost<int>, has: bool, flags: &Vec<Vec<u64>>, Ghost(ps): Ghost<Seq<bool>>, star: bool, lo: usize, hi: usize,
    out: &mut Vec<i64>) -> (ok: bool)
    requires
        ks_wf(*ks),
        keys == ks_keys(*ks),
        nul == ks_nuls(*ks),
        kix_ok(*ix, rows, cr),
        flags_ok(has, flags@, ps),
        ps.len() == rows.len(),
        lo <= hi <= keys.len(),
        old(out)@.len() == hi - lo,
    ensures
        final(out)@.len() == hi - lo,
        ok ==> forall|d: int| 0 <= d < hi - lo ==> #[trigger] final(out)@[d] == sel_cnt(star, cm(keys, *ix, ps, lo + d)),
        ok ==> forall|i2: int| lo <= i2 < hi ==> !#[trigger] nul[i2],
        ok ==> forall|i: int| lo <= i && i + 1 < hi ==> #[trigger] kinc(keys, i),
    no_unwind
{
    let mut prev: i64 = 0;
    let mut i: usize = lo;
    while i < hi
        invariant
            ks_wf(*ks),
            keys == ks_keys(*ks),
            nul == ks_nuls(*ks),
            kix_ok(*ix, rows, cr),
            flags_ok(has, flags@, ps),
            ps.len() == rows.len(),
            lo <= i <= hi,
            hi <= keys.len(),
            out@.len() == hi - lo,
            forall|d: int| 0 <= d < i - lo ==> #[trigger] out@[d] == sel_cnt(star, cm(keys, *ix, ps, lo + d)),
            forall|i2: int| lo <= i2 < i ==> !#[trigger] nul[i2],
            forall|i2: int| lo <= i2 && i2 + 1 < i ==> #[trigger] kinc(keys, i2),
            i > lo ==> prev == keys[i - 1],
        decreases hi - i,
    {
        let (kv, kn) = key_at(ks, i);
        if kn {
            return false;
        }
        if i > lo && kv <= prev {
            return false;
        }
        let m = bucket_count(ix, kv, Ghost(rows), Ghost(cr), has, flags, Ghost(ps));
        let v: i64 = if star && m == 0 { 1 } else { m as i64 };
        let ghost o0 = out@;
        put(out, i - lo, v);
        proof {
            assert(v as int == sel_cnt(star, cm(keys, *ix, ps, i as int)));
            assert forall|d: int| 0 <= d < i + 1 - lo implies #[trigger] out@[d] == sel_cnt(star, cm(keys, *ix, ps, lo + d)) by {
                if d < i - lo {
                    assert(out@[d] == o0[d]);
                }
            }
        }
        prev = kv;
        i = i + 1;
    }
    true
}

/// One counting task: the selected counts of left rows `lo .. hi` into its preallocated buffer.
pub struct CntTask {
    pub ks: KeySrc,
    pub keys: Ghost<Seq<i64>>,
    pub nul: Ghost<Seq<bool>>,
    pub ix: KIx,
    pub rows: Ghost<Seq<Row>>,
    pub cr: Ghost<int>,
    pub has: bool,
    pub flags: Arc<Vec<Vec<u64>>>,
    pub ps: Ghost<Seq<bool>>,
    pub star: bool,
    pub lo: usize,
    pub hi: usize,
    pub buf: Vec<i64>,
}

impl WorkerTask for CntTask {
    type Output = (Vec<i64>, bool);

    open spec fn pre(&self) -> bool {
        &&& ks_wf(self.ks)
        &&& self.keys@ == ks_keys(self.ks)
        &&& self.nul@ == ks_nuls(self.ks)
        &&& kix_ok(self.ix, self.rows@, self.cr@)
        &&& flags_ok(self.has, (*self.flags)@, self.ps@)
        &&& self.ps@.len() == self.rows@.len()
        &&& self.lo <= self.hi <= self.keys@.len()
        &&& self.buf@.len() == self.hi - self.lo
    }

    open spec fn post(&self, out: (Vec<i64>, bool)) -> bool {
        &&& out.0@.len() == self.hi - self.lo
        &&& out.1 ==> forall|d: int| 0 <= d < self.hi - self.lo ==>
                #[trigger] out.0@[d] == sel_cnt(self.star, cm(self.keys@, self.ix, self.ps@, self.lo + d))
        &&& out.1 ==> forall|i2: int| self.lo <= i2 < self.hi ==> !#[trigger] self.nul@[i2]
        &&& out.1 ==> forall|i: int| self.lo <= i && i + 1 < self.hi ==> #[trigger] kinc(self.keys@, i)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: (Vec<i64>, bool)) {
        let CntTask { ks, keys, nul, ix, rows, cr, has, flags, ps, star, lo, hi, buf } = self;
        let mut b = buf;
        let ok = cnt_range(&ks, keys, nul, &ix, rows, cr, has, &*flags, ps, star, lo, hi, &mut b);
        (b, ok)
    }
}

/// The selected count of every left row (in left order, on up to `workers` tasks), with the left keys checked
/// non-NULL and strictly increasing (`None`: a check failed, or a worker failed).
#[verifier::spinoff_prover]
fn cnt_probe(ks: KeySrc, Ghost(keys): Ghost<Seq<i64>>, Ghost(nul): Ghost<Seq<bool>>, ix: KIx, Ghost(rows): Ghost<Seq<Row>>,
    Ghost(cr): Ghost<int>, has: bool, flags: Vec<Vec<u64>>, Ghost(ps): Ghost<Seq<bool>>, star: bool, workers: usize,
    dispatch: &mut Dispatch) -> (r: Option<Vec<i64>>)
    requires
        ks_wf(ks),
        keys == ks_keys(ks),
        nul == ks_nuls(ks),
        kix_ok(ix, rows, cr),
        flags_ok(has, flags@, ps),
        ps.len() == rows.len(),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(v) ==> {
            &&& v@.len() == keys.len()
            &&& forall|i: int| 0 <= i < keys.len() ==> #[trigger] v@[i] == sel_cnt(star, cm(keys, ix, ps, i))
            &&& forall|i: int| 0 <= i < keys.len() ==> !#[trigger] nul[i]
            &&& forall|i: int, k: int| 0 <= i < k < keys.len() ==> #[trigger] keys[i] < #[trigger] keys[k]
        },
{
    let nl = ks_count(&ks);
    let fa = Arc::new(flags);
    let mut nt: usize = 1;
    if workers > 1 && nl >= 2 * PROBE_MIN_ROWS {
        nt = nl / PROBE_MIN_ROWS;
        if nt > workers {
            nt = workers;
        }
    }
    let size = nl / nt;
    proof {
        assert(size * nt <= nl) by (nonlinear_arith) requires size == nl / nt, nt >= 1;
    }
    let mut tasks: Vec<CntTask> = Vec::new();
    let mut i: usize = 0;
    while i < nt
        invariant
            i <= nt,
            1 <= nt <= MAX_WORKERS,
            size * nt <= nl,
            nl == keys.len(),
            ks_wf(ks),
            keys == ks_keys(ks),
            nul == ks_nuls(ks),
            kix_ok(ix, rows, cr),
            flags_ok(has, (*fa)@, ps),
            ps.len() == rows.len(),
            tasks@.len() == i,
            forall|q: int| 0 <= q < i ==> {
                &&& (#[trigger] tasks@[q]).pre()
                &&& tasks@[q].keys@ == keys
                &&& tasks@[q].nul@ == nul
                &&& tasks@[q].ix == ix
                &&& tasks@[q].ps@ == ps
                &&& tasks@[q].star == star
                &&& tasks@[q].lo == chunk_lo(q, size as int, nt as int, nl as int)
                &&& tasks@[q].hi == chunk_lo(q + 1, size as int, nt as int, nl as int)
            },
        decreases nt - i,
    {
        proof {
            lemma_cbnd(i as int, size as int, nt as int, nl as int);
            assert(i * size <= nl) by (nonlinear_arith) requires i < nt, size * nt <= nl, size >= 0;
            assert((i + 1) * size == i * size + size) by (nonlinear_arith);
            if i + 1 < nt {
                assert((i + 1) * size <= nl) by (nonlinear_arith) requires i + 1 < nt, size * nt <= nl, size >= 0;
            }
        }
        let lo = i * size;
        let hi = if i + 1 == nt { nl } else { lo + size };
        proof {
            assert(lo as int == chunk_lo(i as int, size as int, nt as int, nl as int));
            assert(hi as int == chunk_lo(i + 1, size as int, nt as int, nl as int));
        }
        let task = CntTask {
            ks: ks_clone(&ks),
            keys: Ghost(keys),
            nul: Ghost(nul),
            ix,
            rows: Ghost(rows),
            cr: Ghost(cr),
            has,
            flags: fa.clone(),
            ps: Ghost(ps),
            star,
            lo,
            hi,
            buf: vec![0i64; hi - lo],
        };
        proof {
            assert(task.pre());
        }
        tasks.push(task);
        i = i + 1;
    }
    let ghost ts = tasks@;
    let outs: Vec<(Vec<i64>, bool)> = if nt == 1 {
        let mut tk = tasks;
        let t0 = tk.remove(0);
        let o = t0.run();
        let mut v: Vec<(Vec<i64>, bool)> = Vec::new();
        v.push(o);
        v
    } else {
        match fork_join(dispatch, tasks) {
            Ok(o) => o,
            Err(_) => { return None; },
        }
    };
    if outs.len() != nt {
        return None;
    }
    let ghost o0 = outs@;
    proof {
        assert forall|j: int| 0 <= j < nt implies (#[trigger] ts[j]).post(o0[j]) by {}
    }
    // The chunks in order, with the key order checked across chunk boundaries.
    let mut vals: Vec<i64> = Vec::with_capacity(nl);
    let mut q: usize = 0;
    while q < nt
        invariant
            q <= nt,
            1 <= nt <= MAX_WORKERS,
            size * nt <= nl,
            nl == keys.len(),
            ks_wf(ks),
            keys == ks_keys(ks),
            nul == ks_nuls(ks),
            o0 == outs@,
            o0.len() == nt,
            ts.len() == nt,
            forall|j: int| 0 <= j < nt ==> (#[trigger] ts[j]).post(o0[j]),
            forall|j: int| 0 <= j < nt ==> {
                &&& (#[trigger] ts[j]).keys@ == keys
                &&& ts[j].nul@ == nul
                &&& ts[j].ix == ix
                &&& ts[j].ps@ == ps
                &&& ts[j].star == star
                &&& ts[j].lo == chunk_lo(j, size as int, nt as int, nl as int)
                &&& ts[j].hi == chunk_lo(j + 1, size as int, nt as int, nl as int)
            },
            vals@.len() == chunk_lo(q as int, size as int, nt as int, nl as int),
            forall|i2: int| 0 <= i2 < vals@.len() ==> #[trigger] vals@[i2] == sel_cnt(star, cm(keys, ix, ps, i2)),
            forall|i2: int| 0 <= i2 < vals@.len() ==> !#[trigger] nul[i2],
            forall|i2: int| 0 <= i2 && i2 + 1 < vals@.len() ==> #[trigger] kinc(keys, i2),
        decreases nt - q,
    {
        proof {
            lemma_cbnd(q as int, size as int, nt as int, nl as int);
            assert(ts[q as int].post(o0[q as int]));
        }
        let lo = vals.len();
        let ok = outs[q].1;
        if !ok {
            return None;
        }
        let hi = lo + outs[q].0.len();
        proof {
            assert(hi as int == chunk_lo(q + 1, size as int, nt as int, nl as int));
        }
        if lo > 0 && lo < hi {
            let (ka, na) = key_at(&ks, lo - 1);
            let (kb, nb) = key_at(&ks, lo);
            if na || nb || ka >= kb {
                return None;
            }
        }
        let ghost v0 = vals@;
        append_i64(&mut vals, &outs[q].0);
        proof {
            lemma_merge_step(keys, nul, ix, ps, star, v0, ts[q as int], o0[q as int], vals@);
        }
        q = q + 1;
    }
    proof {
        assert(chunk_lo(nt as int, size as int, nt as int, nl as int) == nl);
        assert forall|i2: int, k: int| 0 <= i2 < k < keys.len() implies #[trigger] keys[i2] < #[trigger] keys[k] by {
            lemma_keys_chain(keys, i2, k);
        }
    }
    Some(vals)
}

proof fn lemma_merge_step(keys: Seq<i64>, nul: Seq<bool>, ix: KIx, ps: Seq<bool>, star: bool, v0: Seq<i64>, t: CntTask,
    o: (Vec<i64>, bool), vals: Seq<i64>)
    requires
        t.post(o),
        o.1,
        t.keys@ == keys,
        t.nul@ == nul,
        t.ix == ix,
        t.ps@ == ps,
        t.star == star,
        t.lo == v0.len(),
        t.hi == v0.len() + o.0@.len(),
        vals == v0 + o.0@,
        forall|i2: int| 0 <= i2 < v0.len() ==> #[trigger] v0[i2] == sel_cnt(star, cm(keys, ix, ps, i2)),
        forall|i2: int| 0 <= i2 < v0.len() ==> !#[trigger] nul[i2],
        forall|i2: int| 0 <= i2 && i2 + 1 < v0.len() ==> #[trigger] kinc(keys, i2),
        v0.len() > 0 && o.0@.len() > 0 ==> keys[v0.len() - 1] < keys[v0.len() as int],
    ensures
        forall|i2: int| 0 <= i2 < vals.len() ==> #[trigger] vals[i2] == sel_cnt(star, cm(keys, ix, ps, i2)),
        forall|i2: int| 0 <= i2 < vals.len() ==> !#[trigger] nul[i2],
        forall|i2: int| 0 <= i2 && i2 + 1 < vals.len() ==> #[trigger] kinc(keys, i2),
{
    let lo = v0.len() as int;
    assert forall|i2: int| 0 <= i2 < vals.len() implies #[trigger] vals[i2] == sel_cnt(star, cm(keys, ix, ps, i2)) by {
        if i2 < lo {
            assert(vals[i2] == v0[i2]);
        } else {
            assert(vals[i2] == o.0@[i2 - lo]);
            assert(o.0@[i2 - lo] == sel_cnt(t.star, cm(t.keys@, t.ix, t.ps@, t.lo + (i2 - lo))));
        }
    }
    assert forall|i2: int| 0 <= i2 < vals.len() implies !#[trigger] nul[i2] by {
        if i2 >= lo {
            assert(t.lo <= i2 < t.hi);
            assert(!t.nul@[i2]);
        }
    }
    assert forall|i2: int| 0 <= i2 && i2 + 1 < vals.len() implies #[trigger] kinc(keys, i2) by {
        if i2 + 1 < lo {
        } else if i2 + 1 == lo {
        } else {
            assert(t.lo <= i2 && i2 + 1 < t.hi);
            assert(kinc(t.keys@, i2));
        }
    }
}

fn append_i64(v: &mut Vec<i64>, buf: &Vec<i64>)
    ensures final(v)@ == old(v)@ + buf@,
{
    let ghost v0 = v@;
    let mut d: usize = 0;
    while d < buf.len()
        invariant
            d <= buf@.len(),
            v@ == v0 + buf@.subrange(0, d as int),
        decreases buf@.len() - d,
    {
        v.push(buf[d]);
        proof {
            assert(buf@.subrange(0, d + 1) =~= buf@.subrange(0, d as int).push(buf@[d as int]));
        }
        d = d + 1;
    }
    proof {
        assert(buf@.subrange(0, buf@.len() as int) =~= buf@);
    }
}

proof fn lemma_keys_chain(keys: Seq<i64>, i: int, k: int)
    requires
        0 <= i < k < keys.len(),
        forall|i2: int| 0 <= i2 && i2 + 1 < keys.len() ==> #[trigger] kinc(keys, i2),
    ensures keys[i] < keys[k],
    decreases k - i,
{
    if k > i + 1 {
        lemma_keys_chain(keys, i, k - 1);
        assert(kinc(keys, k - 1));
    } else {
        assert(kinc(keys, i));
    }
}

// ------------------------------------------------------------------------------------------- the entry

fn cnt_aggs_ok(aggs: &Vec<EAgg>, base: usize, wr: usize, t: usize, tabs: &Tables, Ghost(db): Ghost<Database>) -> (r: bool)
    requires
        tables_ok(tabs, db),
        t < TABLE_COUNT,
        wr == table_width(t as int),
        0 < db.tables[t as int].len(),
    ensures
        r ==> forall|q: int| 0 <= q < aggs@.len() ==> #[trigger] cnt_agg(view_aggs(aggs@)[q], base as int, base + wr),
        r ==> forall|q: int, j: int| 0 <= q < aggs@.len() && 0 <= j < db.tables[t as int].len() ==>
            #[trigger] cnt_rint(view_aggs(aggs@)[q], db.tables[t as int][j], base as int),
{
    let ghost av = view_aggs(aggs@);
    proof {
        lemma_view_aggs_index(aggs@);
        assert(table_ok(tabs, db, t as int));
    }
    let na = aggs.len();
    let mut q: usize = 0;
    while q < na
        invariant
            tables_ok(tabs, db),
            table_ok(tabs, db, t as int),
            t < TABLE_COUNT,
            wr == table_width(t as int),
            0 < db.tables[t as int].len(),
            av == view_aggs(aggs@),
            av.len() == na,
            na == aggs@.len(),
            q <= na,
            forall|q2: int| 0 <= q2 < q ==> #[trigger] cnt_agg(av[q2], base as int, base + wr),
            forall|q2: int, j: int| 0 <= q2 < q && 0 <= j < db.tables[t as int].len() ==>
                #[trigger] cnt_rint(av[q2], db.tables[t as int][j], base as int),
        decreases na - q,
    {
        proof {
            lemma_view_aggs_index(aggs@);
            assert(av[q as int] == view_agg(aggs@[q as int]));
        }
        match &aggs[q] {
            EAgg::CountStar => {},
            EAgg::Count(EExpr::Col(p)) => {
                let p = *p;
                if p < base || p - base >= wr {
                    return false;
                }
                let col = p - base;
                let is_int = match &tabs.cols[t][col] {
                    TCol::I32(_) => true,
                    TCol::I64(_) => true,
                    _ => false,
                };
                if !is_int {
                    return false;
                }
                proof {
                    assert forall|j: int| 0 <= j < db.tables[t as int].len() implies
                        #[trigger] cnt_rint(av[q as int], db.tables[t as int][j], base as int) by {
                        assert(db.tables[t as int][j][col as int] == tcol_value(tabs.cols@[t as int][col as int], j));
                    }
                }
            },
            _ => {
                return false;
            },
        }
        q = q + 1;
    }
    true
}

/// `GROUP BY ik` with `ia` over `left LEFT JOIN right ON on` (the left source `ls` evaluated already) counted per left
/// row (see the module header): the values of aggregate `jsel` per group, with the groups' rows as a ghost list
/// bag-equal to the GROUP BY outcome. `None`: not this shape, or a check failed.
#[verifier::spinoff_prover]
pub fn lj_count_vals<'a>(ls: Src<'a>, left: &'a EQuery, right: &'a EQuery, on: &'a EPred, ik: &Vec<EExpr>, ia: &'a Vec<EAgg>,
    jsel: usize, ctx: &Vec<SVal<'a>>, tabs: &Tables, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>)
    -> (r: Option<(Vec<i64>, Ghost<Seq<Row>>)>)
    requires
        1 <= workers <= MAX_WORKERS,
        tables_ok(tabs, db),
        svals_ok(ctx@),
        src_ok(db, tabs, ctx@, &ls, view_query(*left)),
        ls.posmap@.len() == query_arity(db.schema, view_query(*left)),
    ensures
        r matches Some((vals, g)) ==> {
            let lj = Query::LeftJoin { left: Box::new(view_query(*left)), right: Box::new(view_query(*right)), on: view_pred(*on) };
            let gq = Query::GroupBy { keys: view_exprs(ik@), aggs: view_aggs(ia@), input: Box::new(lj) };
            &&& bag_ok(db, svals_view(ctx@), gq, g@)
            &&& vals_col(g@, (ik@.len() + jsel) as int, vals@)
        },
{
    if jsel >= ia.len() || ik.len() != 1 {
        return None;
    }
    let (t, x, y, cr, kix) = match ix_plan(&ls, right, on, ctx, tabs, Ghost(db)) {
        Some(p) => p,
        None => { return None; },
    };
    match &ik[0] {
        EExpr::Col(i) => {
            if *i != x {
                return None;
            }
        },
        _ => { return None; },
    }
    let nr = tabs.rows[t];
    let wr = tabs.ncols[t];
    let nl = ls.rs.n;
    let wl = ls.posmap.len();
    let ml = ls.inputs.len();
    let nctx = ctx.len();
    proof {
        assert(table_ok(tabs, db, t as int));
    }
    if !cnt_aggs_ok(ia, nctx + wl, wr, t, tabs, Ghost(db)) {
        return None;
    }
    let star = match &ia[jsel] {
        EAgg::CountStar => true,
        _ => false,
    };
    let ghost c = svals_view(ctx@);
    let ghost lin = ls.inputs@;
    let ghost rin = seq![Input::<'a>::Base(t)];
    let ghost lrows = src_rows(db, lin, &ls.rs);
    let ghost rrows = db.tables[t as int];
    let ghost onp = view_pred(*on);
    let ghost kv = view_exprs(ik@);
    let ghost av = view_aggs(ia@);
    proof {
        lemma_rows_width(db, ls.inputs@, &ls.rs, ls.posmap@);
        lemma_view_exprs_index(ik@);
        lemma_view_aggs_index(ia@);
        assert(kv =~= seq![Expr::Col(x as nat)]);
    }
    // The left keys (as in `index_left_join::index_left_join`).
    let lenv = Env { ctx, tabs, inputs: &ls.inputs, posmap: &ls.posmap };
    let kc = key_column(&lenv, &ls.rs, x, Ghost(db));
    let pre: Option<(Vec<i64>, Vec<bool>)> = if kc.is_some() {
        None
    } else {
        match int_keys(&lenv, &ls.rs, x, Ghost(db)) {
            Some(p) => Some(p),
            None => { return None; },
        }
    };
    let ghost ids0 = ls.rs.ids@[0]@;
    let ghost keys0: Seq<i64> = match kc {
        Some(KeyCol::C32(v, cl)) => Seq::new(nl as nat, |i: int| if ids0[i] == NULL_ID { 0i64 } else { v@[ids0[i] as int] as i64 }),
        Some(KeyCol::C64(v, cl)) => Seq::new(nl as nat, |i: int| if ids0[i] == NULL_ID { 0i64 } else { v@[ids0[i] as int] }),
        None => pre->Some_0.0@,
    };
    let ghost nul0: Seq<bool> = match kc {
        Some(_) => Seq::new(nl as nat, |i: int| ids0[i] == NULL_ID),
        None => pre->Some_0.1@,
    };
    proof {
        assert forall|i: int| 0 <= i < lrows.len() implies #[trigger] key_row_ok(c, lrows[i], x as nat, keys0[i], nul0[i]) by {
            assert(env_row(db, &lenv, src_tuple(&ls.rs, i)) == c + lrows[i]);
            assert(x < env_row(db, &lenv, src_tuple(&ls.rs, i)).len());
        }
        match kc {
            Some(KeyCol::C32(v, cl)) => {
                assert forall|i: int| 0 <= i < ls.rs.n implies {
                    let id = #[trigger] ls.rs.ids@[0]@[i];
                    &&& (id == NULL_ID || (id as int) < cl)
                    &&& nul0[i] == (id == NULL_ID)
                    &&& keys0[i] == if id == NULL_ID { 0i64 } else { v@[id as int] as i64 }
                } by {
                    assert(x < env_row(db, &lenv, src_tuple(&ls.rs, i)).len());
                }
            },
            Some(KeyCol::C64(v, cl)) => {
                assert forall|i: int| 0 <= i < ls.rs.n implies {
                    let id = #[trigger] ls.rs.ids@[0]@[i];
                    &&& (id == NULL_ID || (id as int) < cl)
                    &&& nul0[i] == (id == NULL_ID)
                    &&& keys0[i] == if id == NULL_ID { 0i64 } else { v@[id as int] }
                } by {
                    assert(x < env_row(db, &lenv, src_tuple(&ls.rs, i)).len());
                }
            },
            None => {},
        }
        assert(keys_given(ls.rs, kc, pre, keys0, nul0));
    }
    // Both sides' inputs side by side (the environment of the ON condition).
    let Src { inputs: linputs, posmap: lpm, rs: lrs } = ls;
    let mut inputs = linputs;
    inputs.push(Input::Base(t));
    let rpm = table_posmap(t, wr, Ghost(db));
    let pm = concat_posmap(&lpm, &rpm, ml, Ghost(lin), Ghost(rin));
    proof {
        assert(inputs@ =~= lin + rin);
        assert forall|k: int| 0 <= k < inputs@.len() implies input_wf(db, #[trigger] &inputs@[k]) by {
            if k < lin.len() {
                assert(inputs@[k] == lin[k]);
            } else {
                assert(inputs@[k] == rin[0]);
            }
        }
    }
    let env = Env { ctx, tabs, inputs: &inputs, posmap: &pm };
    let cls = tuple_classes(&env, Ghost(db));
    let total = match &cls {
        Some(cl) => pred_total_exec(&schema_exec(), cl, on),
        None => false,
    };
    if !total {
        return None;
    }
    let mut conjs: Vec<&'a EPred> = Vec::new();
    crate::agent::relations::from_block_shape::collect_conjs(on, &mut conjs);
    proof {
        assert(conj_views(Seq::<&'a EPred>::empty()) =~= Seq::<Pred>::empty());
        assert(conj_views(conjs@) =~= and_conjs(onp));
    }
    let (cur, likes, rest) = match right_filter(&env, &conjs, ml, wl, x, y, t, workers, dispatch, Ghost(db), Ghost(lin)) {
        Some(p) => p,
        None => { return None; },
    };
    let ghost rv = conj_views(rest@);
    proof {
        let cl = cls->Some_0;
        lemma_ix_total(db, &env, cl@, lin, t, &lrs, onp);
        assert forall|q: int| 0 <= q < rv.len() implies key_eq_pred(#[trigger] rv[q], x as nat, y as nat) by {
            assert(rv[q] == view_pred(*rest@[q]));
        }
    }
    let ghost ps: Seq<bool> = Seq::new(nr as nat, |j: int| cur_has(cur, j) && likes_pass(likes@, j));
    let (has, flags) = match pass_flags(cur, likes, nr, workers, dispatch) {
        Some(p) => p,
        None => { return None; },
    };
    proof {
        assert(flags_ok(has, flags@, ps));
        assert forall|i: int| 0 <= i < lrows.len() implies if nul0[i] { (c + #[trigger] lrows[i])[x as int] is Null }
            else { (c + lrows[i])[x as int] == Val::Int(keys0[i] as int) } by {
            assert(key_row_ok(c, lrows[i], x as nat, keys0[i], nul0[i]));
        }
        assert forall|j: int, lrow: Row| 0 <= j < rrows.len() && lrow.len() == wl implies
            #[trigger] all_conj_true(db, c + lrow + rrows[j], and_conjs(onp)) == (ps[j] && all_conj_true(db, c + lrow + rrows[j], rv)) by {
        }
        lemma_ix_truth(db, c, lrows, rrows, onp, rv, x as nat, y as nat, wl as nat, cr as int, keys0, nul0, ps);
    }
    let mapped = lrs.ids.len() == 1;
    let mut lids = lrs.ids;
    let lcol: Arc<Vec<u32>> = if mapped { Arc::new(lids.remove(0)) } else { Arc::new(Vec::new()) };
    let ghost lc = (*lcol)@;
    proof {
        if mapped {
            assert(lc == lrs.ids@[0]@);
        }
    }
    let ks: KeySrc = match kc {
        Some(KeyCol::C32(col, cl)) => KeySrc::C32(col, cl, lcol),
        Some(KeyCol::C64(col, cl)) => KeySrc::C64(col, cl, lcol),
        None => match pre {
            Some((kvv, kn)) => KeySrc::Pre(Arc::new(kvv), Arc::new(kn)),
            None => { return None; },
        },
    };
    proof {
        match kc {
            Some(KeyCol::C32(col, cl)) => {
                assert forall|i: int| 0 <= i < lc.len() implies #[trigger] lc[i] == NULL_ID || (lc[i] as int) < cl by {
                    assert(lc[i] == lrs.ids@[0]@[i]);
                }
                assert(ks_keys(ks) =~= keys0) by {
                    assert forall|i: int| 0 <= i < nl implies ks_keys(ks)[i] == keys0[i] by {
                        assert(lc[i] == lrs.ids@[0]@[i]);
                    }
                }
                assert(ks_nuls(ks) =~= nul0) by {
                    assert forall|i: int| 0 <= i < nl implies ks_nuls(ks)[i] == nul0[i] by {
                        assert(lc[i] == lrs.ids@[0]@[i]);
                    }
                }
            },
            Some(KeyCol::C64(col, cl)) => {
                assert forall|i: int| 0 <= i < lc.len() implies #[trigger] lc[i] == NULL_ID || (lc[i] as int) < cl by {
                    assert(lc[i] == lrs.ids@[0]@[i]);
                }
                assert(ks_keys(ks) =~= keys0) by {
                    assert forall|i: int| 0 <= i < nl implies ks_keys(ks)[i] == keys0[i] by {
                        assert(lc[i] == lrs.ids@[0]@[i]);
                    }
                }
                assert(ks_nuls(ks) =~= nul0) by {
                    assert forall|i: int| 0 <= i < nl implies ks_nuls(ks)[i] == nul0[i] by {
                        assert(lc[i] == lrs.ids@[0]@[i]);
                    }
                }
            },
            None => {
                assert(ks_keys(ks) =~= keys0);
                assert(ks_nuls(ks) =~= nul0);
            },
        }
        assert(ks_wf(ks));
    }
    let vals = match cnt_probe(ks, Ghost(keys0), Ghost(nul0), kix, Ghost(rrows), Ghost(cr as int), has, flags, Ghost(ps), star,
        workers, dispatch) {
        Some(v) => v,
        None => { return None; },
    };
    let ghost w = table_width(t as int);
    let ghost tm = truth_matrix(db, c, lrows, rrows, onp);
    let ghost mrows = cj_rows(keys0, kix, ps, av);
    proof {
        let base = (c.len() + wl) as int;
        assert forall|j: int| 0 <= j < rrows.len() implies (#[trigger] rrows[j]).len() == w by {
            lemma_table_row(db, t as int, j);
        }
        assert forall|i: int| 0 <= i < lrows.len() implies (#[trigger] lrows[i]).len() == wl
            && (c + lrows[i])[x as int] == Val::Int(keys0[i] as int) by {
            assert(key_row_ok(c, lrows[i], x as nat, keys0[i], nul0[i]));
            assert(!nul0[i]);
        }
        assert forall|i: int, j: int| 0 <= i < lrows.len() && 0 <= j < rrows.len() implies
            (#[trigger] tm[i][j] is True) == (rrows[j][cr as int] == Val::Int(keys0[i] as int) && ps[j]) by {
            assert(!nul0[i]);
        }
        assert forall|q: int| 0 <= q < av.len() implies #[trigger] cnt_agg(av[q], (c.len() + wl) as int, (c.len() + wl + w) as int) by {}
        assert forall|q: int, j: int| 0 <= q < av.len() && 0 <= j < rrows.len() implies
            #[trigger] cnt_rint(av[q], rrows[j], (c.len() + wl) as int) by {}
        assert(cj_ok(c, lrows, rrows, tm, w, keys0, kix, ps, cr as int, x as nat, wl as nat, kv, av));
        // the LEFT JOIN rows are its outcome as a bag
        assert(bag_ok(db, c, Query::Table(t as nat), rrows));
        assert(db.schema == schema_spec());
        assert(query_arity(db.schema, Query::Table(t as nat)) == table_width(t as int));
        lemma_left_join_link(db, c, view_query(*left), Query::Table(t as nat), onp, lrows, rrows,
            left_join_rows(lrows, rrows, tm, w));
        assert(view_query(*right) == Query::Table(t as nat));
        let lj = Query::LeftJoin { left: Box::new(view_query(*left)), right: Box::new(view_query(*right)), on: onp };
        lemma_cj_group(db, c, lj, lrows, rrows, tm, w, keys0, kix, ps, cr as int, x as nat, wl as nat, kv, av);
        assert(cnt_agg(av[jsel as int], base, base + w as int));
        assert(star == (av[jsel as int] == Agg::CountStar));
        assert forall|o: int| 0 <= o < mrows.len() implies (1 + jsel) < (#[trigger] mrows[o]).len()
            && mrows[o][1 + jsel] == Val::Int(vals@[o] as int) by {
            assert(vals@[o] == sel_cnt(star, cm(keys0, kix, ps, o)));
            assert(ikey(keys0[o] as int).len() == 1);
            assert(mrows[o][1 + jsel] == cnt_aggrow(av, cm(keys0, kix, ps, o))[jsel as int]);
        }
        assert(ik@.len() == 1);
    }
    Some((vals, Ghost(mrows)))
}

} // verus!
