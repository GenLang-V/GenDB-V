//! The outcome of `WHERE p` over `t0 LEFT JOIN t ON <key equalities>` when every conjunct of `p` either reads the
//! left row alone (`column_references::pshort`) or is `#y IS NULL` for the right position `y` of an ON key (the anti-join
//! shape): per left row, the matched rows fail `#y IS NULL` (an ON key equality that is `True` has a non-NULL right
//! key), so a left row contributes its NULL-padded row exactly when it passes the left conjuncts and has no matching
//! right row (`anti_block`). `lemma_anti_link`: over left rows bag-equal to the left table filtered by the left
//! conjuncts, the concatenation of those blocks is a bag-equal outcome of the statement.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::spec::scalar::*;
use crate::spec::relation::{null_row, keep_true, left_join_rows, left_join_one, collect};
use crate::schema::schema_spec;
use crate::flat_tables::TABLE_COUNT;
use crate::exec::relational::domain::{left_join_results, join_results, filter_results};
use crate::engine_link::ops::{left_join_op, filter_op, lemma_eval_op, pred_keeps, lemma_filter_keeps, lemma_keep_true_as_keep};
use crate::engine_link::congruence::{on_truths, left_join_block, lemma_left_join_blocks, on_keeps};
use crate::engine_link::bag::{flat_by, lemma_flat_by_bag, lemma_flat_by_ext, lemma_keep_flat_by, kept_block};
use crate::bridge::collect::{lemma_collect_all, lemma_collect_ok};
use crate::link::join::keep;
use crate::agent::storage_access::base_tables::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::joins::left::left_join::{key_eq_pred, all_conj_true, lemma_on_conjs, lemma_and_ok, truth_matrix};
use crate::agent::relations::inputs_and_tuples::lemma_and_conjs;
use crate::agent::joins::left::left_side_conditions::*;
use crate::agent::planning::column_references::{lemma_pred_prefix, pshort};

verus! {

/// Every conjunct of the ON condition is a key equality `#x = #y` with `lo <= x < mid <= y < hi`.
pub open spec fn on_keys_ok(on: Pred, ks: Seq<(usize, usize)>, lo: nat, mid: nat, hi: nat) -> bool {
    &&& ks.len() == and_conjs(on).len()
    &&& ks.len() >= 1
    &&& forall|k: int| 0 <= k < ks.len() ==> {
        &&& lo <= (#[trigger] ks[k]).0 < mid
        &&& mid <= ks[k].1 < hi
        &&& key_eq_pred(and_conjs(on)[k], ks[k].0 as nat, ks[k].1 as nat)
    }
}

pub open spec fn is_nk(p: Pred, ks: Seq<(usize, usize)>) -> bool {
    exists|k: int| 0 <= k < ks.len() && p == Pred::IsNull(Expr::Col((#[trigger] ks[k]).1 as nat))
}

/// The WHERE conjuncts `cs`: the left conjuncts `cl` (short, each a conjunct) and key `IS NULL` tests, at least one.
pub open spec fn where_ok(cs: Seq<Pred>, cl: Seq<Pred>, n: nat, ks: Seq<(usize, usize)>) -> bool {
    &&& forall|q: int| 0 <= q < cl.len() ==> pshort(#[trigger] cl[q], n) && exists|m: int| 0 <= m < cs.len() && cs[m] == cl[q]
    &&& forall|m: int| 0 <= m < cs.len() ==> is_nk(#[trigger] cs[m], ks)
        || (pshort(cs[m], n) && exists|q: int| 0 <= q < cl.len() && cl[q] == cs[m])
    &&& exists|m: int| 0 <= m < cs.len() && is_nk(#[trigger] cs[m], ks)
}

pub open spec fn qleft(cl: Seq<Pred>, t0: nat) -> Query {
    if cl.len() == 0 { Query::Table(t0) } else { Query::Filter { pred: and_all_left(cl), input: Box::new(Query::Table(t0)) } }
}

/// The rows a left row contributes: none when some right row matches, else its NULL-padded row.
pub open spec fn anti_block(db: Database, c: Row, r: Seq<Row>, on: Pred, w: nat) -> spec_fn(Row) -> Seq<Row> {
    |l: Row| if exists|j: int| 0 <= j < r.len() && #[trigger] eval_pred(db, c + l + r[j], on) == Ok::<Truth, SqlError>(Truth::True) {
        Seq::<Row>::empty()
    } else {
        seq![l + null_row(w)]
    }
}

pub open spec fn left_pass(db: Database, c: Row, cl: Seq<Pred>) -> spec_fn(Row) -> bool {
    |l: Row| all_conj_true(db, c + l, cl)
}

pub proof fn lemma_nk_eval(db: Database, e: Row, y: nat)
    requires y < e.len(),
    ensures eval_pred(db, e, Pred::IsNull(Expr::Col(y))) == Ok::<Truth, SqlError>(truth_of(e[y as int] is Null)),
{
    assert(eval_expr(db, e, Expr::Col(y)) == Ok::<Val, SqlError>(e[y as int]));
}

pub proof fn lemma_eq_nonnull(db: Database, e: Row, q: Pred, x: nat, y: nat)
    requires
        key_eq_pred(q, x, y),
        eval_pred(db, e, q) == Ok::<Truth, SqlError>(Truth::True),
    ensures
        x < e.len(),
        y < e.len(),
        !(e[y as int] is Null),
{
    if q == (Pred::Cmp { op: CmpOp::Eq, a: Expr::Col(x), b: Expr::Col(y) }) {
        assert(eval_expr(db, e, Expr::Col(x)) is Ok);
        assert(eval_expr(db, e, Expr::Col(y)) is Ok);
        assert(cmp_truth(CmpOp::Eq, e[x as int], e[y as int]) == Ok::<Truth, SqlError>(Truth::True));
    } else {
        assert(q == (Pred::Cmp { op: CmpOp::Eq, a: Expr::Col(y), b: Expr::Col(x) }));
        assert(eval_expr(db, e, Expr::Col(x)) is Ok);
        assert(eval_expr(db, e, Expr::Col(y)) is Ok);
        assert(cmp_truth(CmpOp::Eq, e[y as int], e[x as int]) == Ok::<Truth, SqlError>(Truth::True));
    }
}

pub proof fn lemma_key_nonnull(db: Database, e: Row, on: Pred, ks: Seq<(usize, usize)>, lo: nat, mid: nat, hi: nat, k: int)
    requires
        on_keys_ok(on, ks, lo, mid, hi),
        0 <= k < ks.len(),
        eval_pred(db, e, on) == Ok::<Truth, SqlError>(Truth::True),
    ensures
        (ks[k].1 as int) < e.len(),
        !(e[ks[k].1 as int] is Null),
{
    lemma_on_conjs(db, e, on);
    let q = and_conjs(on)[k];
    assert(eval_pred(db, e, q) == Ok::<Truth, SqlError>(Truth::True));
    let (x, y) = (ks[k].0 as nat, ks[k].1 as nat);
    assert(key_eq_pred(q, x, y));
    lemma_eq_nonnull(db, e, q, x, y);
}

pub proof fn lemma_left_eval(db: Database, c: Row, cl: Seq<Pred>, t0: nat, lrows: Seq<Row>)
    requires
        db.tables.len() > t0,
        bag_ok(db, c, qleft(cl, t0), lrows),
        forall|q: int| 0 <= q < cl.len() ==> !(#[trigger] cl[q] is And),
    ensures
        eval_query(db, c, qleft(cl, t0)) == Ok::<Relation, SqlError>(keep(db.tables[t0 as int], left_pass(db, c, cl))),
        forall|i: int, q: int| 0 <= i < db.tables[t0 as int].len() && 0 <= q < cl.len() ==>
            #[trigger] eval_pred(db, c + db.tables[t0 as int][i], #[trigger] cl[q]) is Ok,
{
    let l = db.tables[t0 as int];
    let f = left_pass(db, c, cl);
    if cl.len() == 0 {
        assert forall|j: int| 0 <= j < l.len() implies f(#[trigger] l[j]) by {}
        lemma_keep_all(l, f);
    } else {
        let pa = and_all_left(cl);
        lemma_and_all_left(cl);
        lemma_eval_op(db, c, qleft(cl, t0));
        assert(eval_query(db, c, Query::Table(t0)) == Ok::<Relation, SqlError>(l));
        let rs = filter_results(db, c, l, pa);
        lemma_collect_ok(rs);
        assert forall|i: int| 0 <= i < l.len() implies #[trigger] eval_pred(db, c + l[i], pa) is Ok by {
            assert(rs[i] == eval_pred(db, c + l[i], pa));
        }
        assert forall|i: int, q: int| 0 <= i < l.len() && 0 <= q < cl.len() implies
            #[trigger] eval_pred(db, c + l[i], #[trigger] cl[q]) is Ok by {
            assert(eval_pred(db, c + l[i], pa) is Ok);
            lemma_and_ok(db, c + l[i], pa);
        }
        assert forall|i: int| 0 <= i < l.len() implies {
            &&& #[trigger] eval_pred(db, c + l[i], pa) is Ok
            &&& (eval_pred(db, c + l[i], pa)->Ok_0 is True) == f(l[i])
        } by {
            lemma_on_conjs(db, c + l[i], pa);
        }
        assert(pred_keeps(db, c, l, pa, f));
        lemma_filter_keeps(db, c, l, pa, f);
    }
}

pub proof fn lemma_where_row(db: Database, c: Row, p: Pred, cl: Seq<Pred>, ks: Seq<(usize, usize)>, l: Row, z: Row, wr: nat)
    requires
        where_ok(and_conjs(p), cl, c.len() + l.len(), ks),
        forall|k: int| 0 <= k < ks.len() ==> c.len() + l.len() <= (#[trigger] ks[k]).1 < c.len() + l.len() + wr,
        z.len() == wr,
        forall|q: int| 0 <= q < cl.len() ==> #[trigger] eval_pred(db, c + l, cl[q]) is Ok,
    ensures
        eval_pred(db, c + (l + z), p) is Ok,
        (eval_pred(db, c + (l + z), p) == Ok::<Truth, SqlError>(Truth::True)) == all_conj_true(db, c + (l + z), and_conjs(p)),
{
    let cs = and_conjs(p);
    let n = c.len() + l.len();
    let e = c + (l + z);
    assert(e =~= (c + l) + z);
    assert forall|m: int| 0 <= m < cs.len() implies #[trigger] eval_pred(db, e, cs[m]) is Ok by {
        if is_nk(cs[m], ks) {
            let k = choose|k: int| 0 <= k < ks.len() && cs[m] == Pred::IsNull(Expr::Col((#[trigger] ks[k]).1 as nat));
            assert((ks[k].1 as int) < e.len());
            lemma_nk_eval(db, e, ks[k].1 as nat);
        } else {
            let q = choose|q: int| 0 <= q < cl.len() && cl[q] == cs[m];
            lemma_pred_prefix(db, c + l, z, cs[m]);
        }
    }
    lemma_and_conjs(db, e, p);
}

pub proof fn lemma_block_keep(db: Database, c: Row, p: Pred, cl: Seq<Pred>, ks: Seq<(usize, usize)>, on: Pred, r: Seq<Row>,
    l: Row, wr: nat)
    requires
        where_ok(and_conjs(p), cl, c.len() + l.len(), ks),
        on_keys_ok(on, ks, c.len(), c.len() + l.len(), c.len() + l.len() + wr),
        forall|j: int| 0 <= j < r.len() ==> (#[trigger] r[j]).len() == wr,
        forall|j: int| 0 <= j < r.len() ==> #[trigger] eval_pred(db, c + l + r[j], on) is Ok,
        forall|q: int| 0 <= q < cl.len() ==> #[trigger] eval_pred(db, c + l, cl[q]) is Ok,
    ensures
        on_truths(db, c, r, on)(l) is Ok,
        forall|k: int| 0 <= k < left_join_block(db, c, r, on, wr)(l).len() ==>
            #[trigger] eval_pred(db, c + left_join_block(db, c, r, on, wr)(l)[k], p) is Ok,
        keep(left_join_block(db, c, r, on, wr)(l), where_pass(db, c, p))
            == guard_block(left_pass(db, c, cl), anti_block(db, c, r, on, wr))(l),
{
    let cs = and_conjs(p);
    let n = c.len() + l.len();
    let jr = join_results(db, c + l, r, on);
    let tv = Seq::new(r.len(), |j: int| eval_pred(db, c + l + r[j], on)->Ok_0);
    assert forall|j: int| 0 <= j < jr.len() implies #[trigger] jr[j] == Ok::<Truth, SqlError>(tv[j]) by {
        assert(jr[j] == eval_pred(db, c + l + r[j], on));
    }
    lemma_collect_all(jr, tv);
    assert(on_truths(db, c, r, on)(l) == Ok::<Seq<Truth>, SqlError>(tv));
    let fo = on_keeps(db, c, on, l);
    assert forall|j: int| 0 <= j < r.len() implies (#[trigger] tv[j] is True) == fo(r[j]) by {}
    lemma_keep_true_as_keep(r, tv, fo);
    let matched = keep(r, fo);
    lemma_keep_empty(r, fo);
    let g = left_join_block(db, c, r, on, wr)(l);
    assert(g == left_join_one(l, r, tv, wr));
    let fp = where_pass(db, c, p);
    let fl = left_pass(db, c, cl);
    let ha = anti_block(db, c, r, on, wr);
    let nul = null_row(wr);
    if matched.len() == 0 {
        assert(!exists|j: int| 0 <= j < r.len() && #[trigger] eval_pred(db, c + l + r[j], on) == Ok::<Truth, SqlError>(Truth::True)) by {
            assert forall|j: int| 0 <= j < r.len() implies !(#[trigger] eval_pred(db, c + l + r[j], on) == Ok::<Truth, SqlError>(Truth::True)) by {
                assert(!fo(r[j]));
            }
        }
        assert(ha(l) == seq![l + nul]);
        assert(g == seq![l + nul]);
        lemma_where_row(db, c, p, cl, ks, l, nul, wr);
        let e = c + (l + nul);
        assert(e =~= (c + l) + nul);
        // the WHERE condition on the padded row is the left conjuncts on the left row
        let ap = all_conj_true(db, e, cs);
        if ap {
            assert forall|q: int| 0 <= q < cl.len() implies eval_pred(db, c + l, #[trigger] cl[q]) == Ok::<Truth, SqlError>(Truth::True) by {
                let m = choose|m: int| 0 <= m < cs.len() && cs[m] == cl[q];
                assert(eval_pred(db, e, cs[m]) == Ok::<Truth, SqlError>(Truth::True));
                lemma_pred_prefix(db, c + l, nul, cl[q]);
            }
            assert(fl(l));
        }
        if fl(l) {
            assert forall|m: int| 0 <= m < cs.len() implies eval_pred(db, e, #[trigger] cs[m]) == Ok::<Truth, SqlError>(Truth::True) by {
                if is_nk(cs[m], ks) {
                    let k = choose|k: int| 0 <= k < ks.len() && cs[m] == Pred::IsNull(Expr::Col((#[trigger] ks[k]).1 as nat));
                    let y = ks[k].1 as int;
                    assert(e[y] == nul[y - n]);
                    lemma_nk_eval(db, e, y as nat);
                } else {
                    let q = choose|q: int| 0 <= q < cl.len() && cl[q] == cs[m];
                    assert(eval_pred(db, c + l, cl[q]) == Ok::<Truth, SqlError>(Truth::True));
                    lemma_pred_prefix(db, c + l, nul, cs[m]);
                }
            }
        }
        assert(fp(l + nul) == fl(l));
        assert(seq![l + nul].drop_last() =~= Seq::<Row>::empty());
        assert(keep(Seq::<Row>::empty(), fp) =~= Seq::<Row>::empty());
        if fl(l) {
            assert(keep(g, fp) =~= seq![l + nul]);
        } else {
            assert(keep(g, fp) =~= Seq::<Row>::empty());
        }
        assert forall|k: int| 0 <= k < g.len() implies #[trigger] eval_pred(db, c + g[k], p) is Ok by {
            assert(g[k] == l + nul);
        }
    } else {
        let j0 = lemma_keep_elem(r, fo, 0);
        assert(exists|j: int| 0 <= j < r.len() && #[trigger] eval_pred(db, c + l + r[j], on) == Ok::<Truth, SqlError>(Truth::True)) by {
            assert(fo(r[j0]));
        }
        assert(ha(l) == Seq::<Row>::empty());
        assert(g == matched.map_values(|y: Row| l + y));
        assert forall|k: int| 0 <= k < g.len() implies !fp(#[trigger] g[k]) && eval_pred(db, c + g[k], p) is Ok by {
            let j = lemma_keep_elem(r, fo, k);
            let z = r[j];
            assert(g[k] == l + z);
            lemma_where_row(db, c, p, cl, ks, l, z, wr);
            let e = c + (l + z);
            assert(e =~= c + l + z);
            assert(fo(z));
            let m = choose|m: int| 0 <= m < cs.len() && is_nk(#[trigger] cs[m], ks);
            let kk = choose|kk: int| 0 <= kk < ks.len() && cs[m] == Pred::IsNull(Expr::Col((#[trigger] ks[kk]).1 as nat));
            lemma_key_nonnull(db, c + l + z, on, ks, c.len(), n, n + wr, kk);
            lemma_nk_eval(db, e, ks[kk].1 as nat);
            assert(eval_pred(db, e, cs[m]) == Ok::<Truth, SqlError>(Truth::False));
        }
        lemma_keep_empty(g, fp);
        assert(keep(g, fp) =~= Seq::<Row>::empty());
    }
}

pub proof fn lemma_lj_blocks(db: Database, c: Row, t0: nat, t: nat, on: Pred)
    requires
        db.schema == schema_spec(),
        db.tables.len() == TABLE_COUNT,
        t0 < TABLE_COUNT,
        t < TABLE_COUNT,
        forall|i: int, j: int| 0 <= i < db.tables[t0 as int].len() && 0 <= j < db.tables[t as int].len() ==>
            #[trigger] eval_pred(db, c + db.tables[t0 as int][i] + db.tables[t as int][j], on) is Ok,
    ensures
        eval_query(db, c, Query::LeftJoin { left: Box::new(Query::Table(t0)), right: Box::new(Query::Table(t)), on })
            == Ok::<Relation, SqlError>(flat_by(db.tables[t0 as int],
                left_join_block(db, c, db.tables[t as int], on, table_width(t as int)))),
{
    let l = db.tables[t0 as int];
    let r = db.tables[t as int];
    let wr = table_width(t as int);
    let lq = Query::Table(t0);
    let rq = Query::Table(t);
    let lj = Query::LeftJoin { left: Box::new(lq), right: Box::new(rq), on };
    lemma_eval_op(db, c, lj);
    assert(query_arity(db.schema, rq) == wr);
    let tm = truth_matrix(db, c, l, r, on);
    let lres = left_join_results(db, c, l, r, on);
    assert forall|i: int| 0 <= i < lres.len() implies #[trigger] lres[i] == Ok::<Seq<Truth>, SqlError>(tm[i]) by {
        let inner = Seq::new(r.len(), |j: int| eval_pred(db, c + l[i] + r[j], on));
        assert forall|j: int| 0 <= j < inner.len() implies #[trigger] inner[j] == Ok::<Truth, SqlError>(tm[i][j]) by {
            assert(eval_pred(db, c + l[i] + r[j], on) is Ok);
        }
        lemma_collect_all(inner, tm[i]);
    }
    lemma_collect_all(lres, tm);
    let g = left_join_block(db, c, r, on, wr);
    assert forall|i: int| 0 <= i < l.len() implies on_truths(db, c, r, on)(l[i]) == Ok::<Seq<Truth>, SqlError>(#[trigger] tm[i]) by {
        let jr = join_results(db, c + l[i], r, on);
        assert forall|j: int| 0 <= j < jr.len() implies #[trigger] jr[j] == Ok::<Truth, SqlError>(tm[i][j]) by {
            assert(eval_pred(db, c + l[i] + r[j], on) is Ok);
        }
        lemma_collect_all(jr, tm[i]);
    }
    lemma_left_join_blocks(db, c, l, r, on, wr, tm);
}

pub proof fn lemma_blocks_keep(db: Database, c: Row, p: Pred, t0: nat, t: nat, on: Pred, cl: Seq<Pred>, ks: Seq<(usize, usize)>)
    requires
        db.schema == schema_spec(),
        crate::spec::typing::db_wf(db),
        db.tables.len() == TABLE_COUNT,
        t0 < TABLE_COUNT,
        t < TABLE_COUNT,
        where_ok(and_conjs(p), cl, c.len() + table_width(t0 as int), ks),
        on_keys_ok(on, ks, c.len(), c.len() + table_width(t0 as int), c.len() + table_width(t0 as int) + table_width(t as int)),
        forall|i: int, j: int| 0 <= i < db.tables[t0 as int].len() && 0 <= j < db.tables[t as int].len() ==>
            #[trigger] eval_pred(db, c + db.tables[t0 as int][i] + db.tables[t as int][j], on) is Ok,
        forall|i: int, q: int| 0 <= i < db.tables[t0 as int].len() && 0 <= q < cl.len() ==>
            #[trigger] eval_pred(db, c + db.tables[t0 as int][i], #[trigger] cl[q]) is Ok,
    ensures
        forall|i: int| #![trigger db.tables[t0 as int][i]] 0 <= i < db.tables[t0 as int].len() ==> {
            &&& kept_block(left_join_block(db, c, db.tables[t as int], on, table_width(t as int)), where_pass(db, c, p))(db.tables[t0 as int][i])
                == guard_block(left_pass(db, c, cl), anti_block(db, c, db.tables[t as int], on, table_width(t as int)))(db.tables[t0 as int][i])
            &&& forall|k: int| 0 <= k < left_join_block(db, c, db.tables[t as int], on, table_width(t as int))(db.tables[t0 as int][i]).len() ==>
                #[trigger] eval_pred(db, c + left_join_block(db, c, db.tables[t as int], on, table_width(t as int))(db.tables[t0 as int][i])[k], p) is Ok
        },
{
    let l = db.tables[t0 as int];
    let r = db.tables[t as int];
    let wl = table_width(t0 as int);
    let wr = table_width(t as int);
    let g = left_join_block(db, c, r, on, wr);
    assert forall|j: int| 0 <= j < r.len() implies (#[trigger] r[j]).len() == wr by {
        lemma_table_row(db, t as int, j);
    }
    assert forall|i: int| #![trigger l[i]] 0 <= i < l.len() implies {
        &&& kept_block(g, where_pass(db, c, p))(l[i]) == guard_block(left_pass(db, c, cl), anti_block(db, c, r, on, wr))(l[i])
        &&& forall|k: int| 0 <= k < g(l[i]).len() ==> #[trigger] eval_pred(db, c + g(l[i])[k], p) is Ok
    } by {
        let li = l[i];
        lemma_table_row(db, t0 as int, i);
        assert(li.len() == wl);
        assert forall|j: int| 0 <= j < r.len() implies #[trigger] eval_pred(db, c + li + r[j], on) is Ok by {}
        assert forall|qq: int| 0 <= qq < cl.len() implies #[trigger] eval_pred(db, c + li, cl[qq]) is Ok by {}
        lemma_block_keep(db, c, p, cl, ks, on, r, li, wr);
    }
}

pub proof fn lemma_anti_link(db: Database, c: Row, p: Pred, t0: nat, t: nat, on: Pred, cl: Seq<Pred>, ks: Seq<(usize, usize)>,
    lrows: Seq<Row>, out: Seq<Row>)
    requires
        db.schema == schema_spec(),
        crate::spec::typing::db_wf(db),
        db.tables.len() == TABLE_COUNT,
        t0 < TABLE_COUNT,
        t < TABLE_COUNT,
        where_ok(and_conjs(p), cl, c.len() + table_width(t0 as int), ks),
        on_keys_ok(on, ks, c.len(), c.len() + table_width(t0 as int), c.len() + table_width(t0 as int) + table_width(t as int)),
        forall|i: int, j: int| 0 <= i < db.tables[t0 as int].len() && 0 <= j < db.tables[t as int].len() ==>
            #[trigger] eval_pred(db, c + db.tables[t0 as int][i] + db.tables[t as int][j], on) is Ok,
        bag_ok(db, c, qleft(cl, t0), lrows),
        out == flat_by(lrows, anti_block(db, c, db.tables[t as int], on, table_width(t as int))),
    ensures
        bag_ok(db, c, Query::Filter { pred: p, input: Box::new(Query::LeftJoin { left: Box::new(Query::Table(t0)),
            right: Box::new(Query::Table(t)), on }) }, out),
{
    let l = db.tables[t0 as int];
    let r = db.tables[t as int];
    let wr = table_width(t as int);
    let cs = and_conjs(p);
    let lj = Query::LeftJoin { left: Box::new(Query::Table(t0)), right: Box::new(Query::Table(t)), on };
    let q = Query::Filter { pred: p, input: Box::new(lj) };
    // the left conjuncts are atoms of the WHERE condition
    lemma_conjs_atoms(p);
    assert forall|qq: int| 0 <= qq < cl.len() implies !(#[trigger] cl[qq] is And) by {
        let m = choose|m: int| 0 <= m < cs.len() && cs[m] == cl[qq];
    }
    lemma_left_eval(db, c, cl, t0, lrows);
    lemma_lj_blocks(db, c, t0, t, on);
    let g = left_join_block(db, c, r, on, wr);
    let jrows = flat_by(l, g);
    lemma_blocks_keep(db, c, p, t0, t, on, cl, ks);
    let fp = where_pass(db, c, p);
    let fl = left_pass(db, c, cl);
    let ha = anti_block(db, c, r, on, wr);
    // the WHERE filter over the blocks
    assert forall|x: int| 0 <= x < jrows.len() implies {
        &&& #[trigger] eval_pred(db, c + jrows[x], p) is Ok
        &&& (eval_pred(db, c + jrows[x], p)->Ok_0 is True) == fp(jrows[x])
    } by {
        let (i, k) = lemma_flat_by_elem(l, g, x);
        let li = l[i];
        assert(eval_pred(db, c + g(li)[k], p) is Ok);
    }
    assert(pred_keeps(db, c, jrows, p, fp));
    lemma_filter_keeps(db, c, jrows, p, fp);
    lemma_eval_op(db, c, q);
    assert(eval_query(db, c, q) == Ok::<Relation, SqlError>(keep(jrows, fp)));
    lemma_keep_flat_by(l, g, fp);
    lemma_flat_by_ext(l, kept_block(g, fp), guard_block(fl, ha));
    lemma_flat_guard(l, fl, ha);
    // over the left rows: bag-equal to the kept left rows
    let kl = keep(l, fl);
    assert(kl.to_multiset() == lrows.to_multiset());
    lemma_flat_by_bag(kl, lrows, ha);
}

// ------------------------------------------------------------------------------------------- left conjuncts only

pub open spec fn push_ok(cs: Seq<Pred>, cl: Seq<Pred>, n: nat) -> bool {
    &&& forall|q: int| 0 <= q < cl.len() ==> pshort(#[trigger] cl[q], n) && exists|m: int| 0 <= m < cs.len() && cs[m] == cl[q]
    &&& forall|m: int| 0 <= m < cs.len() ==> pshort(#[trigger] cs[m], n) && exists|q: int| 0 <= q < cl.len() && cl[q] == cs[m]
}

pub proof fn lemma_lj_gen(db: Database, c: Row, lq: Query, rq: Query, on: Pred, l: Seq<Row>, r: Seq<Row>)
    requires
        eval_query(db, c, lq) == Ok::<Relation, SqlError>(l),
        eval_query(db, c, rq) == Ok::<Relation, SqlError>(r),
        forall|i: int, j: int| 0 <= i < l.len() && 0 <= j < r.len() ==> #[trigger] eval_pred(db, c + l[i] + r[j], on) is Ok,
    ensures
        eval_query(db, c, Query::LeftJoin { left: Box::new(lq), right: Box::new(rq), on })
            == Ok::<Relation, SqlError>(flat_by(l, left_join_block(db, c, r, on, query_arity(db.schema, rq)))),
{
    let wr = query_arity(db.schema, rq);
    let lj = Query::LeftJoin { left: Box::new(lq), right: Box::new(rq), on };
    lemma_eval_op(db, c, lj);
    let tm = truth_matrix(db, c, l, r, on);
    let lres = left_join_results(db, c, l, r, on);
    assert forall|i: int| 0 <= i < lres.len() implies #[trigger] lres[i] == Ok::<Seq<Truth>, SqlError>(tm[i]) by {
        let inner = Seq::new(r.len(), |j: int| eval_pred(db, c + l[i] + r[j], on));
        assert forall|j: int| 0 <= j < inner.len() implies #[trigger] inner[j] == Ok::<Truth, SqlError>(tm[i][j]) by {
            assert(eval_pred(db, c + l[i] + r[j], on) is Ok);
        }
        lemma_collect_all(inner, tm[i]);
    }
    lemma_collect_all(lres, tm);
    assert forall|i: int| 0 <= i < l.len() implies on_truths(db, c, r, on)(l[i]) == Ok::<Seq<Truth>, SqlError>(#[trigger] tm[i]) by {
        let jr = join_results(db, c + l[i], r, on);
        assert forall|j: int| 0 <= j < jr.len() implies #[trigger] jr[j] == Ok::<Truth, SqlError>(tm[i][j]) by {
            assert(eval_pred(db, c + l[i] + r[j], on) is Ok);
        }
        lemma_collect_all(jr, tm[i]);
    }
    lemma_left_join_blocks(db, c, l, r, on, wr, tm);
}

pub proof fn lemma_where_push_row(db: Database, c: Row, p: Pred, cl: Seq<Pred>, l: Row, z: Row)
    requires
        push_ok(and_conjs(p), cl, c.len() + l.len()),
        forall|q: int| 0 <= q < cl.len() ==> #[trigger] eval_pred(db, c + l, cl[q]) is Ok,
    ensures
        eval_pred(db, c + (l + z), p) is Ok,
        (eval_pred(db, c + (l + z), p) == Ok::<Truth, SqlError>(Truth::True)) == all_conj_true(db, c + l, cl),
{
    let cs = and_conjs(p);
    let e = c + (l + z);
    assert(e =~= (c + l) + z);
    assert forall|m: int| 0 <= m < cs.len() implies #[trigger] eval_pred(db, e, cs[m]) == eval_pred(db, c + l, cs[m])
        && eval_pred(db, c + l, cs[m]) is Ok by {
        let q = choose|q: int| 0 <= q < cl.len() && cl[q] == cs[m];
        lemma_pred_prefix(db, c + l, z, cs[m]);
    }
    lemma_and_conjs(db, e, p);
    if all_conj_true(db, c + l, cl) {
        assert forall|m: int| 0 <= m < cs.len() implies #[trigger] eval_pred(db, e, cs[m]) == Ok::<Truth, SqlError>(Truth::True) by {
            let q = choose|q: int| 0 <= q < cl.len() && cl[q] == cs[m];
            assert(eval_pred(db, c + l, cl[q]) == Ok::<Truth, SqlError>(Truth::True));
        }
    }
    if eval_pred(db, e, p) == Ok::<Truth, SqlError>(Truth::True) {
        assert forall|q: int| 0 <= q < cl.len() implies eval_pred(db, c + l, #[trigger] cl[q]) == Ok::<Truth, SqlError>(Truth::True) by {
            let m = choose|m: int| 0 <= m < cs.len() && cs[m] == cl[q];
            assert(eval_pred(db, e, cs[m]) == Ok::<Truth, SqlError>(Truth::True));
        }
    }
}

pub proof fn lemma_block_push(db: Database, c: Row, p: Pred, cl: Seq<Pred>, on: Pred, r: Seq<Row>, l: Row, wr: nat)
    requires
        push_ok(and_conjs(p), cl, c.len() + l.len()),
        forall|j: int| 0 <= j < r.len() ==> (#[trigger] r[j]).len() == wr,
        forall|j: int| 0 <= j < r.len() ==> #[trigger] eval_pred(db, c + l + r[j], on) is Ok,
        forall|q: int| 0 <= q < cl.len() ==> #[trigger] eval_pred(db, c + l, cl[q]) is Ok,
    ensures
        forall|k: int| 0 <= k < left_join_block(db, c, r, on, wr)(l).len() ==>
            #[trigger] eval_pred(db, c + left_join_block(db, c, r, on, wr)(l)[k], p) is Ok,
        keep(left_join_block(db, c, r, on, wr)(l), where_pass(db, c, p))
            == guard_block(left_pass(db, c, cl), left_join_block(db, c, r, on, wr))(l),
{
    let jr = join_results(db, c + l, r, on);
    let tv = Seq::new(r.len(), |j: int| eval_pred(db, c + l + r[j], on)->Ok_0);
    assert forall|j: int| 0 <= j < jr.len() implies #[trigger] jr[j] == Ok::<Truth, SqlError>(tv[j]) by {
        assert(jr[j] == eval_pred(db, c + l + r[j], on));
    }
    lemma_collect_all(jr, tv);
    let fo = on_keeps(db, c, on, l);
    assert forall|j: int| 0 <= j < r.len() implies (#[trigger] tv[j] is True) == fo(r[j]) by {}
    lemma_keep_true_as_keep(r, tv, fo);
    let matched = keep(r, fo);
    let g = left_join_block(db, c, r, on, wr)(l);
    assert(g == left_join_one(l, r, tv, wr));
    let fp = where_pass(db, c, p);
    let fl = left_pass(db, c, cl);
    let nul = null_row(wr);
    assert forall|k: int| 0 <= k < g.len() implies #[trigger] eval_pred(db, c + g[k], p) is Ok && fp(g[k]) == fl(l) by {
        if matched.len() == 0 {
            assert(g[k] == l + nul);
            lemma_where_push_row(db, c, p, cl, l, nul);
        } else {
            let j = lemma_keep_elem(r, fo, k);
            assert(g[k] == l + r[j]);
            lemma_where_push_row(db, c, p, cl, l, r[j]);
        }
    }
    if fl(l) {
        assert forall|k: int| 0 <= k < g.len() implies fp(#[trigger] g[k]) by {}
        lemma_keep_all(g, fp);
    } else {
        assert forall|k: int| 0 <= k < g.len() implies !fp(#[trigger] g[k]) by {}
        lemma_keep_empty(g, fp);
        assert(keep(g, fp) =~= Seq::<Row>::empty());
    }
}

pub proof fn lemma_push_link(db: Database, c: Row, p: Pred, t0: nat, t: nat, on: Pred, cl: Seq<Pred>)
    requires
        db.schema == schema_spec(),
        crate::spec::typing::db_wf(db),
        db.tables.len() == TABLE_COUNT,
        t0 < TABLE_COUNT,
        t < TABLE_COUNT,
        push_ok(and_conjs(p), cl, c.len() + table_width(t0 as int)),
        forall|i: int, j: int| 0 <= i < db.tables[t0 as int].len() && 0 <= j < db.tables[t as int].len() ==>
            #[trigger] eval_pred(db, c + db.tables[t0 as int][i] + db.tables[t as int][j], on) is Ok,
        eval_query(db, c, qleft(cl, t0)) is Ok,
    ensures
        eval_query(db, c, Query::Filter { pred: p, input: Box::new(Query::LeftJoin { left: Box::new(Query::Table(t0)),
            right: Box::new(Query::Table(t)), on }) })
            == eval_query(db, c, Query::LeftJoin { left: Box::new(qleft(cl, t0)), right: Box::new(Query::Table(t)), on }),
{
    let l = db.tables[t0 as int];
    let r = db.tables[t as int];
    let wl = table_width(t0 as int);
    let wr = table_width(t as int);
    let cs = and_conjs(p);
    let rq = Query::Table(t);
    let lj = Query::LeftJoin { left: Box::new(Query::Table(t0)), right: Box::new(rq), on };
    let q = Query::Filter { pred: p, input: Box::new(lj) };
    lemma_conjs_atoms(p);
    assert forall|qq: int| 0 <= qq < cl.len() implies !(#[trigger] cl[qq] is And) by {
        let m = choose|m: int| 0 <= m < cs.len() && cs[m] == cl[qq];
    }
    let ql = qleft(cl, t0);
    lemma_left_eval(db, c, cl, t0, eval_query(db, c, ql)->Ok_0);
    let fl = left_pass(db, c, cl);
    let kl = keep(l, fl);
    assert forall|j: int| 0 <= j < r.len() implies (#[trigger] r[j]).len() == wr by {
        lemma_table_row(db, t as int, j);
    }
    assert(query_arity(db.schema, rq) == wr);
    assert(eval_query(db, c, rq) == Ok::<Relation, SqlError>(r));
    // the right-hand side: the LEFT JOIN of the kept left rows
    assert forall|i: int, j: int| 0 <= i < kl.len() && 0 <= j < r.len() implies #[trigger] eval_pred(db, c + kl[i] + r[j], on) is Ok by {
        let ii = lemma_keep_elem(l, fl, i);
    }
    lemma_lj_gen(db, c, ql, rq, on, kl, r);
    let g = left_join_block(db, c, r, on, wr);
    // the left-hand side: the filtered blocks of every left row
    lemma_lj_blocks(db, c, t0, t, on);
    let jrows = flat_by(l, g);
    let fp = where_pass(db, c, p);
    assert forall|i: int| #![trigger l[i]] 0 <= i < l.len() implies {
        &&& kept_block(g, fp)(l[i]) == guard_block(fl, g)(l[i])
        &&& forall|k: int| 0 <= k < g(l[i]).len() ==> #[trigger] eval_pred(db, c + g(l[i])[k], p) is Ok
    } by {
        let li = l[i];
        lemma_table_row(db, t0 as int, i);
        assert(li.len() == wl);
        assert forall|j: int| 0 <= j < r.len() implies #[trigger] eval_pred(db, c + li + r[j], on) is Ok by {}
        assert forall|qq: int| 0 <= qq < cl.len() implies #[trigger] eval_pred(db, c + li, cl[qq]) is Ok by {}
        lemma_block_push(db, c, p, cl, on, r, li, wr);
    }
    assert forall|x: int| 0 <= x < jrows.len() implies {
        &&& #[trigger] eval_pred(db, c + jrows[x], p) is Ok
        &&& (eval_pred(db, c + jrows[x], p)->Ok_0 is True) == fp(jrows[x])
    } by {
        let (i, k) = lemma_flat_by_elem(l, g, x);
        let li = l[i];
        assert(eval_pred(db, c + g(li)[k], p) is Ok);
    }
    assert(pred_keeps(db, c, jrows, p, fp));
    lemma_filter_keeps(db, c, jrows, p, fp);
    lemma_eval_op(db, c, q);
    lemma_keep_flat_by(l, g, fp);
    lemma_flat_by_ext(l, kept_block(g, fp), guard_block(fl, g));
    lemma_flat_guard(l, fl, g);
}

} // verus!
