//! Inner-join chains written `FROM a JOIN b ON c1 JOIN c ON c2 WHERE w`: the frontend nests each ON condition as a
//! `Filter` on the left side of the next `Product` (`Filter(w, Filter(c2, Product(Filter(c1, Product(a, b)), c)))`).
//! Such a chain is the flat block `Filter(and_all(conjuncts), Product(Product(a, b), c))`: `ch_tree` drops the
//! `Filter`s of the left spine, `ch_conjs` lists their conjuncts in evaluation order (inner first).
//!
//! Theorem (`lemma_chain`, `lemma_chain_flat`): when every condition below a `Product` reads only the context and the
//! left side's columns and no subquery (`ch_ok`), every leaf of the flat tree evaluates to a NON-EMPTY relation of
//! rows of its arity (`leaves_good`) and the flat block evaluates without error, the chain has the flat block's
//! outcome. Filter step: `ops::lemma_filter_keeps` and `keep` of `keep`; product step: a left conjunct has one
//! outcome on a left row and on that row extended by any right row (`column_references::lemma_pred_prefix`); totality on
//! the left rows comes from one product row per left row (the right side is not empty), and the filtered product
//! is the product of the filtered left side (`link::join::lemma_product_keep`).
//! Only left children are flattened, so no column is ever shifted.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::spec::relation::*;
use crate::spec::types::Schema;
use crate::spec::typing::db_wf;
use crate::schema::schema_spec;
use crate::exec::ast::*;
use crate::flat_tables::TABLE_COUNT;
use crate::agent::storage_access::base_tables::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::joins::left::left_side_conditions::{and_all_left, lemma_and_all_left};
use crate::agent::relations::inputs_and_tuples::lemma_and_conjs;
use crate::link::join::{keep, left_of, right_of, lemma_keep_ext, lemma_keep_all, lemma_keep_keep, lemma_product_keep,
    lemma_product_index};
use crate::engine_link::ops::{lemma_eval_op, lemma_filter_keeps, pred_keeps};
use crate::engine_link::colmap::{width_of, lemma_product_width};
use crate::engine_link::bag::lemma_bag_contains;
use crate::engine_link::joins::lemma_product_row;
use crate::bridge::collect::lemma_collect_ok;
use crate::exec::relational::domain::filter_results;
use crate::agent::planning::column_references::{pshort, pred_short, lemma_pred_prefix};

verus! {

// ------------------------------------------------------------------------------------------- the chain

pub open spec fn ch_tree(q: Query) -> Query
    decreases q,
{
    match q {
        Query::Filter { pred, input } => ch_tree(*input),
        Query::Product { left, right } => Query::Product { left: Box::new(ch_tree(*left)), right: right },
        _ => q,
    }
}

pub open spec fn ch_conjs(q: Query) -> Seq<Pred>
    decreases q,
{
    match q {
        Query::Filter { pred, input } => ch_conjs(*input) + and_conjs(pred),
        Query::Product { left, right } => ch_conjs(*left),
        _ => Seq::empty(),
    }
}

pub open spec fn sp_short(q: Query, m: nat) -> bool
    decreases q,
{
    match q {
        Query::Filter { pred, input } => sp_short(*input, m) && pshort(pred, m),
        Query::Product { left, right } => sp_short(*left, m),
        _ => true,
    }
}

pub open spec fn ch_ok(schema: Schema, n: nat, q: Query) -> bool
    decreases q,
{
    match q {
        Query::Filter { pred, input } => ch_ok(schema, n, *input),
        Query::Product { left, right } => ch_ok(schema, n, *left) && sp_short(*left, n + query_arity(schema, *left)),
        _ => true,
    }
}

pub open spec fn cs_true(db: Database, ctx: Row, cs: Seq<Pred>, x: Row) -> bool {
    forall|c: int| 0 <= c < cs.len() ==> #[trigger] eval_pred(db, ctx + x, cs[c]) == Ok::<Truth, SqlError>(Truth::True)
}

pub open spec fn cs_fn(db: Database, ctx: Row, cs: Seq<Pred>) -> spec_fn(Row) -> bool {
    |x: Row| cs_true(db, ctx, cs, x)
}

pub open spec fn cs_total(db: Database, ctx: Row, cs: Seq<Pred>, rows: Seq<Row>) -> bool {
    forall|i: int, c: int| 0 <= i < rows.len() && 0 <= c < cs.len() ==> #[trigger] eval_pred(db, ctx + rows[i], cs[c]) is Ok
}

pub open spec fn q_good(db: Database, ctx: Row, q: Query) -> bool {
    &&& eval_query(db, ctx, q) is Ok
    &&& eval_query(db, ctx, q)->Ok_0.len() > 0
    &&& width_of(eval_query(db, ctx, q)->Ok_0, query_arity(db.schema, q))
}

pub open spec fn leaves_good(db: Database, ctx: Row, t: Query) -> bool {
    forall|k: int| 0 <= k < prod_leaves(t).len() ==> q_good(db, ctx, #[trigger] prod_leaves(t)[k])
}

// ------------------------------------------------------------------------------------------- small laws

pub proof fn lemma_ch_arity(schema: Schema, q: Query)
    ensures query_arity(schema, ch_tree(q)) == query_arity(schema, q),
    decreases q,
{
    match q {
        Query::Filter { pred, input } => lemma_ch_arity(schema, *input),
        Query::Product { left, right } => lemma_ch_arity(schema, *left),
        _ => {},
    }
}

pub proof fn lemma_conjs_short(p: Pred, m: nat)
    requires pshort(p, m),
    ensures forall|c: int| 0 <= c < and_conjs(p).len() ==> pshort(#[trigger] and_conjs(p)[c], m),
    decreases p,
{
    match p {
        Pred::And(a, b) => {
            lemma_conjs_short(*a, m);
            lemma_conjs_short(*b, m);
            let (ca, cb) = (and_conjs(*a), and_conjs(*b));
            assert forall|c: int| 0 <= c < and_conjs(p).len() implies pshort(#[trigger] and_conjs(p)[c], m) by {
                if c < ca.len() {
                    assert(and_conjs(p)[c] == ca[c]);
                } else {
                    assert(and_conjs(p)[c] == cb[c - ca.len()]);
                }
            }
        },
        _ => {},
    }
}

pub proof fn lemma_sp_short(q: Query, m: nat)
    requires sp_short(q, m),
    ensures forall|c: int| 0 <= c < ch_conjs(q).len() ==> pshort(#[trigger] ch_conjs(q)[c], m),
    decreases q,
{
    match q {
        Query::Filter { pred, input } => {
            lemma_sp_short(*input, m);
            lemma_conjs_short(pred, m);
            let (cx, cp) = (ch_conjs(*input), and_conjs(pred));
            assert(ch_conjs(q) == cx + cp);
            assert forall|c: int| 0 <= c < ch_conjs(q).len() implies pshort(#[trigger] ch_conjs(q)[c], m) by {
                if c < cx.len() {
                    assert(ch_conjs(q)[c] == cx[c]);
                } else {
                    assert(ch_conjs(q)[c] == cp[c - cx.len()]);
                }
            }
        },
        Query::Product { left, right } => {
            lemma_sp_short(*left, m);
            assert(ch_conjs(q) == ch_conjs(*left));
        },
        _ => {
            assert(ch_conjs(q).len() == 0);
        },
    }
}

pub proof fn lemma_ch_atoms(q: Query)
    ensures forall|c: int| 0 <= c < ch_conjs(q).len() ==> !(#[trigger] ch_conjs(q)[c] is And),
    decreases q,
{
    match q {
        Query::Filter { pred, input } => {
            lemma_ch_atoms(*input);
            lemma_conjs_atoms(pred);
            let (cx, cp) = (ch_conjs(*input), and_conjs(pred));
            assert forall|c: int| 0 <= c < ch_conjs(q).len() implies !(#[trigger] ch_conjs(q)[c] is And) by {
                if c < cx.len() {
                    assert(ch_conjs(q)[c] == cx[c]);
                } else {
                    assert(ch_conjs(q)[c] == cp[c - cx.len()]);
                }
            }
        },
        Query::Product { left, right } => lemma_ch_atoms(*left),
        _ => {},
    }
}

/// A condition that evaluates has conjuncts that evaluate (`AND` is strict).
pub proof fn lemma_conjs_ok(db: Database, e: Row, p: Pred)
    requires eval_pred(db, e, p) is Ok,
    ensures forall|c: int| 0 <= c < and_conjs(p).len() ==> #[trigger] eval_pred(db, e, and_conjs(p)[c]) is Ok,
    decreases p,
{
    match p {
        Pred::And(a, b) => {
            lemma_conjs_ok(db, e, *a);
            lemma_conjs_ok(db, e, *b);
            let (ca, cb) = (and_conjs(*a), and_conjs(*b));
            assert forall|c: int| 0 <= c < and_conjs(p).len() implies #[trigger] eval_pred(db, e, and_conjs(p)[c]) is Ok by {
                if c < ca.len() {
                    assert(and_conjs(p)[c] == ca[c]);
                } else {
                    assert(and_conjs(p)[c] == cb[c - ca.len()]);
                }
            }
        },
        _ => {
            assert(and_conjs(p) == seq![p]);
        },
    }
}

pub proof fn lemma_cs_concat(db: Database, ctx: Row, a: Seq<Pred>, b: Seq<Pred>, x: Row)
    ensures cs_true(db, ctx, a + b, x) == (cs_true(db, ctx, a, x) && cs_true(db, ctx, b, x)),
{
    let ab = a + b;
    if cs_true(db, ctx, ab, x) {
        assert forall|c: int| 0 <= c < a.len() implies #[trigger] eval_pred(db, ctx + x, a[c]) == Ok::<Truth, SqlError>(Truth::True) by {
            assert(ab[c] == a[c]);
        }
        assert forall|c: int| 0 <= c < b.len() implies #[trigger] eval_pred(db, ctx + x, b[c]) == Ok::<Truth, SqlError>(Truth::True) by {
            assert(ab[a.len() + c] == b[c]);
        }
    }
    if cs_true(db, ctx, a, x) && cs_true(db, ctx, b, x) {
        assert forall|c: int| 0 <= c < ab.len() implies #[trigger] eval_pred(db, ctx + x, ab[c]) == Ok::<Truth, SqlError>(Truth::True) by {
            if c < a.len() {
                assert(ab[c] == a[c]);
            } else {
                assert(ab[c] == b[c - a.len()]);
            }
        }
    }
}

pub proof fn lemma_tree_good(db: Database, ctx: Row, t: Query)
    requires leaves_good(db, ctx, t),
    ensures q_good(db, ctx, t),
    decreases t,
{
    match t {
        Query::Product { left, right } => {
            let (pl, pr) = (prod_leaves(*left), prod_leaves(*right));
            assert(prod_leaves(t) == pl + pr);
            assert forall|k: int| 0 <= k < pl.len() implies q_good(db, ctx, #[trigger] pl[k]) by {
                assert(prod_leaves(t)[k] == pl[k]);
            }
            assert forall|k: int| 0 <= k < pr.len() implies q_good(db, ctx, #[trigger] pr[k]) by {
                assert(prod_leaves(t)[pl.len() + k] == pr[k]);
            }
            lemma_tree_good(db, ctx, *left);
            lemma_tree_good(db, ctx, *right);
            let a = eval_query(db, ctx, *left)->Ok_0;
            let b = eval_query(db, ctx, *right)->Ok_0;
            lemma_eval_op(db, ctx, t);
            lemma_product_index(a, b);
            lemma_product_width(a, b, query_arity(db.schema, *left), query_arity(db.schema, *right));
            assert(a.len() * b.len() > 0) by (nonlinear_arith)
                requires a.len() > 0, b.len() > 0;
        },
        _ => {
            assert(prod_leaves(t) == seq![t]);
            assert(prod_leaves(t)[0] == t);
        },
    }
}

// ------------------------------------------------------------------------------------------- the theorem

pub open spec fn chain_pre(db: Database, ctx: Row, q: Query) -> bool {
    &&& ch_ok(db.schema, ctx.len(), q)
    &&& leaves_good(db, ctx, ch_tree(q))
    &&& cs_total(db, ctx, ch_conjs(q), eval_query(db, ctx, ch_tree(q))->Ok_0)
}

/// The conclusion of `lemma_chain`: the chain keeps the flat tree's rows on which every conjunct is `True`.
pub open spec fn chain_post(db: Database, ctx: Row, q: Query) -> bool {
    &&& eval_query(db, ctx, ch_tree(q)) is Ok
    &&& eval_query(db, ctx, q) == Ok::<Relation, SqlError>(keep(eval_query(db, ctx, ch_tree(q))->Ok_0, cs_fn(db, ctx, ch_conjs(q))))
}

pub proof fn lemma_chain(db: Database, ctx: Row, q: Query)
    requires chain_pre(db, ctx, q),
    ensures chain_post(db, ctx, q),
    decreases q, 1nat,
{
    match q {
        Query::Filter { pred, input } => lemma_chain_filter(db, ctx, q),
        Query::Product { left, right } => lemma_chain_product(db, ctx, q),
        _ => {
            assert(ch_tree(q) == q);
            assert(ch_conjs(q).len() == 0);
            lemma_tree_good(db, ctx, q);
            let rows = eval_query(db, ctx, q)->Ok_0;
            lemma_keep_all(rows, cs_fn(db, ctx, ch_conjs(q)));
        },
    }
}

#[verifier::spinoff_prover]
proof fn lemma_chain_filter(db: Database, ctx: Row, q: Query)
    requires q is Filter, chain_pre(db, ctx, q),
    ensures chain_post(db, ctx, q),
    decreases q, 0nat,
{
    hide(eval_query);
    match q {
        Query::Filter { pred, input } => {
            let x = *input;
            assert(ch_tree(q) == ch_tree(x));
            let cx = ch_conjs(x);
            let cp = and_conjs(pred);
            let cs = ch_conjs(q);
            assert(cs == cx + cp);
            lemma_tree_good(db, ctx, ch_tree(x));
            let rows = eval_query(db, ctx, ch_tree(x))->Ok_0;
            assert forall|i: int, c: int| 0 <= i < rows.len() && 0 <= c < cx.len()
                implies #[trigger] eval_pred(db, ctx + rows[i], cx[c]) is Ok by {
                assert(cs[c] == cx[c]);
                assert(eval_pred(db, ctx + rows[i], cs[c]) is Ok);
            }
            assert(chain_pre(db, ctx, x));
            lemma_chain(db, ctx, x);
            let fx = cs_fn(db, ctx, cx);
            let fp = cs_fn(db, ctx, cp);
            let kr = keep(rows, fx);
            assert(pred_keeps(db, ctx, kr, pred, fp)) by {
                assert forall|i: int| 0 <= i < kr.len() implies {
                    &&& #[trigger] eval_pred(db, ctx + kr[i], pred) is Ok
                    &&& (eval_pred(db, ctx + kr[i], pred)->Ok_0 is True) == fp(kr[i])
                } by {
                    let j = crate::agent::joins::left::left_side_conditions::lemma_keep_elem(rows, fx, i);
                    assert forall|c: int| 0 <= c < cp.len() implies #[trigger] eval_pred(db, ctx + kr[i], cp[c]) is Ok by {
                        assert(cs[cx.len() + c] == cp[c]);
                        assert(eval_pred(db, ctx + rows[j], cs[cx.len() + c]) is Ok);
                    }
                    lemma_and_conjs(db, ctx + kr[i], pred);
                }
            }
            lemma_filter_keeps(db, ctx, kr, pred, fp);
            lemma_eval_op(db, ctx, q);
            lemma_keep_keep(rows, fx, fp);
            assert forall|j: int| 0 <= j < rows.len()
                implies (|r: Row| fx(r) && fp(r))(#[trigger] rows[j]) == cs_fn(db, ctx, cs)(rows[j]) by {
                lemma_cs_concat(db, ctx, cx, cp, rows[j]);
            }
            lemma_keep_ext(rows, |r: Row| fx(r) && fp(r), cs_fn(db, ctx, cs));
        },
        _ => {},
    }
}

/// Left conjuncts that evaluate on every product row evaluate on every left row (the right side has a row).
proof fn lemma_left_total(db: Database, ctx: Row, a: Seq<Row>, b: Seq<Row>, cl: Seq<Pred>, wa: nat)
    requires
        width_of(a, wa),
        b.len() > 0,
        forall|c: int| 0 <= c < cl.len() ==> pshort(#[trigger] cl[c], ctx.len() + wa),
        cs_total(db, ctx, cl, product_rows(a, b)),
    ensures cs_total(db, ctx, cl, a),
{
    let p = product_rows(a, b);
    lemma_product_index(a, b);
    assert forall|i: int, c: int| 0 <= i < a.len() && 0 <= c < cl.len()
        implies #[trigger] eval_pred(db, ctx + a[i], cl[c]) is Ok by {
        let k = i * b.len() + 0;
        assert(0 <= k < a.len() * b.len()) by (nonlinear_arith)
            requires 0 <= i < a.len(), b.len() > 0, k == i * b.len() + 0;
        assert(p[k] == a[i] + b[0]);
        assert(eval_pred(db, ctx + p[k], cl[c]) is Ok);
        assert(ctx + (a[i] + b[0]) =~= (ctx + a[i]) + b[0]);
        assert(pshort(cl[c], ctx.len() + wa));
        lemma_pred_prefix(db, ctx + a[i], b[0], cl[c]);
    }
}

proof fn lemma_cs_prefix(db: Database, ctx: Row, x: Row, z: Row, cl: Seq<Pred>)
    requires forall|c: int| 0 <= c < cl.len() ==> pshort(#[trigger] cl[c], ctx.len() + x.len()),
    ensures cs_true(db, ctx, cl, x + z) == cs_true(db, ctx, cl, x),
{
    assert(ctx + (x + z) =~= (ctx + x) + z);
    assert forall|c: int| 0 <= c < cl.len() implies
        #[trigger] eval_pred(db, ctx + (x + z), cl[c]) == eval_pred(db, ctx + x, cl[c]) by {
        assert(pshort(cl[c], ctx.len() + x.len()));
        lemma_pred_prefix(db, ctx + x, z, cl[c]);
    }
    if cs_true(db, ctx, cl, x + z) {
        assert forall|c: int| 0 <= c < cl.len() implies
            #[trigger] eval_pred(db, ctx + x, cl[c]) == Ok::<Truth, SqlError>(Truth::True) by {
            assert(eval_pred(db, ctx + (x + z), cl[c]) == eval_pred(db, ctx + x, cl[c]));
        }
    }
    if cs_true(db, ctx, cl, x) {
        assert forall|c: int| 0 <= c < cl.len() implies
            #[trigger] eval_pred(db, ctx + (x + z), cl[c]) == Ok::<Truth, SqlError>(Truth::True) by {
            assert(eval_pred(db, ctx + (x + z), cl[c]) == eval_pred(db, ctx + x, cl[c]));
        }
    }
}

proof fn lemma_left_keep(db: Database, ctx: Row, a: Seq<Row>, b: Seq<Row>, cl: Seq<Pred>, wa: nat)
    requires
        width_of(a, wa),
        forall|c: int| 0 <= c < cl.len() ==> pshort(#[trigger] cl[c], ctx.len() + wa),
    ensures product_rows(keep(a, cs_fn(db, ctx, cl)), b) == keep(product_rows(a, b), cs_fn(db, ctx, cl)),
{
    let fl = cs_fn(db, ctx, cl);
    let p = product_rows(a, b);
    lemma_keep_all(b, |x: Row| true);
    lemma_product_keep(a, b, fl, |x: Row| true, wa);
    assert forall|k: int| 0 <= k < p.len()
        implies (|x: Row| fl(left_of(x, wa)) && (|x: Row| true)(right_of(x, wa)))(#[trigger] p[k]) == fl(p[k]) by {
        let (i, j) = lemma_product_row(a, b, wa, k);
        assert(left_of(p[k], wa) == a[i]);
        assert(a[i].len() == wa);
        lemma_cs_prefix(db, ctx, a[i], b[j], cl);
    }
    lemma_keep_ext(p, |x: Row| fl(left_of(x, wa)) && (|x: Row| true)(right_of(x, wa)), fl);
}

#[verifier::spinoff_prover]
proof fn lemma_chain_product(db: Database, ctx: Row, q: Query)
    requires q is Product, chain_pre(db, ctx, q),
    ensures chain_post(db, ctx, q),
    decreases q, 0nat,
{
    hide(eval_query);
    match q {
        Query::Product { left, right } => {
            let l = *left;
            let r = *right;
            let n = ctx.len();
            let tq = ch_tree(q);
            assert(tq == Query::Product { left: Box::new(ch_tree(l)), right: right });
            let cl = ch_conjs(l);
            assert(ch_conjs(q) == cl);
            let (pl, pr) = (prod_leaves(ch_tree(l)), prod_leaves(r));
            assert(prod_leaves(tq) == pl + pr);
            assert forall|k: int| 0 <= k < pl.len() implies q_good(db, ctx, #[trigger] pl[k]) by {
                assert(prod_leaves(tq)[k] == pl[k]);
            }
            assert forall|k: int| 0 <= k < pr.len() implies q_good(db, ctx, #[trigger] pr[k]) by {
                assert(prod_leaves(tq)[pl.len() + k] == pr[k]);
            }
            lemma_tree_good(db, ctx, ch_tree(l));
            lemma_tree_good(db, ctx, r);
            lemma_ch_arity(db.schema, l);
            let a = eval_query(db, ctx, ch_tree(l))->Ok_0;
            let b = eval_query(db, ctx, r)->Ok_0;
            let wa = query_arity(db.schema, l);
            assert(width_of(a, wa));
            lemma_eval_op(db, ctx, tq);
            let p = product_rows(a, b);
            assert(eval_query(db, ctx, tq) == Ok::<Relation, SqlError>(p));
            assert(sp_short(l, n + wa));
            lemma_sp_short(l, n + wa);
            assert(cs_total(db, ctx, cl, p));
            lemma_left_total(db, ctx, a, b, cl, wa);
            assert(chain_pre(db, ctx, l));
            lemma_chain(db, ctx, l);
            let fl = cs_fn(db, ctx, cl);
            lemma_eval_op(db, ctx, q);
            assert(eval_query(db, ctx, q) == Ok::<Relation, SqlError>(product_rows(keep(a, fl), b)));
            lemma_left_keep(db, ctx, a, b, cl, wa);
        },
        _ => {},
    }
}

pub proof fn lemma_chain_flat(db: Database, ctx: Row, q: Query, qspec: Query)
    requires
        ch_ok(db.schema, ctx.len(), q),
        leaves_good(db, ctx, ch_tree(q)),
        ch_conjs(q).len() >= 1,
        qspec == (Query::Filter { pred: and_all_left(ch_conjs(q)), input: Box::new(ch_tree(q)) }),
        eval_query(db, ctx, qspec) is Ok,
    ensures
        eval_query(db, ctx, q) == eval_query(db, ctx, qspec),
{
    hide(eval_query);
    let cs = ch_conjs(q);
    let pa = and_all_left(cs);
    let tree = ch_tree(q);
    lemma_ch_atoms(q);
    lemma_and_all_left(cs);
    lemma_tree_good(db, ctx, tree);
    let rows = eval_query(db, ctx, tree)->Ok_0;
    lemma_eval_op(db, ctx, qspec);
    let fr = filter_results(db, ctx, rows, pa);
    lemma_collect_ok(fr);
    assert forall|i: int, c: int| 0 <= i < rows.len() && 0 <= c < cs.len()
        implies #[trigger] eval_pred(db, ctx + rows[i], cs[c]) is Ok by {
        assert(fr[i] is Ok);
        lemma_conjs_ok(db, ctx + rows[i], pa);
    }
    lemma_chain(db, ctx, q);
    let f = cs_fn(db, ctx, cs);
    assert(pred_keeps(db, ctx, rows, pa, f)) by {
        assert forall|i: int| 0 <= i < rows.len() implies {
            &&& #[trigger] eval_pred(db, ctx + rows[i], pa) is Ok
            &&& (eval_pred(db, ctx + rows[i], pa)->Ok_0 is True) == f(rows[i])
        } by {
            assert(fr[i] is Ok);
            assert forall|c: int| 0 <= c < cs.len() implies #[trigger] eval_pred(db, ctx + rows[i], and_conjs(pa)[c]) is Ok by {
                assert(eval_pred(db, ctx + rows[i], cs[c]) is Ok);
            }
            lemma_and_conjs(db, ctx + rows[i], pa);
        }
    }
    lemma_filter_keeps(db, ctx, rows, pa, f);
}

// ------------------------------------------------------------------------------------------- the block's inputs

pub proof fn lemma_input_good<'a>(db: Database, ctx: Row, leaf: Query, inp: &Input<'a>)
    requires
        db.schema == schema_spec(),
        db_wf(db),
        db.tables.len() == TABLE_COUNT,
        input_wf(db, inp),
        leaf_ok(db, ctx, leaf, inp),
        input_width(inp) == query_arity(db.schema, leaf),
        input_len(db, inp) > 0,
    ensures q_good(db, ctx, leaf),
{
    match inp {
        Input::Base(t) => {
            let rows = db.tables[*t as int];
            assert(eval_query(db, ctx, leaf) == Ok::<Relation, SqlError>(rows));
            assert forall|i: int| 0 <= i < rows.len() implies (#[trigger] rows[i]).len() == query_arity(db.schema, leaf) by {
                lemma_table_row(db, *t as int, i);
            }
        },
        Input::Mat(m) => {
            let rows = eval_query(db, ctx, leaf)->Ok_0;
            let mr = mrel_rows(m);
            rows.to_multiset_ensures();
            mr.to_multiset_ensures();
            assert forall|i: int| 0 <= i < rows.len() implies (#[trigger] rows[i]).len() == query_arity(db.schema, leaf) by {
                let j = lemma_bag_contains(mr, rows, i);
                assert(mr[j] == mrel_row(m, j));
            }
        },
    }
}

pub proof fn lemma_leaves_good<'a>(db: Database, ctx: Row, tree: Query, inputs: Seq<Input<'a>>)
    requires
        db.schema == schema_spec(),
        db_wf(db),
        db.tables.len() == TABLE_COUNT,
        inputs_wf(db, inputs),
        inputs.len() == prod_leaves(tree).len(),
        forall|k: int| 0 <= k < inputs.len() ==> leaf_ok(db, ctx, #[trigger] prod_leaves(tree)[k], &inputs[k]),
        forall|k: int| 0 <= k < inputs.len() ==> input_width(#[trigger] &inputs[k]) == query_arity(db.schema, prod_leaves(tree)[k]),
        forall|k: int| 0 <= k < inputs.len() ==> input_len(db, #[trigger] &inputs[k]) > 0,
    ensures leaves_good(db, ctx, tree),
{
    assert forall|k: int| 0 <= k < prod_leaves(tree).len() implies q_good(db, ctx, #[trigger] prod_leaves(tree)[k]) by {
        assert(input_wf(db, &inputs[k]));
        assert(leaf_ok(db, ctx, prod_leaves(tree)[k], &inputs[k]));
        assert(input_width(&inputs[k]) == query_arity(db.schema, prod_leaves(tree)[k]));
        assert(input_len(db, &inputs[k]) > 0);
        lemma_input_good(db, ctx, prod_leaves(tree)[k], &inputs[k]);
    }
}

// ------------------------------------------------------------------------------------------- exec

fn spine_filter(q: &EQuery) -> bool
    decreases q,
{
    match q {
        EQuery::Filter { .. } => true,
        EQuery::Product { left, .. } => spine_filter(left),
        _ => false,
    }
}

/// `q` (below an optional WHERE) is a chain with a nested `Filter`: a `JOIN ... ON` block.
pub fn chain_shape(q: &EQuery) -> bool {
    match q {
        EQuery::Filter { input, .. } => spine_filter(input),
        EQuery::Product { left, .. } => spine_filter(left),
        _ => false,
    }
}

/// The arity of a query (`None`: an unknown table or an overflow).
pub fn arity_exec(tabs: &Tables, q: &EQuery, Ghost(db): Ghost<Database>) -> (r: Option<usize>)
    requires tables_ok(tabs, db),
    ensures r matches Some(a) ==> a as nat == query_arity(db.schema, view_query(*q)),
    decreases q,
{
    match q {
        EQuery::Table(t) => {
            if *t < TABLE_COUNT {
                proof { assert(table_ok(tabs, db, *t as int)); }
                Some(tabs.ncols[*t])
            } else {
                None
            }
        },
        EQuery::Filter { input, .. } => arity_exec(tabs, input, Ghost(db)),
        EQuery::Distinct(input) => arity_exec(tabs, input, Ghost(db)),
        EQuery::Project { exprs, .. } => {
            proof { assert(view_exprs(exprs@).len() == exprs.len()); }
            Some(exprs.len())
        },
        EQuery::Product { left, right } => {
            let a = arity_exec(tabs, left, Ghost(db))?;
            let b = arity_exec(tabs, right, Ghost(db))?;
            a.checked_add(b)
        },
        EQuery::LeftJoin { left, right, .. } => {
            let a = arity_exec(tabs, left, Ghost(db))?;
            let b = arity_exec(tabs, right, Ghost(db))?;
            a.checked_add(b)
        },
        EQuery::Aggregate { aggs, .. } => {
            proof { assert(view_aggs(aggs@).len() == aggs.len()); }
            Some(aggs.len())
        },
        EQuery::GroupBy { keys, aggs, .. } => {
            proof {
                assert(view_aggs(aggs@).len() == aggs.len());
                assert(view_exprs(keys@).len() == keys.len());
            }
            keys.len().checked_add(aggs.len())
        },
    }
}

pub fn sp_short_exec(q: &EQuery, m: usize) -> (r: bool)
    ensures r ==> sp_short(view_query(*q), m as nat),
    decreases q,
{
    match q {
        EQuery::Filter { pred, input } => sp_short_exec(input, m) && pred_short(pred, m),
        EQuery::Product { left, .. } => sp_short_exec(left, m),
        _ => true,
    }
}

/// `ch_ok`, checked (`n`: the context length).
pub fn ch_ok_exec(tabs: &Tables, n: usize, q: &EQuery, Ghost(db): Ghost<Database>) -> (r: bool)
    requires tables_ok(tabs, db),
    ensures r ==> ch_ok(db.schema, n as nat, view_query(*q)),
    decreases q,
{
    match q {
        EQuery::Filter { input, .. } => ch_ok_exec(tabs, n, input, Ghost(db)),
        EQuery::Product { left, .. } => {
            if !ch_ok_exec(tabs, n, left, Ghost(db)) {
                return false;
            }
            match arity_exec(tabs, left, Ghost(db)) {
                Some(a) => {
                    if a <= usize::MAX - n {
                        sp_short_exec(left, n + a)
                    } else {
                        false
                    }
                },
                None => false,
            }
        },
        _ => true,
    }
}

pub fn collect_chain<'a>(q: &'a EQuery, leaves: &mut Vec<&'a EQuery>, conjs: &mut Vec<&'a EPred>)
    ensures
        crate::agent::relations::from_block_shape::qviews(final(leaves)@)
            == crate::agent::relations::from_block_shape::qviews(old(leaves)@) + prod_leaves(ch_tree(view_query(*q))),
        conj_views(final(conjs)@) == conj_views(old(conjs)@) + ch_conjs(view_query(*q)),
    decreases q,
{
    match q {
        EQuery::Filter { pred, input } => {
            let ghost c0 = conj_views(conjs@);
            collect_chain(input, leaves, conjs);
            crate::agent::relations::from_block_shape::collect_conjs(pred, conjs);
            proof {
                assert(c0 + ch_conjs(view_query(**input)) + and_conjs(view_pred(*pred))
                    =~= c0 + (ch_conjs(view_query(**input)) + and_conjs(view_pred(*pred))));
            }
        },
        EQuery::Product { left, right } => {
            let ghost l0 = crate::agent::relations::from_block_shape::qviews(leaves@);
            collect_chain(left, leaves, conjs);
            crate::agent::relations::from_block_shape::collect_leaves(right, leaves);
            proof {
                let vq = view_query(*q);
                assert(ch_tree(vq) == Query::Product { left: Box::new(ch_tree(view_query(**left))), right: Box::new(view_query(**right)) });
                assert(prod_leaves(ch_tree(vq)) == prod_leaves(ch_tree(view_query(**left))) + prod_leaves(view_query(**right)));
                assert(l0 + prod_leaves(ch_tree(view_query(**left))) + prod_leaves(view_query(**right))
                    =~= l0 + (prod_leaves(ch_tree(view_query(**left))) + prod_leaves(view_query(**right))));
                assert(conj_views(conjs@) =~= conj_views(old(conjs)@) + ch_conjs(vq));
            }
        },
        _ => {
            let ghost c0 = conj_views(conjs@);
            crate::agent::relations::from_block_shape::collect_leaves(q, leaves);
            proof {
                assert(ch_tree(view_query(*q)) == view_query(*q));
                assert(ch_conjs(view_query(*q)) =~= Seq::<Pred>::empty());
                assert(c0 + Seq::<Pred>::empty() =~= c0);
            }
        },
    }
}

} // verus!
