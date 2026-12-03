//! Inner `JOIN .. ON` trees as one FROM block. SQL writes `a JOIN b ON c1 JOIN d ON c2 WHERE w` as
//! `Filter(w, Filter(c2, Product(Filter(c1, Product(a, b)), d)))`: conditions sit on the left spine of the products.
//! This module collects the spine's base leaves (`fl_tree`: the same product tree without the conditions) and every
//! condition's conjuncts (`fl_conjs`) and evaluates them as one block (`query_evaluator::block_rows`).
//!
//! Soundness (`lemma_flat_eval`): a condition `c` under a product's left side is evaluated on `ctx + l`, in the
//! flat block on `ctx + l + r`. Both agree when `c` reads only positions below `ctx.len() + width(l)` and holds no
//! subquery (`pshort`, checked at run time; `lemma_low_p_ext` through the toolkit's `remap`). Errors (H1): the nested
//! form evaluates `c` on every row of `l`, the flat form every conjunct on every row of the full product; the block
//! establishes the latter (`conjs_total`), and it gives the former when every input of the block has a row (checked
//! at run time), since every row of `l` then extends to a row of the product. Under that, the nested query is the
//! product kept by all conjuncts, in order.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::spec::relation::*;
use crate::spec::typing::db_wf;
use crate::schema::schema_spec;
use crate::exec::ast::*;
use crate::flat_tables::TABLE_COUNT;
use crate::link::join::{keep, left_of, right_of, lemma_keep_ext, lemma_keep_all, lemma_keep_keep, lemma_keep_members,
    lemma_product_keep, lemma_product_index};
use crate::link::query::joined_of;
use crate::engine_link::bag::lemma_bag_contains;
use crate::engine_link::ops::{lemma_eval_op, lemma_filter_keeps, pred_keeps};
use crate::engine_link::colmap::{ColMap, width_of};
use crate::engine_link::locality::{expr_reads, exprs_reads, pred_reads};
use crate::engine_link::remap::{remap_expr, remap_exprs, remap_pred, remap_reads, lemma_pred_remap};
use crate::engine_link::joins::{left_map, lemma_left_env, lemma_product_row};
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS};
use crate::agent::values::sql_values::*;
use crate::agent::storage_access::base_tables::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::joins::from_block_correctness::*;
use crate::agent::execution::query_evaluator::{eval_leaves, block_rows};
use crate::agent::relations::sources::{Src, src_ok};
use crate::agent::relations::from_block_shape::{
    collect_conjs, collect_leaves, leaves_arity, lemma_tree_arity, make_posmap, qviews
};
use crate::agent::planning::column_references::{eshort, eshorts, pshort, pred_short};

verus! {

// ------------------------------------------------------------------------------------------- the flat form

pub open spec fn fl_tree(q: Query) -> Query
    decreases q,
{
    match q {
        Query::Filter { pred, input } => fl_tree(*input),
        Query::Product { left, right } => Query::Product { left: Box::new(fl_tree(*left)), right },
        _ => q,
    }
}

pub open spec fn fl_conjs(q: Query) -> Seq<Pred>
    decreases q,
{
    match q {
        Query::Filter { pred, input } => and_conjs(pred) + fl_conjs(*input),
        Query::Product { left, right } => fl_conjs(*left),
        _ => Seq::empty(),
    }
}

// ------------------------------------------------------------------------------------------- low conditions

pub open spec fn low_all(cs: Seq<Pred>, k: nat) -> bool {
    forall|i: int| 0 <= i < cs.len() ==> pshort(#[trigger] cs[i], k)
}

fn conj_low(p: &EPred, k: usize) -> (r: bool)
    ensures r ==> low_all(and_conjs(view_pred(*p)), k as nat),
    decreases p,
{
    match p {
        EPred::And(a, b) => {
            let r = conj_low(a, k) && conj_low(b, k);
            proof {
                if r {
                    let ca = and_conjs(view_pred(**a));
                    let cb = and_conjs(view_pred(**b));
                    assert(and_conjs(view_pred(*p)) == ca + cb);
                    assert forall|i: int| 0 <= i < (ca + cb).len() implies pshort(#[trigger] (ca + cb)[i], k as nat) by {
                        if i < ca.len() {
                            assert(pshort(ca[i], k as nat));
                        } else {
                            assert(pshort(cb[i - ca.len()], k as nat));
                        }
                    }
                }
            }
            r
        },
        _ => {
            let r = pred_short(p, k);
            proof {
                assert(and_conjs(view_pred(*p)) == seq![view_pred(*p)]);
            }
            r
        },
    }
}

fn spine_low(q: &EQuery, k: usize) -> (r: bool)
    ensures r ==> low_all(fl_conjs(view_query(*q)), k as nat),
    decreases q,
{
    match q {
        EQuery::Filter { pred, input } => {
            let r = conj_low(pred, k) && spine_low(input, k);
            proof {
                if r {
                    let ca = and_conjs(view_pred(*pred));
                    let cb = fl_conjs(view_query(**input));
                    assert(fl_conjs(view_query(*q)) == ca + cb);
                    assert forall|i: int| 0 <= i < (ca + cb).len() implies pshort(#[trigger] (ca + cb)[i], k as nat) by {
                        if i < ca.len() {
                            assert(pshort(ca[i], k as nat));
                        } else {
                            assert(pshort(cb[i - ca.len()], k as nat));
                        }
                    }
                }
            }
            r
        },
        EQuery::Product { left, right } => spine_low(left, k),
        _ => true,
    }
}

// ------------------------------------------------------------------------------------------- low conditions extend

pub open spec fn id_below(m: ColMap, n: nat, k: nat) -> bool {
    &&& k <= m.len()
    &&& forall|i: int| 0 <= i < k ==> #[trigger] m[i] == i && i < n
}

pub proof fn lemma_low_e_remap(e: Expr, k: nat, m: ColMap, n: nat)
    requires eshort(e, k), id_below(m, n, k),
    ensures remap_expr(e, m, n) == e, expr_reads(e, remap_reads(m, n)),
    decreases e, 0nat,
{
    match e {
        Expr::Col(i) => {
            assert(m[i as int] == i);
        },
        Expr::Lit(_) => {},
        Expr::Neg { kind, arg } => lemma_low_e_remap(*arg, k, m, n),
        Expr::Arith { op, kind, a, b } => {
            lemma_low_e_remap(*a, k, m, n);
            lemma_low_e_remap(*b, k, m, n);
        },
        Expr::Cast { cast, arg } => lemma_low_e_remap(*arg, k, m, n),
        Expr::AddInterval { arg, months, days, micros } => lemma_low_e_remap(*arg, k, m, n),
        Expr::Call { f, args } => lemma_low_es_remap(args, k, m, n),
        Expr::If { cond, then_e, else_e } => {
            lemma_low_p_remap(*cond, k, m, n);
            lemma_low_e_remap(*then_e, k, m, n);
            lemma_low_e_remap(*else_e, k, m, n);
        },
        Expr::Subquery(q) => {},
    }
}

pub proof fn lemma_low_es_remap(es: Seq<Expr>, k: nat, m: ColMap, n: nat)
    requires eshorts(es, k), id_below(m, n, k),
    ensures remap_exprs(es, m, n) == es, exprs_reads(es, remap_reads(m, n)),
    decreases es, 1nat,
{
    if es.len() > 0 {
        lemma_low_es_remap(es.drop_last(), k, m, n);
        lemma_low_e_remap(es.last(), k, m, n);
        assert(es.drop_last().push(es.last()) =~= es);
    } else {
        assert(es =~= Seq::<Expr>::empty());
    }
}

pub proof fn lemma_low_p_remap(p: Pred, k: nat, m: ColMap, n: nat)
    requires pshort(p, k), id_below(m, n, k),
    ensures remap_pred(p, m, n) == p, pred_reads(p, remap_reads(m, n)),
    decreases p, 0nat,
{
    match p {
        Pred::Cmp { op, a, b } => {
            lemma_low_e_remap(a, k, m, n);
            lemma_low_e_remap(b, k, m, n);
        },
        Pred::And(a, b) => {
            lemma_low_p_remap(*a, k, m, n);
            lemma_low_p_remap(*b, k, m, n);
        },
        Pred::Or(a, b) => {
            lemma_low_p_remap(*a, k, m, n);
            lemma_low_p_remap(*b, k, m, n);
        },
        Pred::Not(a) => lemma_low_p_remap(*a, k, m, n),
        Pred::IsNull(e) => lemma_low_e_remap(e, k, m, n),
        Pred::OfBool(e) => lemma_low_e_remap(e, k, m, n),
        Pred::Exists(q) => {},
        Pred::AnyCmp { op, e, q } => {},
    }
}

pub proof fn lemma_low_p_ext(db: Database, ctx: Row, x: Row, y: Row, p: Pred, k: nat)
    requires pshort(p, k), k <= ctx.len() + x.len(),
    ensures eval_pred(db, ctx + (x + y), p) == eval_pred(db, ctx + x, p),
{
    let m = left_map(ctx.len(), x.len(), y.len());
    let n = ctx.len() + x.len();
    lemma_left_env(ctx, x, y);
    assert(id_below(m, n, k));
    lemma_low_p_remap(p, k, m, n);
    lemma_pred_remap(db, ctx + (x + y), ctx + x, p, m, n);
}

// ------------------------------------------------------------------------------------------- the run-time facts

pub open spec fn fl_ok(q: Query, c: nat, schema: crate::spec::types::Schema) -> bool
    decreases q,
{
    match q {
        Query::Filter { pred, input } => fl_ok(*input, c, schema),
        Query::Product { left, right } =>
            low_all(fl_conjs(*left), c + query_arity(schema, fl_tree(*left))) && fl_ok(*left, c, schema),
        _ => true,
    }
}

pub open spec fn spine_ok(db: Database, ctx: Row, q: Query) -> bool
    decreases q,
{
    match q {
        Query::Filter { pred, input } => spine_ok(db, ctx, *input),
        Query::Product { left, right } => {
            &&& eval_query(db, ctx, *right) is Ok
            &&& eval_query(db, ctx, *right)->Ok_0.len() > 0
            &&& width_of(eval_query(db, ctx, fl_tree(*left))->Ok_0, query_arity(db.schema, fl_tree(*left)))
            &&& spine_ok(db, ctx, *left)
        },
        _ => true,
    }
}

pub fn in_len<'a>(inp: &Input<'a>, tabs: &Tables, Ghost(db): Ghost<Database>) -> (n: usize)
    requires tables_ok(tabs, db), input_wf(db, inp),
    ensures n == input_len(db, inp),
{
    match inp {
        Input::Base(t) => {
            proof { assert(table_ok(tabs, db, *t as int)); }
            tabs.rows[*t]
        },
        Input::Mat(m) => m.len,
    }
}

fn in_width<'a>(inp: &Input<'a>, tabs: &Tables, Ghost(db): Ghost<Database>) -> (n: usize)
    requires tables_ok(tabs, db), input_wf(db, inp),
    ensures n == input_width(inp),
{
    match inp {
        Input::Base(t) => {
            proof { assert(table_ok(tabs, db, *t as int)); }
            tabs.ncols[*t]
        },
        Input::Mat(m) => m.width,
    }
}

pub open spec fn widths_from<'a>(schema: crate::spec::types::Schema, inputs: Seq<Input<'a>>, ls: Seq<Query>, o: int) -> bool {
    forall|j: int| o <= j < o + ls.len() && j < inputs.len() ==> input_width(#[trigger] &inputs[j]) == query_arity(schema, ls[j - o])
}

fn tree_width<'a>(t: &EQuery, o: usize, inputs: &Vec<Input<'a>>, tabs: &Tables, Ghost(db): Ghost<Database>) -> (r: Option<(usize, usize)>)
    requires
        tables_ok(tabs, db),
        inputs_wf(db, inputs@),
        widths_from(db.schema, inputs@, prod_leaves(view_query(*t)), o as int),
    ensures
        r matches Some((n, w)) ==> n == prod_leaves(view_query(*t)).len() && o + n <= inputs@.len()
            && w == query_arity(db.schema, view_query(*t)),
    decreases t,
{
    match t {
        EQuery::Product { left, right } => {
            let ghost pl = prod_leaves(view_query(**left));
            let ghost pr = prod_leaves(view_query(**right));
            proof {
                assert(prod_leaves(view_query(*t)) == pl + pr);
                assert forall|j: int| o <= j < o + pl.len() && j < inputs@.len() implies
                    input_width(#[trigger] &inputs@[j]) == query_arity(db.schema, pl[j - o]) by {
                    assert((pl + pr)[j - o] == pl[j - o]);
                }
            }
            let (nl, wl) = tree_width(left, o, inputs, tabs, Ghost(db))?;
            proof { assert(inputs@.len() == inputs.len()); }
            let o2 = o + nl;
            proof {
                assert forall|j: int| o2 <= j < o2 + pr.len() && j < inputs@.len() implies
                    input_width(#[trigger] &inputs@[j]) == query_arity(db.schema, pr[j - o2]) by {
                    assert((pl + pr)[j - o] == pr[j - o2]);
                }
            }
            let (nr, wr) = tree_width(right, o2, inputs, tabs, Ghost(db))?;
            if wl > usize::MAX - wr {
                return None;
            }
            Some((nl + nr, wl + wr))
        },
        _ => {
            if o < inputs.len() {
                proof {
                    assert(prod_leaves(view_query(*t)) == seq![view_query(*t)]);
                    assert(input_wf(db, &inputs@[o as int]));
                    assert(input_width(&inputs@[o as int]) == query_arity(db.schema, prod_leaves(view_query(*t))[o - o]));
                }
                Some((1, in_width(&inputs[o], tabs, Ghost(db))))
            } else {
                None
            }
        },
    }
}

pub fn fl_check<'a>(q: &EQuery, c: usize, inputs: &Vec<Input<'a>>, tabs: &Tables, Ghost(db): Ghost<Database>) -> (r: Option<(usize, usize)>)
    requires
        tables_ok(tabs, db),
        inputs_wf(db, inputs@),
        widths_from(db.schema, inputs@, prod_leaves(fl_tree(view_query(*q))), 0),
    ensures
        r matches Some((n, w)) ==> n == prod_leaves(fl_tree(view_query(*q))).len() && n <= inputs@.len()
            && w == query_arity(db.schema, fl_tree(view_query(*q)))
            && fl_ok(view_query(*q), c as nat, db.schema),
    decreases q,
{
    match q {
        EQuery::Filter { pred, input } => fl_check(input, c, inputs, tabs, Ghost(db)),
        EQuery::Product { left, right } => {
            let ghost pl = prod_leaves(fl_tree(view_query(**left)));
            let ghost pr = prod_leaves(view_query(**right));
            proof {
                assert(prod_leaves(fl_tree(view_query(*q))) == pl + pr);
                assert forall|j: int| 0 <= j < 0 + pl.len() && j < inputs@.len() implies
                    input_width(#[trigger] &inputs@[j]) == query_arity(db.schema, pl[j - 0]) by {
                    assert((pl + pr)[j] == pl[j]);
                }
            }
            let (nl, wl) = fl_check(left, c, inputs, tabs, Ghost(db))?;
            if wl > usize::MAX - c {
                return None;
            }
            if !spine_low(left, c + wl) {
                return None;
            }
            proof {
                assert forall|j: int| nl <= j < nl + pr.len() && j < inputs@.len() implies
                    input_width(#[trigger] &inputs@[j]) == query_arity(db.schema, pr[j - nl]) by {
                    assert((pl + pr)[j] == pr[j - nl]);
                }
            }
            let tw = tree_width(right, nl, inputs, tabs, Ghost(db));
            let (nr, wr) = match tw {
                Some(x) => x,
                None => {
                    return None;
                },
            };
            let ni = inputs.len();
            proof {
                assert(nl + nr <= ni);
            }
            if wl > usize::MAX - wr {
                return None;
            }
            Some((nl + nr, wl + wr))
        },
        _ => {
            if inputs.len() >= 1 {
                proof {
                    assert(fl_tree(view_query(*q)) == view_query(*q));
                    assert(prod_leaves(view_query(*q)) == seq![view_query(*q)]);
                    assert(input_wf(db, &inputs@[0]));
                    assert(input_width(&inputs@[0]) == query_arity(db.schema, prod_leaves(view_query(*q))[0 - 0]));
                }
                Some((1, in_width(&inputs[0], tabs, Ghost(db))))
            } else {
                None
            }
        },
    }
}

// ------------------------------------------------------------------------------------------- collecting

pub fn fl_collect<'a>(q: &'a EQuery, leaves: &mut Vec<&'a EQuery>, conjs: &mut Vec<&'a EPred>)
    ensures
        qviews(final(leaves)@) == qviews(old(leaves)@) + prod_leaves(fl_tree(view_query(*q))),
        conj_views(final(conjs)@) == conj_views(old(conjs)@) + fl_conjs(view_query(*q)),
    decreases q,
{
    match q {
        EQuery::Filter { pred, input } => {
            let ghost c0 = conj_views(conjs@);
            collect_conjs(pred, conjs);
            fl_collect(input, leaves, conjs);
            proof {
                assert(fl_conjs(view_query(*q)) == and_conjs(view_pred(*pred)) + fl_conjs(view_query(**input)));
                assert(c0 + and_conjs(view_pred(*pred)) + fl_conjs(view_query(**input))
                    =~= c0 + (and_conjs(view_pred(*pred)) + fl_conjs(view_query(**input))));
            }
        },
        EQuery::Product { left, right } => {
            let ghost l0 = qviews(leaves@);
            fl_collect(left, leaves, conjs);
            collect_leaves(right, leaves);
            proof {
                let a = prod_leaves(fl_tree(view_query(**left)));
                let b = prod_leaves(view_query(**right));
                assert(prod_leaves(fl_tree(view_query(*q))) == a + b);
                assert(l0 + a + b =~= l0 + (a + b));
                assert(fl_conjs(view_query(*q)) == fl_conjs(view_query(**left)));
            }
        },
        _ => {
            let ghost o0 = leaves@;
            leaves.push(q);
            proof {
                assert(fl_tree(view_query(*q)) == view_query(*q));
                assert(prod_leaves(view_query(*q)) == seq![view_query(*q)]);
                assert(qviews(leaves@) =~= qviews(o0) + seq![view_query(*q)]);
                assert(fl_conjs(view_query(*q)) == Seq::<Pred>::empty());
                assert(conj_views(conjs@) =~= conj_views(conjs@) + Seq::<Pred>::empty());
            }
        },
    }
}

/// The number of conditions above the first non-condition (at most 2).
fn top_filters(q: &EQuery) -> (n: u64)
    decreases q,
{
    match q {
        EQuery::Filter { input, .. } => {
            let m = top_filters(input);
            if m < 2 { m + 1 } else { 2 }
        },
        _ => 0,
    }
}

/// A condition below a product on the left spine.
fn has_nested(q: &EQuery, under: bool) -> (r: bool)
    decreases q,
{
    match q {
        EQuery::Filter { input, .. } => under || has_nested(input, under),
        EQuery::Product { left, .. } => has_nested(left, true),
        _ => false,
    }
}

// ------------------------------------------------------------------------------------------- the proof

pub proof fn lemma_trk_len<'a>(db: Database, inputs: Seq<Input<'a>>, t: Seq<u32>, k: nat)
    requires
        db.schema == schema_spec(),
        db_wf(db),
        db.tables.len() == TABLE_COUNT,
        inputs_wf(db, inputs),
        k <= inputs.len(),
        forall|j: int| 0 <= j < k ==> #[trigger] t[j] < input_len(db, &inputs[j]),
    ensures tuple_row_k(db, inputs, t, k).len() == prefix_width(inputs, k),
    decreases k,
{
    if k > 0 {
        let k1 = (k - 1) as nat;
        lemma_trk_len(db, inputs, t, k1);
        assert(input_wf(db, &inputs[k1 as int]));
        assert(t[k1 as int] < input_len(db, &inputs[k1 as int]));
        lemma_slot_row_len(db, &inputs[k1 as int], t[k1 as int]);
    }
}

pub proof fn lemma_joined_nonempty(ts: Seq<Seq<Row>>, s: Seq<nat>)
    requires forall|i: int| 0 <= i < s.len() ==> 0 <= #[trigger] s[i] < ts.len() && ts[s[i] as int].len() >= 1,
    ensures joined_of(ts, s).len() >= 1,
    decreases s.len(),
{
    if s.len() == 0 {
    } else if s.len() == 1 {
        assert(ts[s[0] as int].len() >= 1);
    } else {
        let si = s.drop_last();
        assert forall|i: int| 0 <= i < si.len() implies 0 <= #[trigger] si[i] < ts.len() && ts[si[i] as int].len() >= 1 by {
            assert(si[i] == s[i]);
        }
        lemma_joined_nonempty(ts, si);
        let a = joined_of(ts, si);
        let b = ts[s.last() as int];
        assert(s.last() == s[s.len() - 1]);
        lemma_product_index(a, b);
        assert(a.len() * b.len() >= 1) by (nonlinear_arith) requires a.len() >= 1, b.len() >= 1;
    }
}

pub proof fn lemma_pw_arity<'a>(schema: crate::spec::types::Schema, inputs: Seq<Input<'a>>, ls: Seq<Query>, k: nat)
    requires
        k <= ls.len() <= inputs.len(),
        forall|j: int| 0 <= j < ls.len() ==> input_width(&inputs[j]) == query_arity(schema, #[trigger] ls[j]),
    ensures prefix_width(inputs, k) == leaves_arity(schema, ls.take(k as int)),
    decreases k,
{
    if k > 0 {
        lemma_pw_arity(schema, inputs, ls, (k - 1) as nat);
        assert(ls.take(k as int).drop_last() =~= ls.take(k - 1));
        assert(ls.take(k as int).last() == ls[k - 1]);
    } else {
        assert(ls.take(0) =~= Seq::<Query>::empty());
    }
}

pub open spec fn spine_inputs<'a>(db: Database, ctx: Row, ls: Seq<Query>, inputs: Seq<Input<'a>>) -> bool {
    &&& db.schema == schema_spec()
    &&& db_wf(db)
    &&& db.tables.len() == TABLE_COUNT
    &&& inputs_wf(db, inputs)
    &&& ls.len() <= inputs.len()
    &&& forall|j: int| 0 <= j < inputs.len() ==> input_len(db, #[trigger] &inputs[j]) >= 1
    &&& forall|k: int| 0 <= k < ls.len() ==> leaf_ok(db, ctx, #[trigger] ls[k], &inputs[k])
    &&& forall|k: int| 0 <= k < ls.len() ==> input_width(&inputs[k]) == query_arity(db.schema, #[trigger] ls[k])
}

#[verifier::spinoff_prover]
pub proof fn lemma_tree_width<'a>(db: Database, ctx: Row, t: Query, inputs: Seq<Input<'a>>)
    requires spine_inputs(db, ctx, prod_leaves(t), inputs),
    ensures
        eval_query(db, ctx, t) is Ok,
        width_of(eval_query(db, ctx, t)->Ok_0, query_arity(db.schema, t)),
{
    let ls = prod_leaves(t);
    let nl = ls.len();
    lemma_leaves_nonempty(t);
    assert forall|k: int| 0 <= k < ls.len() implies leaf_ok(db, ctx, #[trigger] ls[k], &inputs[0 + k]) by {
        assert(inputs[0 + k] == inputs[k]);
    }
    lemma_tree(db, ctx, t, inputs, 0);
    lemma_all_rows(db, inputs, nl);
    lemma_all_tuples(db, inputs, nl);
    let rows = eval_query(db, ctx, t)->Ok_0;
    let e = all_tuples(db, inputs, nl);
    let jr = joined_of(in_rows(db, inputs), range_from(0, nl));
    assert(jr == e.map_values(tr_fn(db, inputs, nl)));
    lemma_pw_arity(db.schema, inputs, ls, nl);
    assert(ls.take(nl as int) =~= ls);
    lemma_tree_arity(db.schema, t);
    assert forall|i: int| 0 <= i < rows.len() implies (#[trigger] rows[i]).len() == query_arity(db.schema, t) by {
        let j = lemma_bag_contains(jr, rows, i);
        assert(tuple_in(db, inputs, nl, e[j]));
        lemma_trk_len(db, inputs, e[j], nl);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_tree_nonempty<'a>(db: Database, ctx: Row, t: Query, inputs: Seq<Input<'a>>, o: int)
    requires
        db.tables.len() == TABLE_COUNT,
        inputs_wf(db, inputs),
        0 <= o,
        o + prod_leaves(t).len() <= inputs.len(),
        forall|k: int| 0 <= k < prod_leaves(t).len() ==> leaf_ok(db, ctx, #[trigger] prod_leaves(t)[k], &inputs[o + k]),
        forall|j: int| 0 <= j < inputs.len() ==> input_len(db, #[trigger] &inputs[j]) >= 1,
    ensures
        eval_query(db, ctx, t) is Ok,
        eval_query(db, ctx, t)->Ok_0.len() > 0,
{
    let nr = prod_leaves(t).len();
    lemma_tree(db, ctx, t, inputs, o);
    let ts = in_rows(db, inputs);
    let s = range_from(o, nr);
    assert forall|i: int| 0 <= i < s.len() implies 0 <= #[trigger] s[i] < ts.len() && ts[s[i] as int].len() >= 1 by {
        assert(s[i] == o + i);
        assert(input_len(db, &inputs[o + i]) >= 1);
        assert(input_wf(db, &inputs[o + i]));
    }
    lemma_joined_nonempty(ts, s);
    let rows = eval_query(db, ctx, t)->Ok_0;
    rows.to_multiset_ensures();
    joined_of(ts, s).to_multiset_ensures();
}

pub proof fn lemma_spine_inputs<'a>(db: Database, ctx: Row, q: Query, inputs: Seq<Input<'a>>)
    requires spine_inputs(db, ctx, prod_leaves(fl_tree(q)), inputs),
    ensures spine_ok(db, ctx, q),
    decreases q,
{
    match q {
        Query::Filter { pred, input } => {
            lemma_spine_inputs(db, ctx, *input, inputs);
        },
        Query::Product { left, right } => {
            let tl = fl_tree(*left);
            let pl = prod_leaves(tl);
            let pr = prod_leaves(*right);
            assert(prod_leaves(fl_tree(q)) == pl + pr);
            assert forall|k: int| 0 <= k < pl.len() implies leaf_ok(db, ctx, #[trigger] pl[k], &inputs[k])
                && input_width(&inputs[k]) == query_arity(db.schema, pl[k]) by {
                assert((pl + pr)[k] == pl[k]);
            }
            assert(spine_inputs(db, ctx, pl, inputs));
            lemma_spine_inputs(db, ctx, *left, inputs);
            lemma_tree_width(db, ctx, tl, inputs);
            let o = pl.len() as int;
            assert forall|k: int| 0 <= k < pr.len() implies leaf_ok(db, ctx, #[trigger] pr[k], &inputs[o + k]) by {
                assert((pl + pr)[o + k] == pr[k]);
            }
            lemma_tree_nonempty(db, ctx, *right, inputs, o);
        },
        _ => {},
    }
}

pub proof fn lemma_fl_arity(schema: crate::spec::types::Schema, q: Query)
    ensures query_arity(schema, fl_tree(q)) == query_arity(schema, q),
    decreases q,
{
    match q {
        Query::Filter { pred, input } => lemma_fl_arity(schema, *input),
        Query::Product { left, right } => lemma_fl_arity(schema, *left),
        _ => {},
    }
}

proof fn lemma_hold_split(db: Database, ctx: Row, a: Seq<Pred>, b: Seq<Pred>, x: Row)
    ensures conjs_hold(db, ctx, a + b)(x) == (conjs_hold(db, ctx, a)(x) && conjs_hold(db, ctx, b)(x)),
{
    let ab = a + b;
    if conjs_hold(db, ctx, ab)(x) {
        assert forall|i: int| 0 <= i < a.len() implies #[trigger] eval_pred(db, ctx + x, a[i]) == Ok::<Truth, SqlError>(Truth::True) by {
            assert(ab[i] == a[i]);
        }
        assert forall|i: int| 0 <= i < b.len() implies #[trigger] eval_pred(db, ctx + x, b[i]) == Ok::<Truth, SqlError>(Truth::True) by {
            assert(ab[a.len() + i] == b[i]);
        }
    }
    if conjs_hold(db, ctx, a)(x) && conjs_hold(db, ctx, b)(x) {
        assert forall|i: int| 0 <= i < ab.len() implies #[trigger] eval_pred(db, ctx + x, ab[i]) == Ok::<Truth, SqlError>(Truth::True) by {
            if i < a.len() {
                assert(ab[i] == a[i]);
            } else {
                assert(ab[i] == b[i - a.len()]);
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_flat_filter(db: Database, ctx: Row, q: Query)
    requires
        q is Filter,
        eval_query(db, ctx, fl_tree(q)) is Ok,
        conjs_ok_on(db, ctx, eval_query(db, ctx, fl_tree(q))->Ok_0, fl_conjs(q)),
        fl_ok(q, ctx.len(), db.schema),
        spine_ok(db, ctx, q),
    ensures
        eval_query(db, ctx, q) == Ok::<Relation, SqlError>(
            keep(eval_query(db, ctx, fl_tree(q))->Ok_0, conjs_hold(db, ctx, fl_conjs(q)))),
    decreases q, 0nat,
{
    match q {
        Query::Filter { pred, input } => {
            let t = fl_tree(*input);
            assert(fl_tree(q) == t);
            let p = eval_query(db, ctx, t)->Ok_0;
            let a = and_conjs(pred);
            let b = fl_conjs(*input);
            assert(fl_conjs(q) == a + b);
            assert forall|j: int, i: int| 0 <= j < p.len() && 0 <= i < b.len() implies
                #[trigger] eval_pred(db, ctx + p[j], b[i]) is Ok by {
                assert((a + b)[a.len() + i] == b[i]);
                assert(eval_pred(db, ctx + p[j], (a + b)[a.len() + i]) is Ok);
            }
            lemma_flat_eval(db, ctx, *input);
            let fb = conjs_hold(db, ctx, b);
            let fa = conjs_hold(db, ctx, a);
            let kb = keep(p, fb);
            lemma_eval_op(db, ctx, q);
            lemma_keep_members(p, fb);
            assert(pred_keeps(db, ctx, kb, pred, fa)) by {
                assert forall|i: int| 0 <= i < kb.len() implies {
                    &&& #[trigger] eval_pred(db, ctx + kb[i], pred) is Ok
                    &&& (eval_pred(db, ctx + kb[i], pred)->Ok_0 is True) == fa(kb[i])
                } by {
                    assert(p.contains(kb[i]));
                    let j = choose|j: int| 0 <= j < p.len() && p[j] == kb[i];
                    assert forall|c: int| 0 <= c < a.len() implies #[trigger] eval_pred(db, ctx + kb[i], a[c]) is Ok by {
                        assert((a + b)[c] == a[c]);
                        assert(eval_pred(db, ctx + p[j], (a + b)[c]) is Ok);
                    }
                    lemma_and_conjs(db, ctx + kb[i], pred);
                }
            }
            lemma_filter_keeps(db, ctx, kb, pred, fa);
            lemma_keep_keep(p, fb, fa);
            assert forall|i: int| 0 <= i < p.len() implies
                (|x: Row| fb(x) && fa(x))(#[trigger] p[i]) == conjs_hold(db, ctx, a + b)(p[i]) by {
                lemma_hold_split(db, ctx, a, b, p[i]);
            }
            lemma_keep_ext(p, |x: Row| fb(x) && fa(x), conjs_hold(db, ctx, a + b));
        },
        _ => {},
    }
}

#[verifier::spinoff_prover]
proof fn lemma_flat_product(db: Database, ctx: Row, q: Query)
    requires
        q is Product,
        eval_query(db, ctx, fl_tree(q)) is Ok,
        conjs_ok_on(db, ctx, eval_query(db, ctx, fl_tree(q))->Ok_0, fl_conjs(q)),
        fl_ok(q, ctx.len(), db.schema),
        spine_ok(db, ctx, q),
    ensures
        eval_query(db, ctx, q) == Ok::<Relation, SqlError>(
            keep(eval_query(db, ctx, fl_tree(q))->Ok_0, conjs_hold(db, ctx, fl_conjs(q)))),
    decreases q, 0nat,
{
    match q {
        Query::Product { left, right } => {
            let tl = fl_tree(*left);
            let t = fl_tree(q);
            assert(t == Query::Product { left: Box::new(tl), right });
            let f = fl_conjs(*left);
            assert(fl_conjs(q) == f);
            let wa = query_arity(db.schema, tl);
            let k = ctx.len() + wa;
            assert(low_all(f, k));
            lemma_eval_op(db, ctx, t);
            let pl = eval_query(db, ctx, tl)->Ok_0;
            let pr = eval_query(db, ctx, *right)->Ok_0;
            assert(eval_query(db, ctx, tl) is Ok);
            let p = product_rows(pl, pr);
            assert(eval_query(db, ctx, t)->Ok_0 == p);
            assert(width_of(pl, wa));
            lemma_product_index(pl, pr);
            // every left row extends to a product row, on which every conjunct evaluates
            assert forall|j: int, i: int| 0 <= j < pl.len() && 0 <= i < f.len() implies
                #[trigger] eval_pred(db, ctx + pl[j], f[i]) is Ok by {
                let x = pl[j];
                let y = pr[0];
                let m = j * pr.len() + 0;
                assert(0 <= m < p.len()) by (nonlinear_arith)
                    requires 0 <= j < pl.len(), pr.len() > 0, m == j * pr.len() + 0, p.len() == pl.len() * pr.len();
                assert(p[m] == x + y);
                assert(eval_pred(db, ctx + p[m], f[i]) is Ok);
                assert(x.len() == wa);
                assert(pshort(f[i], k));
                lemma_low_p_ext(db, ctx, x, y, f[i], k);
            }
            lemma_flat_eval(db, ctx, *left);
            let ff = conjs_hold(db, ctx, f);
            lemma_eval_op(db, ctx, q);
            assert(eval_query(db, ctx, q) == Ok::<Relation, SqlError>(product_rows(keep(pl, ff), pr)));
            let tt = |r: Row| true;
            lemma_keep_all(pr, tt);
            lemma_product_keep(pl, pr, ff, tt, wa);
            let phi = |z: Row| ff(left_of(z, wa)) && tt(right_of(z, wa));
            assert forall|i: int| 0 <= i < p.len() implies phi(#[trigger] p[i]) == ff(p[i]) by {
                let (ka, lb) = lemma_product_row(pl, pr, wa, i);
                let x = pl[ka];
                let y = pr[lb];
                assert(left_of(p[i], wa) == x);
                assert(p[i] == x + y);
                assert(x.len() == wa);
                assert forall|c: int| 0 <= c < f.len() implies
                    #[trigger] eval_pred(db, ctx + (x + y), f[c]) == eval_pred(db, ctx + x, f[c]) by {
                    assert(pshort(f[c], k));
                    lemma_low_p_ext(db, ctx, x, y, f[c], k);
                }
                if ff(x) {
                    assert forall|c: int| 0 <= c < f.len() implies
                        #[trigger] eval_pred(db, ctx + p[i], f[c]) == Ok::<Truth, SqlError>(Truth::True) by {
                        assert(eval_pred(db, ctx + (x + y), f[c]) == eval_pred(db, ctx + x, f[c]));
                    }
                }
                if ff(p[i]) {
                    assert forall|c: int| 0 <= c < f.len() implies
                        #[trigger] eval_pred(db, ctx + x, f[c]) == Ok::<Truth, SqlError>(Truth::True) by {
                        assert(eval_pred(db, ctx + (x + y), f[c]) == eval_pred(db, ctx + x, f[c]));
                        assert(eval_pred(db, ctx + p[i], f[c]) == Ok::<Truth, SqlError>(Truth::True));
                    }
                }
            }
            lemma_keep_ext(p, phi, ff);
        },
        _ => {},
    }
}

pub proof fn lemma_flat_eval(db: Database, ctx: Row, q: Query)
    requires
        eval_query(db, ctx, fl_tree(q)) is Ok,
        conjs_ok_on(db, ctx, eval_query(db, ctx, fl_tree(q))->Ok_0, fl_conjs(q)),
        fl_ok(q, ctx.len(), db.schema),
        spine_ok(db, ctx, q),
    ensures
        eval_query(db, ctx, q) == Ok::<Relation, SqlError>(
            keep(eval_query(db, ctx, fl_tree(q))->Ok_0, conjs_hold(db, ctx, fl_conjs(q)))),
    decreases q, 1nat,
{
    match q {
        Query::Filter { .. } => lemma_flat_filter(db, ctx, q),
        Query::Product { .. } => lemma_flat_product(db, ctx, q),
        _ => {
            let p = eval_query(db, ctx, q)->Ok_0;
            assert(fl_tree(q) == q);
            assert(fl_conjs(q) == Seq::<Pred>::empty());
            lemma_keep_all(p, conjs_hold(db, ctx, fl_conjs(q)));
        },
    }
}

// ------------------------------------------------------------------------------------------- the evaluator

/// A JOIN tree with conditions on the left spine of its products (or several stacked conditions) as one FROM
/// block. `None`: not this shape, an input without rows, a spine condition that is not low, or a block the
/// general block path refuses; the caller then evaluates the query as before.
pub fn eval_flat<'a>(fuel: u64, q: &'a EQuery, ctx: &Vec<SVal<'a>>, tabs: &Tables, workers: usize,
    dispatch: &mut Dispatch, Ghost(db): Ghost<Database>) -> (r: Option<Src<'a>>)
    requires
        1 <= workers <= MAX_WORKERS,
        tables_ok(tabs, db),
        svals_ok(ctx@),
        fuel > 0,
    ensures
        r matches Some(s) ==> src_ok(db, tabs, ctx@, &s, view_query(*q))
            && s.posmap@.len() == query_arity(db.schema, view_query(*q)),
    decreases fuel, 0nat,
{
    if !(top_filters(q) >= 2 || has_nested(q, false)) {
        return None;
    }
    let mut leaves: Vec<&'a EQuery> = Vec::new();
    let mut conjs: Vec<&'a EPred> = Vec::new();
    fl_collect(q, &mut leaves, &mut conjs);
    let ghost vq = view_query(*q);
    let ghost tree = fl_tree(vq);
    let ghost cv = svals_view(ctx@);
    proof {
        assert(qviews(Seq::<&'a EQuery>::empty()) =~= Seq::<Query>::empty());
        assert(conj_views(Seq::<&'a EPred>::empty()) =~= Seq::<Pred>::empty());
        assert(qviews(leaves@) =~= prod_leaves(tree));
        assert(conj_views(conjs@) =~= fl_conjs(vq));
    }
    let inputs = eval_leaves(fuel - 1, &leaves, ctx, tabs, workers, dispatch, Ghost(db))?;
    let n = inputs.len();
    if n == 0 {
        return None;
    }
    let mut k: usize = 0;
    while k < n
        invariant
            tables_ok(tabs, db),
            inputs_wf(db, inputs@),
            n == inputs@.len(),
            k <= n,
            forall|j: int| 0 <= j < k ==> input_len(db, #[trigger] &inputs@[j]) >= 1,
        decreases n - k,
    {
        proof { assert(input_wf(db, &inputs@[k as int])); }
        if in_len(&inputs[k], tabs, Ghost(db)) == 0 {
            return None;
        }
        k = k + 1;
    }
    let ghost lv = qviews(leaves@);
    proof {
        assert forall|j: int| 0 <= j < 0 + lv.len() && j < inputs@.len() implies
            input_width(#[trigger] &inputs@[j]) == query_arity(db.schema, lv[j - 0]) by {}
    }
    match fl_check(q, ctx.len(), &inputs, tabs, Ghost(db)) {
        Some(_) => {},
        None => {
            return None;
        },
    }
    let posmap = make_posmap(&inputs, tabs, Ghost(db));
    proof {
        assert forall|j: int| 0 <= j < inputs@.len() implies
            leaf_ok(db, cv, view_query(*leaves@[j]), #[trigger] &inputs@[j]) by {
            assert(lv[j] == view_query(*leaves@[j]));
        }
    }
    let rs = block_rows(fuel - 1, &leaves, &inputs, &posmap, &conjs, ctx, tabs, workers, dispatch, Ghost(db))?;
    proof {
        let env = Env { ctx, tabs, inputs: &inputs, posmap: &posmap };
        let fc = fl_conjs(vq);
        assert(env_ok(&env, db));
        assert forall|k: int| 0 <= k < env.inputs@.len() implies
            leaf_ok(db, svals_view(env.ctx@), #[trigger] prod_leaves(tree)[k], &env.inputs@[k]) by {
            assert(lv[k] == prod_leaves(tree)[k]);
        }
        lemma_block_keep(db, &env, tree, fc, &rs);
        assert(spine_inputs(db, cv, prod_leaves(tree), inputs@));
        lemma_spine_inputs(db, cv, vq, inputs@);
        lemma_flat_eval(db, cv, vq);
        lemma_pw_arity(db.schema, inputs@, lv, inputs@.len());
        assert(lv.take(inputs@.len() as int) =~= lv);
        lemma_tree_arity(db.schema, tree);
        lemma_fl_arity(db.schema, vq);
    }
    Some(Src { inputs, posmap, rs })
}

} // verus!
