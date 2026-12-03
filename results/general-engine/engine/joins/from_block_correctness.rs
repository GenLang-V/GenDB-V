//! The link from a FROM block's tuple list to SQLSpec: the tuples on which every conjunct is `True` stand, as a
//! bag, for the outcome of the block's `Filter` over its product tree.
//!
//! Proof outline: a product tree evaluates (as a bag) to the left-deep product of its inputs' rows (`lemma_tree`,
//! via `link::join::lemma_joined_split`); that product is, in order, the joined rows of the full tuples listed in
//! lexicographic order (`all_tuples`, `lemma_all_rows`); the WHERE condition is `True` on a joined row exactly
//! when all its conjuncts are (`lemma_and_conjs`), so the filter keeps the joined rows of the satisfying tuples
//! (`lemma_keep_map`); and a duplicate-free list of exactly those tuples has the same multiset as the tuple list.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::spec::relation::*;
use crate::agent::values::sql_values::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::link::join::{keep, lemma_joined_split};
use crate::link::query::{joined_of, lemma_nodup_same_multiset, lemma_map_multiset};
use crate::engine_link::bag::{lemma_keep_bag, lemma_bag_contains};
use crate::engine_link::congruence::lemma_product_bag;
use crate::engine_link::ops::{lemma_eval_op, lemma_filter_keeps, pred_keeps};

verus! {

// ------------------------------------------------------------------------------------------- enumerating tuples

/// Every tuple of `ts` extended by one more id `0..len`, tuple-major.
pub open spec fn ext_tuples(ts: Seq<Seq<u32>>, len: nat) -> Seq<Seq<u32>>
    decreases ts.len(),
{
    if ts.len() == 0 { Seq::empty() } else { ext_tuples(ts.drop_last(), len) + ext_block(ts.last(), len) }
}

pub open spec fn ext_block(t: Seq<u32>, len: nat) -> Seq<Seq<u32>> {
    Seq::new(len, |i: int| t.push(i as u32))
}

/// All tuples of row ids of the first `k` inputs, in lexicographic order.
pub open spec fn all_tuples<'a>(db: Database, inputs: Seq<Input<'a>>, k: nat) -> Seq<Seq<u32>>
    decreases k,
{
    if k == 0 {
        seq![Seq::<u32>::empty()]
    } else {
        ext_tuples(all_tuples(db, inputs, (k - 1) as nat), input_len(db, &inputs[k - 1]))
    }
}

pub open spec fn tuple_in<'a>(db: Database, inputs: Seq<Input<'a>>, k: nat, t: Seq<u32>) -> bool {
    &&& t.len() == k
    &&& forall|j: int| 0 <= j < k ==> #[trigger] t[j] < input_len(db, &inputs[j])
}

pub open spec fn tr_fn<'a>(db: Database, inputs: Seq<Input<'a>>, k: nat) -> spec_fn(Seq<u32>) -> Row {
    |t: Seq<u32>| tuple_row_k(db, inputs, t, k)
}

pub open spec fn in_rows<'a>(db: Database, inputs: Seq<Input<'a>>) -> Seq<Seq<Row>> {
    Seq::new(inputs.len(), |j: int| input_rows(db, &inputs[j]))
}

pub open spec fn range_from(o: int, n: nat) -> Seq<nat> {
    Seq::new(n, |i: int| (o + i) as nat)
}

pub open spec fn tkeep(us: Seq<Seq<u32>>, g: spec_fn(Seq<u32>) -> bool) -> Seq<Seq<u32>>
    decreases us.len(),
{
    if us.len() == 0 {
        Seq::empty()
    } else if g(us.last()) {
        tkeep(us.drop_last(), g).push(us.last())
    } else {
        tkeep(us.drop_last(), g)
    }
}

proof fn lemma_ext_members(ts: Seq<Seq<u32>>, len: nat)
    requires len <= 0xffff_ffff,
    ensures
        forall|p: int| 0 <= p < ext_tuples(ts, len).len() ==> {
            &&& (#[trigger] ext_tuples(ts, len)[p]).len() >= 1
            &&& ts.contains(ext_tuples(ts, len)[p].drop_last())
            &&& (ext_tuples(ts, len)[p].last() as int) < len
        },
    decreases ts.len(),
{
    if ts.len() > 0 {
        let ti = ts.drop_last();
        lemma_ext_members(ti, len);
        let a = ext_tuples(ti, len);
        let b = ext_block(ts.last(), len);
        assert forall|p: int| 0 <= p < ext_tuples(ts, len).len() implies {
            &&& (#[trigger] ext_tuples(ts, len)[p]).len() >= 1
            &&& ts.contains(ext_tuples(ts, len)[p].drop_last())
            &&& (ext_tuples(ts, len)[p].last() as int) < len
        } by {
            if p < a.len() {
                assert(ext_tuples(ts, len)[p] == a[p]);
                let x = a[p].drop_last();
                assert(ti.contains(x));
                let j = choose|j: int| 0 <= j < ti.len() && ti[j] == x;
                assert(ts[j] == x);
            } else {
                let i = p - a.len();
                assert(ext_tuples(ts, len)[p] == b[i]);
                assert(b[i].drop_last() =~= ts.last());
                assert(ts[ts.len() - 1] == ts.last());
            }
        }
    }
}

proof fn lemma_ext_complete(ts: Seq<Seq<u32>>, len: nat, u: Seq<u32>)
    requires
        len <= 0xffff_ffff,
        u.len() >= 1,
        ts.contains(u.drop_last()),
        (u.last() as int) < len,
    ensures ext_tuples(ts, len).contains(u),
    decreases ts.len(),
{
    let ti = ts.drop_last();
    let a = ext_tuples(ti, len);
    let b = ext_block(ts.last(), len);
    assert(ext_tuples(ts, len) == a + b);
    if u.drop_last() == ts.last() {
        let i = u.last() as int;
        assert(b[i] =~= u);
        assert((a + b)[a.len() + i] == u);
    } else {
        let j = choose|j: int| 0 <= j < ts.len() && ts[j] == u.drop_last();
        assert(j < ts.len() - 1);
        assert(ti[j] == u.drop_last());
        lemma_ext_complete(ti, len, u);
        let p = choose|p: int| 0 <= p < a.len() && a[p] == u;
        assert((a + b)[p] == u);
    }
}

proof fn lemma_ext_nodup(ts: Seq<Seq<u32>>, len: nat)
    requires len <= 0xffff_ffff, ts.no_duplicates(),
    ensures ext_tuples(ts, len).no_duplicates(),
    decreases ts.len(),
{
    if ts.len() > 0 {
        let ti = ts.drop_last();
        assert(ti.no_duplicates()) by {
            assert forall|i: int, j: int| 0 <= i < ti.len() && 0 <= j < ti.len() && i != j implies ti[i] != ti[j] by {
                assert(ti[i] == ts[i] && ti[j] == ts[j]);
            }
        }
        lemma_ext_nodup(ti, len);
        lemma_ext_members(ti, len);
        let a = ext_tuples(ti, len);
        let b = ext_block(ts.last(), len);
        assert(b.no_duplicates()) by {
            assert forall|i: int, j: int| 0 <= i < b.len() && 0 <= j < b.len() && i != j implies b[i] != b[j] by {
                assert(b[i].last() == i as u32);
                assert(b[j].last() == j as u32);
            }
        }
        assert forall|i: int, j: int| 0 <= i < a.len() && 0 <= j < b.len() implies a[i] != b[j] by {
            assert(b[j].drop_last() =~= ts.last());
            if a[i] == b[j] {
                let x = a[i].drop_last();
                assert(ti.contains(x));
                let m = choose|m: int| 0 <= m < ti.len() && ti[m] == x;
                assert(ts[m] == ts[ts.len() - 1]);
            }
        }
        vstd::seq_lib::lemma_no_dup_in_concat(a, b);
    }
}

pub proof fn lemma_all_tuples<'a>(db: Database, inputs: Seq<Input<'a>>, k: nat)
    requires
        k <= inputs.len(),
        inputs_wf(db, inputs),
    ensures
        forall|p: int| 0 <= p < all_tuples(db, inputs, k).len() ==> tuple_in(db, inputs, k, #[trigger] all_tuples(db, inputs, k)[p]),
        forall|u: Seq<u32>| tuple_in(db, inputs, k, u) ==> #[trigger] all_tuples(db, inputs, k).contains(u),
        all_tuples(db, inputs, k).no_duplicates(),
    decreases k,
{
    let e = all_tuples(db, inputs, k);
    if k == 0 {
        assert forall|u: Seq<u32>| tuple_in(db, inputs, k, u) implies #[trigger] e.contains(u) by {
            assert(u =~= Seq::<u32>::empty());
            assert(e[0] == u);
        }
    } else {
        let k1 = (k - 1) as nat;
        lemma_all_tuples(db, inputs, k1);
        let e1 = all_tuples(db, inputs, k1);
        let len = input_len(db, &inputs[k1 as int]);
        assert(input_wf(db, &inputs[k1 as int]));
        assert(len < NULL_ID);
        assert(e == ext_tuples(e1, len));
        lemma_ext_members(e1, len);
        lemma_ext_nodup(e1, len);
        assert forall|p: int| 0 <= p < e.len() implies tuple_in(db, inputs, k, #[trigger] e[p]) by {
            let x = e[p].drop_last();
            let q = choose|q: int| 0 <= q < e1.len() && e1[q] == x;
            assert(tuple_in(db, inputs, k1, e1[q]));
            assert forall|j: int| 0 <= j < k implies #[trigger] e[p][j] < input_len(db, &inputs[j]) by {
                if j < k1 {
                    assert(e[p][j] == x[j]);
                }
            }
        }
        assert forall|u: Seq<u32>| tuple_in(db, inputs, k, u) implies #[trigger] e.contains(u) by {
            let x = u.drop_last();
            assert forall|j: int| 0 <= j < k1 implies #[trigger] x[j] < input_len(db, &inputs[j]) by {
                assert(x[j] == u[j]);
            }
            assert(tuple_in(db, inputs, k1, x));
            assert(u[k1 as int] == u.last());
            lemma_ext_complete(e1, len, u);
        }
    }
}

pub proof fn lemma_full_tuple_in<'a>(db: Database, inputs: Seq<Input<'a>>, t: Seq<u32>)
    ensures full_tuple(db, inputs, t) == tuple_in(db, inputs, inputs.len(), t),
{
    if full_tuple(db, inputs, t) {
        assert forall|j: int| 0 <= j < inputs.len() implies #[trigger] t[j] < input_len(db, &inputs[j]) by {}
    }
    if tuple_in(db, inputs, inputs.len(), t) {
        assert forall|j: int| 0 <= j < inputs.len() implies #[trigger] t[j] < input_len(db, &inputs[j]) by {}
    }
}

// ------------------------------------------------------------------------------------------- joined rows

pub proof fn lemma_tr_agree<'a>(db: Database, inputs: Seq<Input<'a>>, t1: Seq<u32>, t2: Seq<u32>, k: nat)
    requires forall|j: int| 0 <= j < k ==> t1[j] == t2[j],
    ensures tuple_row_k(db, inputs, t1, k) == tuple_row_k(db, inputs, t2, k),
    decreases k,
{
    if k > 0 {
        lemma_tr_agree(db, inputs, t1, t2, (k - 1) as nat);
        assert(t1[k - 1] == t2[k - 1]);
    }
}

proof fn lemma_ext_rows<'a>(db: Database, inputs: Seq<Input<'a>>, ts: Seq<Seq<u32>>, k: nat)
    requires
        1 <= k <= inputs.len(),
        input_wf(db, &inputs[k - 1]),
        forall|p: int| 0 <= p < ts.len() ==> (#[trigger] ts[p]).len() == k - 1,
    ensures
        ext_tuples(ts, input_len(db, &inputs[k - 1])).map_values(tr_fn(db, inputs, k))
            == product_rows(ts.map_values(tr_fn(db, inputs, (k - 1) as nat)), input_rows(db, &inputs[k - 1])),
    decreases ts.len(),
{
    let k1 = (k - 1) as nat;
    let len = input_len(db, &inputs[k1 as int]);
    let rows = input_rows(db, &inputs[k1 as int]);
    let f = tr_fn(db, inputs, k);
    let g = tr_fn(db, inputs, k1);
    assert(rows.len() == len);
    assert(len < NULL_ID);
    if ts.len() == 0 {
        assert(ext_tuples(ts, len).map_values(f) =~= Seq::<Row>::empty());
        assert(ts.map_values(g).len() == 0);
    } else {
        let ti = ts.drop_last();
        assert forall|p: int| 0 <= p < ti.len() implies (#[trigger] ti[p]).len() == k - 1 by {
            assert(ti[p] == ts[p]);
        }
        lemma_ext_rows(db, inputs, ti, k);
        let t = ts.last();
        assert(t == ts[ts.len() - 1]);
        let a = ext_tuples(ti, len);
        let b = ext_block(t, len);
        assert((a + b).map_values(f) =~= a.map_values(f) + b.map_values(f));
        let left = ts.map_values(g);
        assert(left.drop_last() =~= ti.map_values(g));
        assert(left.last() == g(t));
        assert(b.map_values(f) =~= rows.map_values(|r: Row| left.last() + r)) by {
            assert forall|i: int| 0 <= i < len implies #[trigger] b.map_values(f)[i] == left.last() + rows[i] by {
                let u = t.push(i as u32);
                assert(b[i] == u);
                assert(u[k1 as int] == i as u32);
                lemma_tr_agree(db, inputs, u, t, k1);
                assert(slot_row(db, &inputs[k1 as int], i as u32) == rows[i]);
            }
        }
    }
}

pub proof fn lemma_all_rows<'a>(db: Database, inputs: Seq<Input<'a>>, k: nat)
    requires
        1 <= k <= inputs.len(),
        inputs_wf(db, inputs),
    ensures joined_of(in_rows(db, inputs), range_from(0, k)) == all_tuples(db, inputs, k).map_values(tr_fn(db, inputs, k)),
    decreases k,
{
    let k1 = (k - 1) as nat;
    let ts = in_rows(db, inputs);
    assert(input_wf(db, &inputs[k1 as int]));
    let e1 = all_tuples(db, inputs, k1);
    lemma_all_tuples(db, inputs, k1);
    assert forall|p: int| 0 <= p < e1.len() implies (#[trigger] e1[p]).len() == k - 1 by {
        assert(tuple_in(db, inputs, k1, e1[p]));
    }
    lemma_ext_rows(db, inputs, e1, k);
    let rows = input_rows(db, &inputs[k1 as int]);
    let left = e1.map_values(tr_fn(db, inputs, k1));
    if k == 1 {
        assert(e1 == seq![Seq::<u32>::empty()]);
        assert(left =~= seq![Seq::<Val>::empty()]);
        assert(left.drop_last() =~= Seq::<Row>::empty());
        assert(product_rows(left.drop_last(), rows) == Seq::<Row>::empty());
        assert(rows.map_values(|r: Row| left.last() + r) =~= rows);
        assert(product_rows(left, rows) =~= rows);
        assert(ts[0] == rows);
    } else {
        lemma_all_rows(db, inputs, k1);
        let s = range_from(0, k);
        assert(s.drop_last() =~= range_from(0, k1));
        assert(s.last() == k1);
        assert(ts[k1 as int] == rows);
    }
}

// ------------------------------------------------------------------------------------------- product trees

pub proof fn lemma_leaves_nonempty(q: Query)
    ensures prod_leaves(q).len() >= 1,
    decreases q,
{
    match q {
        Query::Product { left, right } => {
            lemma_leaves_nonempty(*left);
            lemma_leaves_nonempty(*right);
        },
        _ => {},
    }
}

pub open spec fn tree_pre<'a>(db: Database, ctx: Row, tree: Query, inputs: Seq<Input<'a>>, o: int) -> bool {
    &&& db.tables.len() == crate::flat_tables::TABLE_COUNT
    &&& inputs_wf(db, inputs)
    &&& 0 <= o
    &&& o + prod_leaves(tree).len() <= inputs.len()
    &&& forall|k: int| 0 <= k < prod_leaves(tree).len() ==> leaf_ok(db, ctx, #[trigger] prod_leaves(tree)[k], &inputs[o + k])
}

pub open spec fn tree_post<'a>(db: Database, ctx: Row, tree: Query, inputs: Seq<Input<'a>>, o: int) -> bool {
    &&& eval_query(db, ctx, tree) is Ok
    &&& eval_query(db, ctx, tree)->Ok_0.to_multiset()
            == joined_of(in_rows(db, inputs), range_from(o, prod_leaves(tree).len())).to_multiset()
}

pub proof fn lemma_tree<'a>(db: Database, ctx: Row, tree: Query, inputs: Seq<Input<'a>>, o: int)
    requires
        db.tables.len() == crate::flat_tables::TABLE_COUNT,
        inputs_wf(db, inputs),
        0 <= o,
        o + prod_leaves(tree).len() <= inputs.len(),
        forall|k: int| 0 <= k < prod_leaves(tree).len() ==> leaf_ok(db, ctx, #[trigger] prod_leaves(tree)[k], &inputs[o + k]),
    ensures
        eval_query(db, ctx, tree) is Ok,
        eval_query(db, ctx, tree)->Ok_0.to_multiset()
            == joined_of(in_rows(db, inputs), range_from(o, prod_leaves(tree).len())).to_multiset(),
    decreases tree, 1nat,
{
    match tree {
        Query::Product { left, right } => {
            lemma_tree_product(db, ctx, tree, inputs, o);
        },
        _ => {
            lemma_tree_leaf(db, ctx, tree, inputs, o);
        },
    }
}

#[verifier::spinoff_prover]
proof fn lemma_tree_leaf<'a>(db: Database, ctx: Row, tree: Query, inputs: Seq<Input<'a>>, o: int)
    requires
        !(tree is Product),
        tree_pre(db, ctx, tree, inputs, o),
    ensures
        tree_post(db, ctx, tree, inputs, o),
{
    hide(eval_query);
    let ts = in_rows(db, inputs);
    assert(prod_leaves(tree) == seq![tree]);
    assert(leaf_ok(db, ctx, prod_leaves(tree)[0], &inputs[o + 0]));
    assert(range_from(o, 1)[0] == o);
    crate::link::query::lemma_joined_single(ts, range_from(o, 1));
    assert(joined_of(ts, range_from(o, 1)) == ts[o]);
    assert(input_wf(db, &inputs[o]));
    match inputs[o] {
        Input::Base(t) => {
            lemma_eval_op(db, ctx, tree);
        },
        Input::Mat(m) => {},
    }
}

#[verifier::spinoff_prover]
proof fn lemma_tree_product<'a>(db: Database, ctx: Row, tree: Query, inputs: Seq<Input<'a>>, o: int)
    requires
        tree is Product,
        tree_pre(db, ctx, tree, inputs, o),
    ensures
        tree_post(db, ctx, tree, inputs, o),
    decreases tree, 0nat,
{
    hide(eval_query);
    let ts = in_rows(db, inputs);
    lemma_eval_op(db, ctx, tree);
    match tree {
        Query::Product { left, right } => {
            let ll = prod_leaves(*left);
            let lr = prod_leaves(*right);
            assert(prod_leaves(tree) == ll + lr);
            lemma_leaves_nonempty(*left);
            lemma_leaves_nonempty(*right);
            assert forall|k: int| 0 <= k < ll.len() implies leaf_ok(db, ctx, #[trigger] ll[k], &inputs[o + k]) by {
                assert(prod_leaves(tree)[k] == ll[k]);
            }
            lemma_tree(db, ctx, *left, inputs, o);
            let o2 = o + ll.len();
            assert forall|k: int| 0 <= k < lr.len() implies leaf_ok(db, ctx, #[trigger] lr[k], &inputs[o2 + k]) by {
                assert(prod_leaves(tree)[ll.len() + k] == lr[k]);
                assert(o + (ll.len() + k) == o2 + k);
            }
            lemma_tree(db, ctx, *right, inputs, o2);
            let l = eval_query(db, ctx, *left)->Ok_0;
            let r = eval_query(db, ctx, *right)->Ok_0;
            let s = range_from(o, (ll.len() + lr.len()) as nat);
            let m = ll.len() as int;
            assert(s.take(m) =~= range_from(o, ll.len()));
            assert(s.skip(m) =~= range_from(o2, lr.len()));
            lemma_joined_split(ts, s, m);
            lemma_product_bag(l, joined_of(ts, s.take(m)), r, joined_of(ts, s.skip(m)));
        },
        _ => {},
    }
}

// ------------------------------------------------------------------------------------------- conditions

// ------------------------------------------------------------------------------------------- filtering tuples

pub proof fn lemma_keep_map(us: Seq<Seq<u32>>, tr: spec_fn(Seq<u32>) -> Row, f: spec_fn(Row) -> bool, g: spec_fn(Seq<u32>) -> bool)
    requires forall|i: int| 0 <= i < us.len() ==> f(tr(#[trigger] us[i])) == g(us[i]),
    ensures keep(us.map_values(tr), f) == tkeep(us, g).map_values(tr),
    decreases us.len(),
{
    if us.len() == 0 {
        assert(tkeep(us, g).map_values(tr) =~= Seq::<Row>::empty());
    } else {
        let ui = us.drop_last();
        assert forall|i: int| 0 <= i < ui.len() implies f(tr(#[trigger] ui[i])) == g(ui[i]) by {
            assert(ui[i] == us[i]);
        }
        lemma_keep_map(ui, tr, f, g);
        let rows = us.map_values(tr);
        assert(rows.drop_last() =~= ui.map_values(tr));
        assert(rows.last() == tr(us.last()));
        assert(f(tr(us[us.len() - 1])) == g(us[us.len() - 1]));
        if g(us.last()) {
            assert(tkeep(ui, g).push(us.last()).map_values(tr) =~= tkeep(ui, g).map_values(tr).push(tr(us.last())));
        }
    }
}

pub proof fn lemma_tkeep(us: Seq<Seq<u32>>, g: spec_fn(Seq<u32>) -> bool)
    ensures
        forall|p: int| 0 <= p < tkeep(us, g).len() ==> us.contains(#[trigger] tkeep(us, g)[p]) && g(tkeep(us, g)[p]),
        forall|i: int| 0 <= i < us.len() && g(#[trigger] us[i]) ==> tkeep(us, g).contains(us[i]),
        us.no_duplicates() ==> tkeep(us, g).no_duplicates(),
    decreases us.len(),
{
    if us.len() > 0 {
        let ui = us.drop_last();
        lemma_tkeep(ui, g);
        let s = tkeep(us, g);
        let si = tkeep(ui, g);
        assert forall|p: int| 0 <= p < s.len() implies us.contains(#[trigger] s[p]) && g(s[p]) by {
            if p < si.len() {
                assert(s[p] == si[p]);
                let j = choose|j: int| 0 <= j < ui.len() && ui[j] == si[p];
                assert(us[j] == ui[j]);
            } else {
                assert(s[p] == us.last());
                assert(us[us.len() - 1] == us.last());
            }
        }
        assert forall|i: int| 0 <= i < us.len() && g(#[trigger] us[i]) implies s.contains(us[i]) by {
            if i < ui.len() {
                assert(ui[i] == us[i]);
                let p = choose|p: int| 0 <= p < si.len() && si[p] == ui[i];
                assert(s[p] == si[p]);
            } else {
                assert(s[s.len() - 1] == us.last());
            }
        }
        if us.no_duplicates() {
            assert(ui.no_duplicates()) by {
                assert forall|i: int, j: int| 0 <= i < ui.len() && 0 <= j < ui.len() && i != j implies ui[i] != ui[j] by {
                    assert(ui[i] == us[i] && ui[j] == us[j]);
                }
            }
            if g(us.last()) {
                assert forall|i: int, j: int| 0 <= i < s.len() && 0 <= j < s.len() && i != j implies s[i] != s[j] by {
                    if i < si.len() && j < si.len() {
                        assert(s[i] == si[i] && s[j] == si[j]);
                    } else if i < si.len() {
                        assert(s[i] == si[i]);
                        let m = choose|m: int| 0 <= m < ui.len() && ui[m] == si[i];
                        assert(us[m] == ui[m]);
                        assert(s[j] == us[us.len() - 1]);
                    } else {
                        assert(s[j] == si[j]);
                        let m = choose|m: int| 0 <= m < ui.len() && ui[m] == si[j];
                        assert(us[m] == ui[m]);
                        assert(s[i] == us[us.len() - 1]);
                    }
                }
            }
        }
    }
}

pub proof fn lemma_exact_bag<'a, 'b>(db: Database, env: &Env<'a, 'b>, conjs: Seq<Pred>, rs: &RowSet, s: Seq<Seq<u32>>)
    requires
        block_exact(db, env, conjs, rs),
        s.no_duplicates(),
        forall|x: Seq<u32>| s.contains(x) <==> full_tuple(db, env.inputs@, x) && all_true(db, env, x, conjs),
    ensures
        s.map_values(tr_fn(db, env.inputs@, env.inputs@.len())).to_multiset()
            == src_rows(db, env.inputs@, rs).to_multiset(),
{
    let inputs = env.inputs@;
    let t = Seq::new(rs.n as nat, |r: int| src_tuple(rs, r));
    assert(t.no_duplicates()) by {
        assert forall|i: int, j: int| 0 <= i < t.len() && 0 <= j < t.len() && i != j implies t[i] != t[j] by {
            assert(src_tuple(rs, i) != src_tuple(rs, j));
        }
    }
    assert forall|x: Seq<u32>| s.contains(x) <==> t.contains(x) by {
        if s.contains(x) {
            assert(full_tuple(db, inputs, x) && all_true(db, env, x, conjs));
            let r = choose|r: int| 0 <= r < rs.n && #[trigger] src_tuple(rs, r) == x;
            assert(t[r] == x);
        }
        if t.contains(x) {
            let r = choose|r: int| 0 <= r < t.len() && t[r] == x;
            assert(src_tuple(rs, r) == x);
        }
    }
    lemma_nodup_same_multiset(s, t);
    let tr = tr_fn(db, inputs, inputs.len());
    lemma_map_multiset(s, t, tr);
    assert(t.map_values(tr) =~= src_rows(db, inputs, rs));
}

// ------------------------------------------------------------------------------------------- the block

pub open spec fn block_tree(q: Query) -> Query {
    match q { Query::Filter { pred, input } => *input, _ => q }
}

/// The leaves of the block's product tree evaluate to its inputs, with a trigger the solver can use.
/// (`block_query_ok` states the same, but its trigger contains the `match` on `q`, which Z3 refuses in patterns
/// ("'if' cannot be used in patterns"), so that quantifier can never be instantiated.)
pub open spec fn block_leaves_ok<'a>(db: Database, ctx: Row, q: Query, inputs: Seq<Input<'a>>) -> bool {
    forall|k: int| 0 <= k < inputs.len() ==> leaf_ok(db, ctx, #[trigger] prod_leaves(block_tree(q))[k], &inputs[k])
}

pub proof fn lemma_block_bag<'a, 'b>(db: Database, env: &Env<'a, 'b>, q: Query, conjs: Seq<Pred>, rs: &RowSet)
    requires
        env_ok(env, db),
        env.inputs@.len() >= 1,
        block_query_ok(db, svals_view(env.ctx@), q, env.inputs@, conjs),
        conjs_total(db, env, conjs),
        rowset_wf(db, env.inputs@, rs),
        block_exact(db, env, conjs, rs),
        block_leaves_ok(db, svals_view(env.ctx@), q, env.inputs@),
    ensures
        bag_ok(db, svals_view(env.ctx@), q, src_rows(db, env.inputs@, rs)),
{
    let ctx = svals_view(env.ctx@);
    let inputs = env.inputs@;
    let n = inputs.len();
    let tree = block_tree(q);
    let ts = in_rows(db, inputs);
    let e = all_tuples(db, inputs, n);
    let tr = tr_fn(db, inputs, n);
    let p = e.map_values(tr);
    // the product tree
    assert forall|k: int| 0 <= k < prod_leaves(tree).len() implies leaf_ok(db, ctx, #[trigger] prod_leaves(tree)[k], &inputs[0 + k]) by {
        assert(inputs[0 + k] == inputs[k]);
    }
    lemma_tree(db, ctx, tree, inputs, 0);
    lemma_all_rows(db, inputs, n);
    lemma_all_tuples(db, inputs, n);
    let rows = eval_query(db, ctx, tree)->Ok_0;
    assert(rows.to_multiset() == p.to_multiset());
    assert forall|i: int| 0 <= i < e.len() implies full_tuple(db, inputs, #[trigger] e[i]) by {
        lemma_full_tuple_in(db, inputs, e[i]);
    }
    assert forall|x: Seq<u32>| full_tuple(db, inputs, x) implies e.contains(x) by {
        lemma_full_tuple_in(db, inputs, x);
    }
    match q {
        Query::Filter { pred, input } => {
            assert(conjs == and_conjs(pred));
            // every conjunct evaluates on every full tuple, so the condition does, and is the conjunction
            assert forall|i: int| 0 <= i < e.len() implies
                (#[trigger] eval_pred(db, ctx + tr(e[i]), pred) is Ok)
                && ((eval_pred(db, ctx + tr(e[i]), pred) == Ok::<Truth, SqlError>(Truth::True)) == all_true(db, env, e[i], conjs)) by {
                let u = e[i];
                assert(env_row(db, env, u) == ctx + tr(u));
                assert forall|c: int| 0 <= c < conjs.len() implies #[trigger] eval_pred(db, ctx + tr(u), conjs[c]) is Ok by {
                    assert(eval_pred(db, env_row(db, env, u), conjs[c]) is Ok);
                }
                lemma_and_conjs(db, ctx + tr(u), pred);
                if all_true(db, env, u, conjs) {
                    assert forall|c: int| 0 <= c < conjs.len() implies
                        #[trigger] eval_pred(db, ctx + tr(u), conjs[c]) == Ok::<Truth, SqlError>(Truth::True) by {
                        assert(conj_true(db, env, u, conjs[c]));
                    }
                }
                if eval_pred(db, ctx + tr(u), pred) == Ok::<Truth, SqlError>(Truth::True) {
                    assert forall|c: int| 0 <= c < conjs.len() implies #[trigger] conj_true(db, env, u, conjs[c]) by {
                        assert(eval_pred(db, ctx + tr(u), conjs[c]) == Ok::<Truth, SqlError>(Truth::True));
                    }
                }
            }
            let f = |x: Row| eval_pred(db, ctx + x, pred) == Ok::<Truth, SqlError>(Truth::True);
            let g = |x: Seq<u32>| all_true(db, env, x, conjs);
            // the filter over the tree's rows
            assert(pred_keeps(db, ctx, rows, pred, f)) by {
                assert forall|i: int| 0 <= i < rows.len() implies {
                    &&& #[trigger] eval_pred(db, ctx + rows[i], pred) is Ok
                    &&& (eval_pred(db, ctx + rows[i], pred)->Ok_0 is True) == f(rows[i])
                } by {
                    let j = lemma_bag_contains(p, rows, i);
                    assert(p[j] == tr(e[j]));
                    assert(eval_pred(db, ctx + tr(e[j]), pred) is Ok);
                }
            }
            lemma_filter_keeps(db, ctx, rows, pred, f);
            lemma_eval_op(db, ctx, q);
            assert(eval_query(db, ctx, q) == Ok::<Relation, SqlError>(keep(rows, f)));
            lemma_keep_bag(rows, p, f);
            assert forall|i: int| 0 <= i < e.len() implies f(tr(#[trigger] e[i])) == g(e[i]) by {
                assert(eval_pred(db, ctx + tr(e[i]), pred) is Ok);
            }
            lemma_keep_map(e, tr, f, g);
            let s = tkeep(e, g);
            lemma_tkeep(e, g);
            assert forall|x: Seq<u32>| s.contains(x) <==> full_tuple(db, inputs, x) && all_true(db, env, x, conjs) by {
                if s.contains(x) {
                    let m = choose|m: int| 0 <= m < s.len() && s[m] == x;
                    assert(e.contains(s[m]) && g(s[m]));
                    let i = choose|i: int| 0 <= i < e.len() && e[i] == x;
                    assert(full_tuple(db, inputs, e[i]));
                }
                if full_tuple(db, inputs, x) && all_true(db, env, x, conjs) {
                    assert(e.contains(x));
                    let i = choose|i: int| 0 <= i < e.len() && e[i] == x;
                    assert(g(e[i]));
                }
            }
            lemma_exact_bag(db, env, conjs, rs, s);
        },
        _ => {
            assert(tree == q);
            assert(conjs.len() == 0);
            assert forall|x: Seq<u32>| e.contains(x) <==> full_tuple(db, inputs, x) && all_true(db, env, x, conjs) by {
                if e.contains(x) {
                    let i = choose|i: int| 0 <= i < e.len() && e[i] == x;
                    assert(full_tuple(db, inputs, e[i]));
                }
            }
            lemma_exact_bag(db, env, conjs, rs, e);
        },
    }
}

// ------------------------------------------------------------------------------------------- the block, as a kept product

pub open spec fn conjs_hold(db: Database, ctx: Row, cs: Seq<Pred>) -> spec_fn(Row) -> bool {
    |x: Row| forall|i: int| 0 <= i < cs.len() ==> #[trigger] eval_pred(db, ctx + x, cs[i]) == Ok::<Truth, SqlError>(Truth::True)
}

pub open spec fn conjs_ok_on(db: Database, ctx: Row, rows: Seq<Row>, cs: Seq<Pred>) -> bool {
    forall|j: int, i: int| 0 <= j < rows.len() && 0 <= i < cs.len() ==> #[trigger] eval_pred(db, ctx + rows[j], cs[i]) is Ok
}

pub proof fn lemma_block_keep<'a, 'b>(db: Database, env: &Env<'a, 'b>, tree: Query, conjs: Seq<Pred>, rs: &RowSet)
    requires
        env_ok(env, db),
        env.inputs@.len() >= 1,
        prod_leaves(tree).len() == env.inputs@.len(),
        forall|k: int| 0 <= k < env.inputs@.len() ==> leaf_ok(db, svals_view(env.ctx@), #[trigger] prod_leaves(tree)[k], &env.inputs@[k]),
        conjs_total(db, env, conjs),
        rowset_wf(db, env.inputs@, rs),
        block_exact(db, env, conjs, rs),
    ensures
        eval_query(db, svals_view(env.ctx@), tree) is Ok,
        conjs_ok_on(db, svals_view(env.ctx@), eval_query(db, svals_view(env.ctx@), tree)->Ok_0, conjs),
        keep(eval_query(db, svals_view(env.ctx@), tree)->Ok_0, conjs_hold(db, svals_view(env.ctx@), conjs)).to_multiset()
            == src_rows(db, env.inputs@, rs).to_multiset(),
{
    let ctx = svals_view(env.ctx@);
    let inputs = env.inputs@;
    let n = inputs.len();
    let e = all_tuples(db, inputs, n);
    let tr = tr_fn(db, inputs, n);
    let p = e.map_values(tr);
    assert forall|k: int| 0 <= k < prod_leaves(tree).len() implies leaf_ok(db, ctx, #[trigger] prod_leaves(tree)[k], &inputs[0 + k]) by {
        assert(inputs[0 + k] == inputs[k]);
    }
    lemma_tree(db, ctx, tree, inputs, 0);
    lemma_all_rows(db, inputs, n);
    lemma_all_tuples(db, inputs, n);
    let rows = eval_query(db, ctx, tree)->Ok_0;
    assert(rows.to_multiset() == p.to_multiset());
    assert forall|i: int| 0 <= i < e.len() implies full_tuple(db, inputs, #[trigger] e[i]) by {
        lemma_full_tuple_in(db, inputs, e[i]);
    }
    assert forall|x: Seq<u32>| full_tuple(db, inputs, x) implies e.contains(x) by {
        lemma_full_tuple_in(db, inputs, x);
    }
    assert forall|j: int, i: int| 0 <= j < rows.len() && 0 <= i < conjs.len() implies
        #[trigger] eval_pred(db, ctx + rows[j], conjs[i]) is Ok by {
        let m = lemma_bag_contains(p, rows, j);
        assert(p[m] == tr(e[m]));
        assert(full_tuple(db, inputs, e[m]));
        assert(env_row(db, env, e[m]) == ctx + tr(e[m]));
        assert(eval_pred(db, env_row(db, env, e[m]), conjs[i]) is Ok);
    }
    let f = conjs_hold(db, ctx, conjs);
    let g = |x: Seq<u32>| all_true(db, env, x, conjs);
    lemma_keep_bag(rows, p, f);
    assert forall|i: int| 0 <= i < e.len() implies f(tr(#[trigger] e[i])) == g(e[i]) by {
        let u = e[i];
        assert(env_row(db, env, u) == ctx + tr(u));
        if f(tr(u)) {
            assert forall|c: int| 0 <= c < conjs.len() implies #[trigger] conj_true(db, env, u, conjs[c]) by {
                assert(eval_pred(db, ctx + tr(u), conjs[c]) == Ok::<Truth, SqlError>(Truth::True));
            }
        }
        if g(u) {
            assert forall|c: int| 0 <= c < conjs.len() implies
                #[trigger] eval_pred(db, ctx + tr(u), conjs[c]) == Ok::<Truth, SqlError>(Truth::True) by {
                assert(conj_true(db, env, u, conjs[c]));
            }
        }
    }
    lemma_keep_map(e, tr, f, g);
    let s = tkeep(e, g);
    lemma_tkeep(e, g);
    assert forall|x: Seq<u32>| s.contains(x) <==> full_tuple(db, inputs, x) && all_true(db, env, x, conjs) by {
        if s.contains(x) {
            let m = choose|m: int| 0 <= m < s.len() && s[m] == x;
            assert(e.contains(s[m]) && g(s[m]));
            let i = choose|i: int| 0 <= i < e.len() && e[i] == x;
            assert(full_tuple(db, inputs, e[i]));
        }
        if full_tuple(db, inputs, x) && all_true(db, env, x, conjs) {
            assert(e.contains(x));
            let i = choose|i: int| 0 <= i < e.len() && e[i] == x;
            assert(g(e[i]));
        }
    }
    lemma_exact_bag(db, env, conjs, rs, s);
}

} // verus!
