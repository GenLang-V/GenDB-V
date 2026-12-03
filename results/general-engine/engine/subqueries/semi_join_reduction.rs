//! Semi-join reduction of a correlated scalar aggregate's inner block (`indexed_correlated_aggregates`, `subquery_conjunct_plans::SubEntry::MAgg`). For
//! `a op (SELECT agg(..) FROM tree WHERE inner = outer AND rest)` the subquery's value on an outer row depends only on
//! the inner rows whose key equals the row's outer key. When the outer block's candidate rows of the input the outer
//! key comes from (the rows passing its kernel-supported conjuncts on that input) are few, their keys `d` are
//! collected (`outer_keys`), and the inner block is evaluated over the rows of the inner key's base input whose key
//! is in `d`, read through the key index of that column (`eval_block_dom`): the base input is replaced by a
//! materialized copy of those rows, the block is evaluated over the copy, and its tuples are mapped back to the base
//! input's row ids. The result is, as a bag, the inner block with one more conjunct, the disjunction
//! `key = d[0] OR .. OR key = d[n - 1]` (`dom_pred`): the inner rows of the keys in `d`, which give the subquery's
//! value for every outer key in `d`. The plan answers only tuples whose outer key is in `d` (the others are
//! undecided, and the block then falls back).
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::scalar::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::spec::int::*;
use crate::spec::typing::db_wf;
use crate::schema::schema_spec;
use crate::exec::ast::*;
use crate::flat_tables::TABLE_COUNT;
use crate::agent::values::sql_values::*;
use crate::agent::storage_access::base_tables::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::storage_access::key_indexes::*;
use crate::agent::subqueries::subquery_plans::{
    block_query, and_all_right, lemma_and_all_right, conjs_ok, lemma_rest_filter
};
use crate::link::join::keep;
use crate::agent::planning::conjunct_totality::{check_total, env_classes};
use crate::agent::joins::from_block::eval_block;
use crate::agent::joins::from_block_correctness::{lemma_block_bag, block_leaves_ok, block_tree};
use crate::engine_link::classes::{VClass, VKind, row_in, in_class};
use crate::spec::relation::agg_value;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::work::{filled, put};
use std::sync::Arc;
use crate::agent::relations::sources::{Src, src_ok};
use crate::agent::relations::from_block_shape::{make_posmap, qviews, collect_leaves};
use crate::agent::planning::subquery_conjunct_plans::{
    SubEntry, Subs, subs_ok, sub_entry_ok, entry_total, rest_true, dom_has
};
use crate::agent::relations::inputs_and_tuples::lemma_and_conjs;

verus! {

/// The keys and the restricted rows are at most this share (1 / `DOM_DIV`) of their tables.
pub const DOM_DIV: usize = 8;

// ------------------------------------------------------------------------------------------- the key condition

pub open spec fn key_eq(pos: nat, x: i64) -> Pred {
    Pred::Cmp { op: CmpOp::Eq, a: Expr::Col(pos), b: Expr::Lit(Literal::Int { v: x as int, kind: IntKind::Int8 }) }
}

/// The disjunction `Col(pos) = d[0] OR .. OR Col(pos) = d[n - 1]` (left-nested).
pub open spec fn dom_pred(pos: nat, d: Seq<i64>) -> Pred
    decreases d.len(),
{
    if d.len() <= 1 {
        key_eq(pos, d[0])
    } else {
        Pred::Or(Box::new(dom_pred(pos, d.drop_last())), Box::new(key_eq(pos, d.last())))
    }
}

pub proof fn lemma_dom_not_and(pos: nat, d: Seq<i64>)
    ensures !(dom_pred(pos, d) is And),
{
}

proof fn lemma_key_eq(db: Database, env: Row, pos: nat, x: i64)
    requires
        pos < env.len(),
        env[pos as int] is Int || env[pos as int] is Null,
    ensures
        env[pos as int] is Int ==>
            eval_pred(db, env, key_eq(pos, x)) == Ok::<Truth, SqlError>(truth_of(env[pos as int]->Int_0 == x as int)),
        env[pos as int] is Null ==> eval_pred(db, env, key_eq(pos, x)) == Ok::<Truth, SqlError>(Truth::Unknown),
{
    let l = Literal::Int { v: x as int, kind: IntKind::Int8 };
    assert(int_in_range(IntKind::Int8, x as int));
    assert(lit_val(l) == Ok::<Val, SqlError>(Val::Int(x as int)));
    assert(eval_expr(db, env, Expr::Col(pos)) == Ok::<Val, SqlError>(env[pos as int]));
    assert(eval_expr(db, env, Expr::Lit(l)) == Ok::<Val, SqlError>(Val::Int(x as int)));
}

/// The key condition on an integer key is its membership in `d`; on a NULL key it is `Unknown`.
pub proof fn lemma_dom_pred(db: Database, env: Row, pos: nat, d: Seq<i64>)
    requires
        d.len() >= 1,
        pos < env.len(),
        env[pos as int] is Int || env[pos as int] is Null,
    ensures
        env[pos as int] is Int ==>
            eval_pred(db, env, dom_pred(pos, d)) == Ok::<Truth, SqlError>(truth_of(dom_has(d, env[pos as int]->Int_0))),
        env[pos as int] is Null ==> eval_pred(db, env, dom_pred(pos, d)) == Ok::<Truth, SqlError>(Truth::Unknown),
    decreases d.len(),
{
    let v = env[pos as int];
    if d.len() == 1 {
        lemma_key_eq(db, env, pos, d[0]);
        if v is Int {
            let x = v->Int_0;
            if dom_has(d, x) {
                let q = choose|q: int| 0 <= q < d.len() && d[q] as int == x;
                assert(q == 0);
            }
            if d[0] as int == x {
                assert(dom_has(d, x));
            }
        }
    } else {
        let d0 = d.drop_last();
        lemma_dom_pred(db, env, pos, d0);
        lemma_key_eq(db, env, pos, d.last());
        assert(dom_pred(pos, d) == Pred::Or(Box::new(dom_pred(pos, d0)), Box::new(key_eq(pos, d.last()))));
        if v is Int {
            let x = v->Int_0;
            if dom_has(d, x) {
                let q = choose|q: int| 0 <= q < d.len() && d[q] as int == x;
                if q < d0.len() {
                    assert(d0[q] == d[q]);
                    assert(dom_has(d0, x));
                } else {
                    assert(d[q] == d.last());
                }
            }
            if dom_has(d0, x) {
                let q = choose|q: int| 0 <= q < d0.len() && d0[q] as int == x;
                assert(d[q] == d0[q]);
                assert(dom_has(d, x));
            }
            if d.last() as int == x {
                assert(d[d.len() - 1] == d.last());
                assert(dom_has(d, x));
            }
        }
    }
}

pub proof fn lemma_dom_filter(db: Database, ctx: Row, tree: Query, rv: Seq<Pred>, pd: Pred)
    requires
        eval_query(db, ctx, block_query(tree, rv.push(pd))) is Ok,
        forall|k: int| 0 <= k < rv.len() ==> !(#[trigger] rv[k] is And),
        !(pd is And),
    ensures
        eval_query(db, ctx, tree) is Ok,
        forall|j: int| 0 <= j < eval_query(db, ctx, tree)->Ok_0.len() ==>
            #[trigger] conjs_ok(db, ctx + eval_query(db, ctx, tree)->Ok_0[j], rv),
        eval_query(db, ctx, block_query(tree, rv))
            == Ok::<Relation, SqlError>(keep(eval_query(db, ctx, tree)->Ok_0, rest_true(db, ctx, rv))),
        eval_query(db, ctx, block_query(tree, rv.push(pd)))->Ok_0
            == keep(keep(eval_query(db, ctx, tree)->Ok_0, rest_true(db, ctx, rv)), where_pass(db, ctx, pd)),
{
    let rv2 = rv.push(pd);
    assert forall|k: int| 0 <= k < rv2.len() implies !(#[trigger] rv2[k] is And) by {
        if k < rv.len() { assert(rv2[k] == rv[k]); }
    }
    lemma_rest_filter(db, ctx, tree, rv2);
    let t = eval_query(db, ctx, tree)->Ok_0;
    let f = rest_true(db, ctx, rv);
    let g = where_pass(db, ctx, pd);
    let h = rest_true(db, ctx, rv2);
    assert forall|j: int| 0 <= j < t.len() implies #[trigger] conjs_ok(db, ctx + t[j], rv) by {
        assert(conjs_ok(db, ctx + t[j], rv2));
        assert forall|k: int| 0 <= k < rv.len() implies #[trigger] eval_pred(db, ctx + t[j], rv[k]) is Ok by {
            assert(rv2[k] == rv[k]);
        }
    }
    assert forall|j: int| 0 <= j < t.len() implies #[trigger] h(t[j]) == (f(t[j]) && g(t[j])) by {
        let e = ctx + t[j];
        if h(t[j]) {
            assert forall|k: int| 0 <= k < rv.len() implies #[trigger] eval_pred(db, e, rv[k]) == Ok::<Truth, SqlError>(Truth::True) by {
                assert(rv2[k] == rv[k]);
            }
            assert(rv2[rv.len() as int] == pd);
        }
        if f(t[j]) && g(t[j]) {
            assert forall|k: int| 0 <= k < rv2.len() implies #[trigger] eval_pred(db, e, rv2[k]) == Ok::<Truth, SqlError>(Truth::True) by {
                if k < rv.len() { assert(rv2[k] == rv[k]); } else { assert(rv2[k] == pd); }
            }
        }
    }
    crate::agent::subqueries::indexed_correlated_aggregates::lemma_keep_split(t, f, g, h);
    if rv.len() == 0 {
        assert(block_query(tree, rv) == tree);
        assert forall|j: int| 0 <= j < t.len() implies f(#[trigger] t[j]) by {}
        crate::link::join::lemma_keep_all(t, f);
    } else {
        let ra = and_all_right(rv);
        lemma_and_all_right(rv);
        assert forall|j: int| 0 <= j < t.len() implies {
            &&& #[trigger] eval_pred(db, ctx + t[j], ra) is Ok
            &&& (eval_pred(db, ctx + t[j], ra)->Ok_0 is True) == f(t[j])
        } by {
            assert(conjs_ok(db, ctx + t[j], rv));
            assert forall|c: int| 0 <= c < and_conjs(ra).len() implies #[trigger] eval_pred(db, ctx + t[j], and_conjs(ra)[c]) is Ok by {
                assert(and_conjs(ra)[c] == rv[c]);
            }
            lemma_and_conjs(db, ctx + t[j], ra);
            if eval_pred(db, ctx + t[j], ra)->Ok_0 is True {
                assert forall|k: int| 0 <= k < rv.len() implies #[trigger] eval_pred(db, ctx + t[j], rv[k]) == Ok::<Truth, SqlError>(Truth::True) by {
                    assert(and_conjs(ra)[k] == rv[k]);
                }
            }
            if f(t[j]) {
                assert forall|c: int| 0 <= c < and_conjs(ra).len() implies #[trigger] eval_pred(db, ctx + t[j], and_conjs(ra)[c]) == Ok::<Truth, SqlError>(Truth::True) by {
                    assert(and_conjs(ra)[c] == rv[c]);
                }
            }
        }
        crate::engine_link::ops::lemma_filter_keeps(db, ctx, t, ra, f);
        crate::engine_link::ops::lemma_eval_op(db, ctx, block_query(tree, rv));
    }
}

/// MIN / MAX over values of a class: a value of the result class (no bound on the number of values needed).
pub proof fn lemma_minmax_total(a: Agg, vs: Seq<Val>, ac: VClass)
    requires
        crate::engine_link::classes_values::vals_in(vs, ac),
        crate::agent::subqueries::subquery_plans::agg_res_spec(a, ac) is Some,
        a is Min || a is Max,
    ensures
        agg_value(a, vs) matches Ok(v) && in_class(v, crate::agent::subqueries::subquery_plans::agg_res_spec(a, ac)->Some_0.0),
{
    match a {
        Agg::Min(_) => { crate::engine_link::classes_values::lemma_extremum_class(false, vs, ac); },
        Agg::Max(_) => { crate::engine_link::classes_values::lemma_extremum_class(true, vs, ac); },
        _ => {},
    }
}

// ------------------------------------------------------------------------------------------- the outer keys

/// The keys of the outer key's candidate rows: the integer values (strictly increasing) of the column that
/// environment position `o` reads, on the rows of its base input passing the kernel-supported conjuncts other than
/// `j` (`None`: not a base input, no kernel, too many rows, no key, or keys out of order). Which keys are taken does
/// not matter for soundness: the plan answers exactly the tuples whose outer key is one of them.
pub fn outer_keys<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, j: usize, o: usize, workers: usize,
    dispatch: &mut Dispatch, Ghost(db): Ghost<Database>) -> (r: Option<Vec<i64>>)
    requires
        env_ok(env, db),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(d) ==> d@.len() >= 1,
{
    let c = env.ctx.len();
    if o < c || o - c >= env.posmap.len() {
        return None;
    }
    proof { assert(posmap_ok(env.posmap@, env.inputs@)); }
    let (k, col) = env.posmap[o - c];
    let t = match &env.inputs[k] {
        Input::Base(t) => *t,
        Input::Mat(_) => { return None; },
    };
    proof {
        assert(inputs_wf(db, env.inputs@));
        assert(input_wf(db, &env.inputs@[k as int]));
        assert(col < input_width(&env.inputs@[k as int]));
        assert(tables_ok(env.tabs, db));
        assert(table_ok(env.tabs, db, t as int));
    }
    let n = env.tabs.rows[t];
    let nc = conjs.len();
    let mut which: Vec<usize> = Vec::new();
    let mut elig: Vec<bool> = Vec::new();
    let mut x: usize = 0;
    while x < nc
        invariant
            nc == conjs@.len(),
            x <= nc,
            which@.len() == elig@.len(),
            forall|y: int| 0 <= y < which@.len() ==> (#[trigger] which@[y] as int) < nc,
        decreases nc - x,
    {
        if x != j {
            which.push(x);
            elig.push(true);
        }
        x = x + 1;
    }
    if which.len() == 0 {
        return None;
    }
    let ids = match crate::agent::filters::scan_kernels::kernel_filter_all(env, k, conjs, &which, &elig, None, workers, dispatch, Ghost(db)) {
        crate::agent::filters::scan_kernels::FilterAll::Done(ids, _) => ids,
        _ => { return None; },
    };
    let m = ids.len();
    if m == 0 || m > n / DOM_DIV {
        return None;
    }
    let mut d: Vec<i64> = Vec::with_capacity(m);
    let mut y: usize = 0;
    while y < m
        invariant
            m == ids@.len(),
            y <= m,
            tables_ok(env.tabs, db),
            t < TABLE_COUNT,
            col < table_width(t as int),
            n == db.tables[t as int].len(),
            forall|z: int| 0 <= z < ids@.len() ==> (#[trigger] ids@[z] as int) < n,
        decreases m - y,
    {
        match cell(env.tabs, t, col, ids[y] as usize, Ghost(db)) {
            SVal::Int(v) => {
                let l = d.len();
                if l > 0 {
                    let last = d[l - 1];
                    if v < last {
                        return None;
                    }
                    if v > last {
                        d.push(v);
                    }
                } else {
                    d.push(v);
                }
            },
            _ => {},
        }
        y = y + 1;
    }
    if d.len() == 0 || d.len() > 100000 {
        return None;
    }
    Some(d)
}

/// Whether `x` is one of the keys (binary search over keys in increasing order; `false` when not found).
pub fn dom_find(d: &Vec<i64>, x: i64) -> (r: bool)
    ensures r ==> dom_has(d@, x as int),
{
    let mut lo: usize = 0;
    let mut hi: usize = d.len();
    while lo < hi
        invariant lo <= hi <= d@.len(),
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        let v = d[mid];
        if v == x {
            proof { assert(d@[mid as int] as int == x as int); }
            return true;
        } else if v < x {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    false
}

// ------------------------------------------------------------------------------------------- the restricted rows

/// The row ids `ids` (strictly increasing) of `rows`: each with an integer key in `d` at column `c`, and every such
/// row.
pub open spec fn dom_rows(rows: Seq<Row>, c: int, d: Seq<i64>, ids: Seq<u32>) -> bool {
    &&& forall|y: int| 0 <= y < ids.len() ==> (#[trigger] ids[y] as int) < rows.len()
            && rows[ids[y] as int][c] is Int && dom_has(d, rows[ids[y] as int][c]->Int_0)
    &&& forall|y: int, z: int| 0 <= y < z < ids.len() ==> #[trigger] ids[y] < #[trigger] ids[z]
    &&& forall|r: int| 0 <= r < rows.len() && (#[trigger] rows[r][c]) is Int && dom_has(d, rows[r][c]->Int_0)
            ==> exists|y: int| 0 <= y < ids.len() && ids[y] as int == r
}

/// The rows of the keys `d` (in key order), read through the key index of column `c` (`None`: not increasing, or
/// more than `cap`).
fn dom_ids(kx: &KIx, d: &Vec<i64>, cap: usize, Ghost(rows): Ghost<Seq<Row>>, Ghost(c): Ghost<int>) -> (r: Option<Vec<u32>>)
    requires
        kix_ok(*kx, rows, c),
    ensures
        r matches Some(ids) ==> ids@.len() <= cap && dom_rows(rows, c, d@, ids@),
{
    let nd = d.len();
    let mut ids: Vec<u32> = Vec::new();
    let mut q: usize = 0;
    while q < nd
        invariant
            kix_ok(*kx, rows, c),
            nd == d@.len(),
            q <= nd,
            ids@.len() <= cap,
            forall|y: int| 0 <= y < ids@.len() ==> (#[trigger] ids@[y] as int) < rows.len()
                && rows[ids@[y] as int][c] is Int && dom_has(d@, rows[ids@[y] as int][c]->Int_0),
            forall|y: int, z: int| 0 <= y < z < ids@.len() ==> #[trigger] ids@[y] < #[trigger] ids@[z],
            forall|r: int, q2: int| #![trigger rows[r][c], d@[q2]] 0 <= r < rows.len() && 0 <= q2 < q
                && rows[r][c] == Val::Int(d@[q2] as int) ==> ids@.contains(r as u32),
        decreases nd - q,
    {
        let (b, e) = kix_range(kx, d[q], Ghost(rows), Ghost(c));
        let ghost v = d@[q as int] as int;
        let mut p = b;
        while p < e
            invariant
                kix_ok(*kx, rows, c),
                nd == d@.len(),
                q < nd,
                v == d@[q as int] as int,
                kix_facts(*kx, rows, c, v),
                (b as int, e as int) == kbounds(*kx, v),
                b <= p <= e,
                e <= rows.len(),
                ids@.len() <= cap,
                forall|y: int| 0 <= y < ids@.len() ==> (#[trigger] ids@[y] as int) < rows.len()
                    && rows[ids@[y] as int][c] is Int && dom_has(d@, rows[ids@[y] as int][c]->Int_0),
                forall|y: int, z: int| 0 <= y < z < ids@.len() ==> #[trigger] ids@[y] < #[trigger] ids@[z],
                forall|r: int, q2: int| #![trigger rows[r][c], d@[q2]] 0 <= r < rows.len() && 0 <= q2 < q
                    && rows[r][c] == Val::Int(d@[q2] as int) ==> ids@.contains(r as u32),
                forall|p2: int| b <= p2 < p ==> ids@.contains(kix_row(*kx, p2) as u32),
            decreases e - p,
        {
            proof {
                assert(kx.sorted || e <= kx.perm@.len());
            }
            let r = kix_row_exec(kx, p);
            proof {
                assert(0 <= kix_row(*kx, p as int) < rows.len());
                assert(rows[r as int][c] == Val::Int(v));
                assert(dom_has(d@, v));
                assert(rows.len() < u32::MAX);
            }
            let l = ids.len();
            if l > 0 && (r as u32) <= ids[l - 1] {
                return None;
            }
            if l >= cap {
                return None;
            }
            let ghost i0 = ids@;
            ids.push(r as u32);
            proof {
                assert forall|y: int| 0 <= y < ids@.len() implies (#[trigger] ids@[y] as int) < rows.len()
                    && rows[ids@[y] as int][c] is Int && dom_has(d@, rows[ids@[y] as int][c]->Int_0) by {
                    if y < l { assert(ids@[y] == i0[y]); }
                }
                assert forall|y: int, z: int| 0 <= y < z < ids@.len() implies #[trigger] ids@[y] < #[trigger] ids@[z] by {
                    if z < l { assert(ids@[y] == i0[y] && ids@[z] == i0[z]); } else if y < l - 1 {
                        assert(i0[y] < i0[l - 1]);
                    }
                }
                assert forall|r2: int, q2: int| #![trigger rows[r2][c], d@[q2]] 0 <= r2 < rows.len() && 0 <= q2 < q
                    && rows[r2][c] == Val::Int(d@[q2] as int) implies ids@.contains(r2 as u32) by {
                    assert(i0.contains(r2 as u32));
                    let y = choose|y: int| 0 <= y < i0.len() && i0[y] == r2 as u32;
                    assert(ids@[y] == i0[y]);
                }
                assert forall|p2: int| b <= p2 < p + 1 implies ids@.contains(kix_row(*kx, p2) as u32) by {
                    if p2 < p {
                        assert(i0.contains(kix_row(*kx, p2) as u32));
                        let y = choose|y: int| 0 <= y < i0.len() && i0[y] == kix_row(*kx, p2) as u32;
                        assert(ids@[y] == i0[y]);
                    } else {
                        assert(ids@[l as int] == r as u32);
                    }
                }
            }
            p = p + 1;
        }
        proof {
            assert forall|r2: int, q2: int| #![trigger rows[r2][c], d@[q2]] 0 <= r2 < rows.len() && 0 <= q2 < q + 1
                && rows[r2][c] == Val::Int(d@[q2] as int) implies ids@.contains(r2 as u32) by {
                if q2 == q {
                    let p2 = choose|p2: int| b <= p2 < e && #[trigger] kix_row(*kx, p2) == r2;
                    assert(ids@.contains(kix_row(*kx, p2) as u32));
                }
            }
        }
        q = q + 1;
    }
    proof {
        assert forall|r: int| 0 <= r < rows.len() && (#[trigger] rows[r][c]) is Int && dom_has(d@, rows[r][c]->Int_0)
            implies exists|y: int| 0 <= y < ids@.len() && ids@[y] as int == r by {
            let q2 = choose|q2: int| 0 <= q2 < d@.len() && d@[q2] as int == rows[r][c]->Int_0;
            assert(rows[r][c] == Val::Int(d@[q2] as int));
            assert(ids@.contains(r as u32));
            let y = choose|y: int| 0 <= y < ids@.len() && ids@[y] == r as u32;
            assert(ids@[y] as int == r);
        }
    }
    Some(ids)
}

fn mat_rows(tabs: &Tables, t: usize, ids: &Vec<u32>, Ghost(db): Ghost<Database>) -> (m: MRel<'static>)
    requires
        tables_ok(tabs, db),
        t < TABLE_COUNT,
        ids@.len() < NULL_ID,
        forall|y: int| 0 <= y < ids@.len() ==> (#[trigger] ids@[y] as int) < db.tables[t as int].len(),
    ensures
        mrel_wf(&m),
        m.width == table_width(t as int),
        m.len == ids@.len(),
        forall|y: int| 0 <= y < ids@.len() ==> #[trigger] mrel_row(&m, y) == db.tables[t as int][ids@[y] as int],
{
    proof { assert(table_ok(tabs, db, t as int)); }
    let w = tabs.ncols[t];
    let n = ids.len();
    let mut cols: Vec<Vec<SVal<'static>>> = Vec::with_capacity(w);
    let mut c: usize = 0;
    while c < w
        invariant
            tables_ok(tabs, db),
            t < TABLE_COUNT,
            w == table_width(t as int),
            n == ids@.len(),
            n < NULL_ID,
            forall|y: int| 0 <= y < ids@.len() ==> (#[trigger] ids@[y] as int) < db.tables[t as int].len(),
            c <= w,
            cols@.len() == c,
            forall|c2: int| 0 <= c2 < c ==> (#[trigger] cols@[c2])@.len() == n,
            forall|c2: int, y: int| 0 <= c2 < c && 0 <= y < n ==> sval_ok(#[trigger] cols@[c2]@[y])
                && cols@[c2]@[y]@ == db.tables[t as int][ids@[y] as int][c2],
        decreases w - c,
    {
        let mut col: Vec<SVal<'static>> = Vec::with_capacity(n);
        let mut y: usize = 0;
        while y < n
            invariant
                tables_ok(tabs, db),
                t < TABLE_COUNT,
                w == table_width(t as int),
                c < w,
                n == ids@.len(),
                forall|y: int| 0 <= y < ids@.len() ==> (#[trigger] ids@[y] as int) < db.tables[t as int].len(),
                y <= n,
                col@.len() == y,
                forall|y2: int| 0 <= y2 < y ==> sval_ok(#[trigger] col@[y2]) && col@[y2]@ == db.tables[t as int][ids@[y2] as int][c as int],
            decreases n - y,
        {
            let id = ids[y] as usize;
            proof {
                assert(table_ok(tabs, db, t as int));
                assert(tcol_wf(tabs.cols@[t as int][c as int], tabs.rows@[t as int] as int));
            }
            // the typed read of the stored layout (the generic cell read only for layouts it does not cover)
            let v = match col_get(&tabs.cols[t][c], id, Ghost(tabs.rows@[t as int] as int)) {
                Some(v) => {
                    proof {
                        assert(db.tables[t as int][id as int][c as int] == tcol_value(tabs.cols@[t as int][c as int], id as int));
                        lemma_table_row(db, t as int, id as int);
                        crate::exec::relational::schema::lemma_db_wf_ts_ok(db);
                        assert(crate::exec::domain::row_ts_ok(db.tables[t as int][id as int]));
                    }
                    v
                },
                None => cell(tabs, t, c, id, Ghost(db)),
            };
            col.push(v);
            y = y + 1;
        }
        let ghost c0 = cols@;
        cols.push(col);
        proof {
            assert forall|c2: int, y: int| 0 <= c2 < c + 1 && 0 <= y < n implies sval_ok(#[trigger] cols@[c2]@[y])
                && cols@[c2]@[y]@ == db.tables[t as int][ids@[y] as int][c2] by {
                if c2 < c { assert(cols@[c2] == c0[c2]); }
            }
            assert forall|c2: int| 0 <= c2 < c + 1 implies (#[trigger] cols@[c2])@.len() == n by {
                if c2 < c { assert(cols@[c2] == c0[c2]); }
            }
        }
        c = c + 1;
    }
    let m = MRel { width: w, len: n, cols };
    proof {
        assert forall|y: int| 0 <= y < ids@.len() implies #[trigger] mrel_row(&m, y) == db.tables[t as int][ids@[y] as int] by {
            lemma_table_row(db, t as int, ids@[y] as int);
            assert(mrel_row(&m, y) =~= db.tables[t as int][ids@[y] as int]);
        }
    }
    m
}

/// The value of row `i` of a stored column, `no_unwind` (`None`: a layout read only on the calling thread).
fn col_get(col: &TCol, i: usize, Ghost(n): Ghost<int>) -> (r: Option<SVal<'static>>)
    requires tcol_wf(*col, n), 0 <= i < n,
    ensures r matches Some(v) ==> v@ == tcol_value(*col, i as int),
    no_unwind
{
    match col {
        TCol::I32(v) => Some(SVal::Int(v[i] as i64)),
        TCol::I64(v) => Some(SVal::Int(v[i])),
        TCol::N32(v, sc) => Some(SVal::Num(v[i] as i128, *sc)),
        TCol::N64(v, sc) => Some(SVal::Num(v[i] as i128, *sc)),
        TCol::N128(v, sc) => Some(SVal::Num(v[i], *sc)),
        TCol::T32(o, b) => {
            let lo = o[i] as usize;
            let hi = o[i + 1] as usize;
            proof {
                assert(o@[i as int] <= o@[i + 1] <= b@.len());
            }
            let (_, tail) = b.split_at(lo);
            let (mid, _) = tail.split_at(hi - lo);
            proof {
                assert(mid@ =~= b@.subrange(lo as int, hi as int));
            }
            Some(SVal::Text(mid))
        },
        TCol::T64(o, b) => {
            let o0 = o[0];
            let a = o[i];
            let z = o[i + 1];
            proof {
                assert(0 <= o@[0] <= o@[i as int]);
                assert(o@[i as int] <= o@[i as int + 1]);
                assert(o@[i as int + 1] <= o@[o@.len() - 1]);
                assert(b@.len() == o@[o@.len() - 1] - o@[0]);
            }
            let lo = (a - o0) as usize;
            let hi = (z - o0) as usize;
            let (_, tail) = b.split_at(lo);
            let (mid, _) = tail.split_at(hi - lo);
            proof {
                assert(mid@ =~= b@.subrange(lo as int, hi as int));
            }
            Some(SVal::Text(mid))
        },
        TCol::T64Z(o, b) => {
            let a = o[i];
            let z = o[i + 1];
            proof {
                assert(0 <= o@[i as int] <= o@[i + 1] <= b@.len());
            }
            let lo = a as usize;
            let hi = z as usize;
            let (_, tail) = b.split_at(lo);
            let (mid, _) = tail.split_at(hi - lo);
            proof {
                assert(mid@ =~= b@.subrange(lo as int, hi as int));
            }
            Some(SVal::Text(mid))
        },
        TCol::Dict { codes, offs, bytes } => {
            let d = codes[i] as usize;
            proof {
                assert((codes@[i as int] as int) < offs@.len() - 1);
                assert(offs@[d as int] <= offs@[d + 1] <= bytes@.len());
            }
            let lo = offs[d] as usize;
            let hi = offs[d + 1] as usize;
            let (_, tail) = bytes.split_at(lo);
            let (mid, _) = tail.split_at(hi - lo);
            proof {
                assert(mid@ =~= bytes@.subrange(lo as int, hi as int));
            }
            Some(SVal::Text(mid))
        },
        _ => None,
    }
}

/// One column's values at rows `ids[lo .. hi]` of a stored column, read on a worker task.
pub struct MatTask {
    pub col: TCol,
    pub c: usize,
    pub n: usize,
    pub ids: Arc<Vec<u32>>,
    pub lo: usize,
    pub hi: usize,
    pub out: Vec<SVal<'static>>,
}

impl WorkerTask for MatTask {
    type Output = (Vec<SVal<'static>>, bool, usize, usize);

    open spec fn pre(&self) -> bool {
        &&& tcol_wf(self.col, self.n as int)
        &&& self.lo <= self.hi <= (*self.ids)@.len()
        &&& forall|y: int| 0 <= y < (*self.ids)@.len() ==> (#[trigger] (*self.ids)@[y] as int) < self.n
        &&& self.out@.len() == self.hi - self.lo
    }

    open spec fn post(&self, o: (Vec<SVal<'static>>, bool, usize, usize)) -> bool {
        &&& o.0@.len() == self.hi - self.lo
        &&& o.2 == self.c
        &&& o.3 == self.lo
        &&& o.1 ==> forall|y: int| 0 <= y < o.0@.len() ==>
                (#[trigger] o.0@[y])@ == tcol_value(self.col, (*self.ids)@[self.lo + y] as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (o: (Vec<SVal<'static>>, bool, usize, usize)) {
        let MatTask { col, c, n, ids, lo, hi, out } = self;
        let mut out = out;
        let il: &Vec<u32> = &*ids;
        let mut ok = true;
        let mut y: usize = lo;
        while y < hi
            invariant
                tcol_wf(col, n as int),
                lo <= y <= hi <= il@.len(),
                il@ == (*ids)@,
                forall|z: int| 0 <= z < il@.len() ==> (#[trigger] il@[z] as int) < n,
                out@.len() == hi - lo,
                ok ==> forall|z: int| 0 <= z < y - lo ==> (#[trigger] out@[z])@ == tcol_value(col, il@[lo + z] as int),
            decreases hi - y,
        {
            let id = il[y] as usize;
            match col_get(&col, id, Ghost(n as int)) {
                Some(v) => {
                    let ghost o0 = out@;
                    put(&mut out, y - lo, v);
                    proof {
                        if ok {
                            assert forall|z: int| 0 <= z < y + 1 - lo implies (#[trigger] out@[z])@ == tcol_value(col, il@[lo + z] as int) by {
                                if z < y - lo { assert(out@[z] == o0[z]); }
                            }
                        }
                    }
                    y = y + 1;
                },
                None => {
                    // a layout read only on the calling thread: stop, the caller builds the rows itself
                    ok = false;
                    y = hi;
                },
            }
        }
        (out, ok, c, lo)
    }
}

/// `mat_rows` on worker tasks: each column's rows cut into chunks, one task per chunk (`None`: one worker, few
/// rows, a column layout read only on the calling thread, or the workers failed).
fn mat_rows_par(tabs: &Tables, t: usize, ids: &Arc<Vec<u32>>, workers: usize, dispatch: &mut Dispatch,
    Ghost(db): Ghost<Database>) -> (r: Option<MRel<'static>>)
    requires
        tables_ok(tabs, db),
        t < TABLE_COUNT,
        (**ids)@.len() < NULL_ID,
        forall|y: int| 0 <= y < (**ids)@.len() ==> (#[trigger] (**ids)@[y] as int) < db.tables[t as int].len(),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(m) ==> {
            &&& mrel_wf(&m)
            &&& m.width == table_width(t as int)
            &&& m.len == (**ids)@.len()
            &&& forall|y: int| 0 <= y < (**ids)@.len() ==> #[trigger] mrel_row(&m, y) == db.tables[t as int][(**ids)@[y] as int]
        },
{
    proof { assert(table_ok(tabs, db, t as int)); }
    let w = tabs.ncols[t];
    let n = ids.len();
    let tn = tabs.rows[t];
    if w == 0 || w > workers || tn == 0 || n < 4096 {
        return None;
    }
    // Up to 2^20 rows, one task per column: its output is the column, no concatenation on the calling thread.
    let per = if n <= 0x10_0000 { 1 } else { workers / w };
    if per == 0 || per > MAX_WORKERS {
        return None;
    }
    let chunk = n / per + 1;
    let ghost iv = (**ids)@;
    // Tasks in reverse order (last column's last chunk first): popping the outputs gives column 0's chunks first.
    let mut tasks: Vec<MatTask> = Vec::new();
    let mut c = w;
    while c > 0
        invariant
            tables_ok(tabs, db),
            t < TABLE_COUNT,
            w == table_width(t as int),
            tn == db.tables[t as int].len(),
            tn > 0,
            c <= w,
            n == iv.len(),
            iv == (**ids)@,
            forall|y: int| 0 <= y < iv.len() ==> (#[trigger] iv[y] as int) < tn,
            tasks@.len() <= MAX_WORKERS,
            forall|q: int| 0 <= q < tasks@.len() ==> (#[trigger] tasks@[q]).pre() && tasks@[q].c < w
                && tasks@[q].col == tabs.cols@[t as int][tasks@[q].c as int] && (*tasks@[q].ids)@ == iv && tasks@[q].n == tn,
            per <= MAX_WORKERS,
            chunk <= n + 1,
            n < NULL_ID,
            tn == tabs.rows@[t as int],
        decreases c,
    {
        c = c - 1;
        let mut k = per;
        while k > 0
            invariant
                tables_ok(tabs, db),
                t < TABLE_COUNT,
                w == table_width(t as int),
                tn == db.tables[t as int].len(),
                tn > 0,
                c < w,
                n == iv.len(),
                iv == (**ids)@,
                forall|y: int| 0 <= y < iv.len() ==> (#[trigger] iv[y] as int) < tn,
                tasks@.len() <= MAX_WORKERS,
                forall|q: int| 0 <= q < tasks@.len() ==> (#[trigger] tasks@[q]).pre() && tasks@[q].c < w
                    && tasks@[q].col == tabs.cols@[t as int][tasks@[q].c as int] && (*tasks@[q].ids)@ == iv && tasks@[q].n == tn,
                k <= per,
                per <= MAX_WORKERS,
                chunk <= n + 1,
                n < NULL_ID,
                tn == tabs.rows@[t as int],
            decreases k,
        {
            k = k - 1;
            proof {
                assert((k as u64) * (chunk as u64) <= 64 * 0x1_0000_0000) by (nonlinear_arith)
                    requires k < 64, chunk <= 0x1_0000_0000;
            }
            let lo64 = (k as u64) * (chunk as u64);
            let lo = if lo64 >= n as u64 { n } else { lo64 as usize };
            let hi = if n - lo > chunk { lo + chunk } else { n };
            if lo < hi {
                if tasks.len() >= MAX_WORKERS {
                    return None;
                }
                proof {
                    assert(table_ok(tabs, db, t as int));
                    assert(tcol_wf(tabs.cols@[t as int][c as int], tabs.rows@[t as int] as int));
                }
                let col = crate::agent::expressions::compiled_expressions::tcol_copy(&tabs.cols[t][c]);
                let out: Vec<SVal<'static>> = filled(hi - lo, SVal::Null);
                let task = MatTask { col, c, n: tn, ids: ids.clone(), lo, hi, out };
                let ghost t0 = tasks@;
                tasks.push(task);
                proof {
                    assert forall|q: int| 0 <= q < tasks@.len() implies (#[trigger] tasks@[q]).pre() && tasks@[q].c < w
                        && tasks@[q].col == tabs.cols@[t as int][tasks@[q].c as int] && (*tasks@[q].ids)@ == iv && tasks@[q].n == tn by {
                        if q < t0.len() { assert(tasks@[q] == t0[q]); }
                    }
                }
            }
        }
    }
    let ghost ts = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { return None; },
    };
    let mut outs = outs;
    let ghost w0 = outs@;
    let mut cols: Vec<Vec<SVal<'static>>> = Vec::with_capacity(w);
    let mut c: usize = 0;
    while c < w
        invariant
            tables_ok(tabs, db),
            t < TABLE_COUNT,
            w == table_width(t as int),
            tn == db.tables[t as int].len(),
            n == iv.len(),
            n < NULL_ID,
            forall|y: int| 0 <= y < iv.len() ==> (#[trigger] iv[y] as int) < tn,
            w0.len() == ts.len(),
            forall|q: int| 0 <= q < ts.len() ==> #[trigger] ts[q].post(w0[q]),
            forall|q: int| 0 <= q < ts.len() ==> (#[trigger] ts[q]).c < w
                && ts[q].col == tabs.cols@[t as int][ts[q].c as int] && (*ts[q].ids)@ == iv && ts[q].n == tn,
            outs@.len() <= w0.len(),
            outs@ == w0.subrange(0, outs@.len() as int),
            c <= w,
            cols@.len() == c,
            forall|c2: int| 0 <= c2 < c ==> (#[trigger] cols@[c2])@.len() == n,
            forall|c2: int, y: int| 0 <= c2 < c && 0 <= y < n ==> sval_ok(#[trigger] cols@[c2]@[y])
                && cols@[c2]@[y]@ == db.tables[t as int][iv[y] as int][c2],
        decreases w - c,
    {
        let mut cur: Vec<SVal<'static>> = Vec::new();
        while cur.len() < n
            invariant
                tables_ok(tabs, db),
                t < TABLE_COUNT,
                w == table_width(t as int),
                tn == db.tables[t as int].len(),
                n == iv.len(),
                forall|y: int| 0 <= y < iv.len() ==> (#[trigger] iv[y] as int) < tn,
                w0.len() == ts.len(),
                forall|q: int| 0 <= q < ts.len() ==> #[trigger] ts[q].post(w0[q]),
                forall|q: int| 0 <= q < ts.len() ==> (#[trigger] ts[q]).c < w
                    && ts[q].col == tabs.cols@[t as int][ts[q].c as int] && (*ts[q].ids)@ == iv && ts[q].n == tn,
                outs@.len() <= w0.len(),
                outs@ == w0.subrange(0, outs@.len() as int),
                c < w,
                cur@.len() <= n,
                forall|y: int| 0 <= y < cur@.len() ==> sval_ok(#[trigger] cur@[y])
                    && cur@[y]@ == db.tables[t as int][iv[y] as int][c as int],
            decreases outs@.len(),
        {
            let ghost q = outs@.len() - 1;
            let o = match outs.pop() {
                Some(o) => o,
                None => { return None; },
            };
            proof {
                assert(o == w0[q]);
                assert(ts[q].post(w0[q]));
                assert(outs@ =~= w0.subrange(0, outs@.len() as int));
            }
            let (vals, ok, oc, olo) = o;
            if !ok || oc != c || olo != cur.len() || vals.len() > n - cur.len() || vals.len() == 0 {
                return None;
            }
            let ghost c0 = cur@;
            let mut vals = vals;
            let ghost v0 = vals@;
            if cur.len() == 0 {
                cur = vals;
            } else {
                cur.append(&mut vals);
            }
            proof {
                assert forall|y: int| 0 <= y < cur@.len() implies sval_ok(#[trigger] cur@[y])
                    && cur@[y]@ == db.tables[t as int][iv[y] as int][c as int] by {
                    if y >= c0.len() {
                        let z = y - c0.len();
                        assert(cur@[y] == v0[z]);
                        assert(v0[z]@ == tcol_value(ts[q].col, iv[ts[q].lo + z] as int));
                        assert(ts[q].lo == c0.len());
                        assert(table_ok(tabs, db, t as int));
                        let id = iv[y] as int;
                        assert(db.tables[t as int][id][c as int] == tcol_value(tabs.cols@[t as int][c as int], id));
                        lemma_table_row(db, t as int, id);
                        crate::exec::relational::schema::lemma_db_wf_ts_ok(db);
                        assert(crate::exec::domain::row_ts_ok(db.tables[t as int][id]));
                    } else {
                        assert(cur@[y] == c0[y]);
                    }
                }
            }
        }
        let ghost cs0 = cols@;
        cols.push(cur);
        proof {
            assert forall|c2: int, y: int| 0 <= c2 < c + 1 && 0 <= y < n implies sval_ok(#[trigger] cols@[c2]@[y])
                && cols@[c2]@[y]@ == db.tables[t as int][iv[y] as int][c2] by {
                if c2 < c { assert(cols@[c2] == cs0[c2]); }
            }
            assert forall|c2: int| 0 <= c2 < c + 1 implies (#[trigger] cols@[c2])@.len() == n by {
                if c2 < c { assert(cols@[c2] == cs0[c2]); }
            }
        }
        c = c + 1;
    }
    let m = MRel { width: w, len: n, cols };
    proof {
        assert forall|y: int| 0 <= y < iv.len() implies #[trigger] mrel_row(&m, y) == db.tables[t as int][iv[y] as int] by {
            lemma_table_row(db, t as int, iv[y] as int);
            assert(mrel_row(&m, y) =~= db.tables[t as int][iv[y] as int]);
        }
    }
    Some(m)
}

// ------------------------------------------------------------------------------------------- tuples mapped back

/// A tuple over the restricted inputs, with its id at input `lk` mapped to the base row.
pub open spec fn map_tup(u: Seq<u32>, lk: int, ids: Seq<u32>) -> Seq<u32> {
    u.update(lk, ids[u[lk] as int])
}

pub open spec fn swap_ok<'a>(db: Database, inputs: Seq<Input<'a>>, minputs: Seq<Input<'a>>, lk: int, lt: int, ids: Seq<u32>) -> bool {
    &&& 0 <= lk < inputs.len()
    &&& 0 <= lt < 0x1_0000_0000
    &&& minputs.len() == inputs.len()
    &&& inputs[lk] == Input::<'a>::Base(lt as usize)
    &&& forall|k: int| 0 <= k < inputs.len() && k != lk ==> #[trigger] minputs[k] == inputs[k]
    &&& minputs[lk] matches Input::Mat(m) && m.len == ids.len() && m.width == table_width(lt)
            && forall|y: int| 0 <= y < ids.len() ==> #[trigger] mrel_row(&m, y) == db.tables[lt][ids[y] as int]
    &&& forall|y: int| 0 <= y < ids.len() ==> (#[trigger] ids[y] as int) < db.tables[lt].len()
    &&& forall|y: int, z: int| 0 <= y < z < ids.len() ==> #[trigger] ids[y] < #[trigger] ids[z]
}

proof fn lemma_map_row<'a>(db: Database, inputs: Seq<Input<'a>>, minputs: Seq<Input<'a>>, lk: int, lt: int, ids: Seq<u32>,
    u: Seq<u32>, k: nat)
    requires
        swap_ok(db, inputs, minputs, lk, lt, ids),
        full_tuple(db, minputs, u),
        inputs_wf(db, inputs),
        inputs_wf(db, minputs),
        k <= inputs.len(),
    ensures
        full_tuple(db, inputs, map_tup(u, lk, ids)),
        tuple_row_k(db, minputs, u, k) == tuple_row_k(db, inputs, map_tup(u, lk, ids), k),
    decreases k,
{
    let t = map_tup(u, lk, ids);
    assert(u[lk] < input_len(db, &minputs[lk]));
    assert forall|j: int| 0 <= j < inputs.len() implies #[trigger] t[j] < input_len(db, &inputs[j]) by {
        if j != lk {
            assert(minputs[j] == inputs[j]);
            assert(t[j] == u[j]);
            assert(u[j] < input_len(db, &minputs[j]));
        } else {
            assert(t[j] == ids[u[lk] as int]);
        }
    }
    if k > 0 {
        let k1 = (k - 1) as nat;
        lemma_map_row(db, inputs, minputs, lk, lt, ids, u, k1);
        if k1 as int != lk {
            assert(minputs[k1 as int] == inputs[k1 as int]);
            assert(t[k1 as int] == u[k1 as int]);
        } else {
            let m = minputs[lk]->Mat_0;
            let y = u[lk] as int;
            assert(u[lk] < input_len(db, &minputs[lk]));
            assert(y < m.len);
            assert(m.len < NULL_ID) by {
                assert(input_wf(db, &minputs[lk]));
            }
            assert(u[lk] != NULL_ID);
            assert(slot_row(db, &minputs[lk], u[lk]) == mrel_rows(&m)[y]);
            assert(mrel_rows(&m)[y] == mrel_row(&m, y));
            assert(t[lk] == ids[y]);
            assert((ids[y] as int) < db.tables[lt].len());
            assert(db.tables[lt].len() < NULL_ID) by {
                assert(input_wf(db, &inputs[lk]));
            }
            assert(slot_row(db, &inputs[lk], t[lk]) == db.tables[lt][ids[y] as int]);
        }
    }
}


/// The tuple list mapped back: column `lk` through `ids`, the others unchanged.
pub open spec fn rs_mapped(rs_b: &RowSet, rs_m: &RowSet, lk: int, ids: Seq<u32>) -> bool {
    &&& rs_b.n == rs_m.n
    &&& rs_b.ids@.len() == rs_m.ids@.len()
    &&& 0 <= lk < rs_m.ids@.len()
    &&& forall|k: int| 0 <= k < rs_m.ids@.len() && k != lk ==> #[trigger] rs_b.ids@[k] == rs_m.ids@[k]
    &&& rs_b.ids@[lk]@.len() == rs_m.n
    &&& forall|r: int| 0 <= r < rs_m.n ==> (#[trigger] rs_m.ids@[lk]@[r] as int) < ids.len()
            && rs_b.ids@[lk]@[r] == ids[rs_m.ids@[lk]@[r] as int]
}

proof fn lemma_key_at<'a, 'b>(db: Database, env: &Env<'a, 'b>, t: Seq<u32>, ip: int, lk: int, lc: int, lt: int)
    requires
        env_ok(env, db),
        full_tuple(db, env.inputs@, t),
        0 <= ip < env.posmap@.len(),
        env.posmap@[ip].0 as int == lk,
        env.posmap@[ip].1 as int == lc,
        0 <= lt < 0x1_0000_0000,
        env.inputs@[lk] == Input::<'a>::Base(lt as usize),
    ensures
        env_row(db, env, t)[env.ctx@.len() + ip] == db.tables[lt][t[lk] as int][lc],
        (t[lk] as int) < db.tables[lt].len(),
{
    let inputs = env.inputs@;
    assert(posmap_ok(env.posmap@, inputs));
    assert(tables_ok(env.tabs, db));
    assert(tuple_ok(db, inputs, t));
    lemma_tuple_row_k(db, inputs, t, inputs.len());
    let pr = env.posmap@[ip];
    assert(ip == prefix_width(inputs, pr.0 as nat) + pr.1);
    assert(lc < input_width(&inputs[lk]));
    assert(ip == prefix_width(inputs, lk as nat) + lc);
    assert(tuple_row_k(db, inputs, t, inputs.len())[prefix_width(inputs, lk as nat) + lc]
        == slot_row(db, &inputs[lk], t[lk])[lc]);
    assert(t[lk] < input_len(db, &inputs[lk]));
    assert(input_wf(db, &inputs[lk]));
    assert(svals_view(env.ctx@).len() == env.ctx@.len());
}

proof fn lemma_dom_exact<'a, 'b>(db: Database, benv: &Env<'a, 'b>, menv: &Env<'a, 'b>, lk: int, lt: int, lc: int, ip: int,
    ids: Seq<u32>, d: Seq<i64>, rv: Seq<Pred>, rs_m: &RowSet, rs_b: &RowSet, bcls: Seq<VClass>)
    requires
        env_ok(benv, db),
        env_ok(menv, db),
        menv.ctx@ == benv.ctx@,
        swap_ok(db, benv.inputs@, menv.inputs@, lk, lt, ids),
        0 <= ip < benv.posmap@.len(),
        benv.posmap@[ip].0 as int == lk,
        benv.posmap@[ip].1 as int == lc,
        dom_rows(db.tables[lt], lc, d, ids),
        d.len() >= 1,
        rowset_wf(db, menv.inputs@, rs_m),
        block_exact(db, menv, rv, rs_m),
        rs_mapped(rs_b, rs_m, lk, ids),
        forall|tup: Seq<u32>| full_tuple(db, benv.inputs@, tup) ==> #[trigger] row_in(env_row(db, benv, tup), bcls),
        benv.ctx@.len() + ip < bcls.len(),
        bcls[benv.ctx@.len() + ip].kind is Int,
    ensures
        rowset_wf(db, benv.inputs@, rs_b),
        block_exact(db, benv, rv.push(dom_pred((benv.ctx@.len() + ip) as nat, d)), rs_b),
        forall|j: int, tup: Seq<u32>| j == rv.len() && full_tuple(db, benv.inputs@, tup) ==>
            #[trigger] eval_pred(db, env_row(db, benv, tup), rv.push(dom_pred((benv.ctx@.len() + ip) as nat, d))[j]) is Ok,
{
    let inputs = benv.inputs@;
    let minputs = menv.inputs@;
    let pos = (benv.ctx@.len() + ip) as nat;
    let pd = dom_pred(pos, d);
    let rv2 = rv.push(pd);
    let rows = db.tables[lt];
    assert(inputs_wf(db, inputs));
    assert(inputs_wf(db, minputs));
    // Rows of full base tuples: the key is an integer or NULL; the key condition is total, and true exactly for keys in d.
    assert forall|t: Seq<u32>| full_tuple(db, inputs, t) implies
        #[trigger] eval_pred(db, env_row(db, benv, t), pd) is Ok
        && (eval_pred(db, env_row(db, benv, t), pd) == Ok::<Truth, SqlError>(Truth::True)
            ==> rows[t[lk] as int][lc] is Int && dom_has(d, rows[t[lk] as int][lc]->Int_0)) by {
        let row = env_row(db, benv, t);
        assert(row_in(row, bcls));
        lemma_key_at(db, benv, t, ip, lk, lc, lt);
        assert(in_class(row[pos as int], bcls[pos as int]));
        assert(row[pos as int] is Int || row[pos as int] is Null);
        lemma_dom_pred(db, row, pos, d);
    }
    // A tuple of the restricted inputs and its mapped tuple have the same environment row.
    assert forall|u: Seq<u32>| full_tuple(db, minputs, u) implies
        full_tuple(db, inputs, map_tup(u, lk, ids)) && #[trigger] env_row(db, menv, u) == env_row(db, benv, map_tup(u, lk, ids)) by {
        lemma_map_row(db, inputs, minputs, lk, lt, ids, u, inputs.len());
    }
    assert forall|r: int| 0 <= r < rs_b.n implies #[trigger] src_tuple(rs_b, r) == map_tup(src_tuple(rs_m, r), lk, ids) by {
        assert(src_tuple(rs_b, r) =~= map_tup(src_tuple(rs_m, r), lk, ids));
    }
    assert forall|r: int| 0 <= r < rs_b.n implies full_tuple(db, inputs, #[trigger] src_tuple(rs_b, r))
        && all_true(db, benv, src_tuple(rs_b, r), rv2) by {
        let u = src_tuple(rs_m, r);
        assert(full_tuple(db, minputs, u));
        assert(all_true(db, menv, u, rv));
        let t = map_tup(u, lk, ids);
        assert(env_row(db, menv, u) == env_row(db, benv, t));
        assert(src_tuple(rs_b, r) == t);
        // the key of the mapped row is in d
        lemma_key_at(db, benv, t, ip, lk, lc, lt);
        let m = minputs[lk]->Mat_0;
        assert(u[lk] < input_len(db, &minputs[lk]));
        assert(t[lk] == ids[u[lk] as int]);
        let row = env_row(db, benv, t);
        assert(row_in(row, bcls));
        assert(row[pos as int] == rows[ids[u[lk] as int] as int][lc]);
        assert(rows[ids[u[lk] as int] as int][lc] is Int && dom_has(d, rows[ids[u[lk] as int] as int][lc]->Int_0));
        lemma_dom_pred(db, row, pos, d);
        assert forall|j: int| 0 <= j < rv2.len() implies #[trigger] conj_true(db, benv, t, rv2[j]) by {
            if j < rv.len() {
                assert(rv2[j] == rv[j]);
                assert(conj_true(db, menv, u, rv[j]));
            } else {
                assert(rv2[j] == pd);
            }
        }
    }
    assert forall|r1: int, r2: int| 0 <= r1 < rs_b.n && 0 <= r2 < rs_b.n && r1 != r2 implies
        #[trigger] src_tuple(rs_b, r1) != #[trigger] src_tuple(rs_b, r2) by {
        let u1 = src_tuple(rs_m, r1);
        let u2 = src_tuple(rs_m, r2);
        assert(u1 != u2);
        if map_tup(u1, lk, ids) == map_tup(u2, lk, ids) {
            assert(full_tuple(db, minputs, u1));
            assert(full_tuple(db, minputs, u2));
            assert(u1.len() == u2.len());
            assert forall|k: int| 0 <= k < u1.len() implies u1[k] == u2[k] by {
                if k != lk {
                    assert(map_tup(u1, lk, ids)[k] == u1[k]);
                    assert(map_tup(u2, lk, ids)[k] == u2[k]);
                } else {
                    let a = u1[lk] as int;
                    let b = u2[lk] as int;
                    assert(u1[lk] < input_len(db, &minputs[lk]));
                    assert(u2[lk] < input_len(db, &minputs[lk]));
                    assert(map_tup(u1, lk, ids)[lk] == ids[a]);
                    assert(map_tup(u2, lk, ids)[lk] == ids[b]);
                    assert(ids[a] == ids[b]);
                    if a < b { assert(ids[a] < ids[b]); }
                    if b < a { assert(ids[b] < ids[a]); }
                }
            }
            assert(u1 =~= u2);
        }
    }
    assert forall|t: Seq<u32>| full_tuple(db, inputs, t) && #[trigger] all_true(db, benv, t, rv2) implies
        exists|r: int| 0 <= r < rs_b.n && #[trigger] src_tuple(rs_b, r) == t by {
        assert(conj_true(db, benv, t, rv2[rv.len() as int]));
        assert(rv2[rv.len() as int] == pd);
        assert(rows[t[lk] as int][lc] is Int && dom_has(d, rows[t[lk] as int][lc]->Int_0));
        lemma_key_at(db, benv, t, ip, lk, lc, lt);
        let y = choose|y: int| 0 <= y < ids.len() && ids[y] as int == t[lk] as int;
        let u = t.update(lk, y as u32);
        let m = minputs[lk]->Mat_0;
        assert(full_tuple(db, minputs, u)) by {
            assert forall|k: int| 0 <= k < minputs.len() implies #[trigger] u[k] < input_len(db, &minputs[k]) by {
                if k != lk {
                    assert(minputs[k] == inputs[k]);
                    assert(u[k] == t[k]);
                }
            }
        }
        assert(map_tup(u, lk, ids) =~= t);
        assert(env_row(db, menv, u) == env_row(db, benv, t));
        assert forall|j: int| 0 <= j < rv.len() implies #[trigger] conj_true(db, menv, u, rv[j]) by {
            assert(rv2[j] == rv[j]);
            assert(conj_true(db, benv, t, rv2[j]));
        }
        assert(all_true(db, menv, u, rv));
        let r = choose|r: int| 0 <= r < rs_m.n && #[trigger] src_tuple(rs_m, r) == u;
        assert(src_tuple(rs_b, r) == map_tup(u, lk, ids));
    }
    assert forall|k: int| 0 <= k < inputs.len() implies (#[trigger] rs_b.ids@[k])@.len() == rs_b.n by {
        if k != lk { assert(rs_b.ids@[k] == rs_m.ids@[k]); }
    }
    assert forall|r: int| 0 <= r < rs_b.n implies tuple_ok(db, inputs, #[trigger] src_tuple(rs_b, r)) by {
        assert(full_tuple(db, inputs, src_tuple(rs_b, r)));
    }
    assert forall|j: int, tup: Seq<u32>| j == rv.len() && full_tuple(db, inputs, tup) implies
        #[trigger] eval_pred(db, env_row(db, benv, tup), rv2[j]) is Ok by {
        assert(rv2[j] == pd);
    }
}

/// Plans that evaluate every conjunct itself.
fn plain_subs<'a, 'b>(n: usize, Ghost(env): Ghost<&Env<'a, 'b>>, Ghost(db): Ghost<Database>, Ghost(conjs): Ghost<Seq<&'a EPred>>)
    -> (s: Subs<'a>)
    requires n == conjs.len(),
    ensures subs_ok(db, env, conjs, &s),
{
    let mut entries: Vec<SubEntry<'a>> = Vec::with_capacity(n);
    let mut j: usize = 0;
    while j < n
        invariant
            j <= n,
            entries@.len() == j,
            forall|x: int| 0 <= x < j ==> (#[trigger] entries@[x]) is Plain,
        decreases n - j,
    {
        entries.push(SubEntry::Plain);
        j = j + 1;
    }
    let s = Subs { entries };
    proof {
        assert forall|x: int| 0 <= x < conjs.len() implies sub_entry_ok(db, env, view_pred(*conjs[x]), #[trigger] s.entries@[x]) by {
            assert(s.entries@[x] is Plain);
        }
        assert forall|x: int| 0 <= x < conjs.len() implies entry_total(db, env, view_pred(*conjs[x]), #[trigger] s.entries@[x]) by {
            assert(s.entries@[x] is Plain);
        }
    }
    s
}

/// The inner block `tree` under `rest` and the key condition `dom_pred(ctx.len() + ip, d)` (`ip`: the key's position
/// in the block's row), evaluated over the rows of the key's base input whose key is in `d` (`None`: a leaf that is
/// not a base table, no key index on the key column, too many rows, or a block that does not evaluate).
pub fn eval_block_dom<'a>(fuel: u64, tree: &'a EQuery, rest: &Vec<&'a EPred>, ctx: &Vec<SVal<'a>>, tabs: &Tables,
    ip: usize, d: &Vec<i64>, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>) -> (r: Option<Src<'a>>)
    requires
        1 <= workers <= MAX_WORKERS,
        tables_ok(tabs, db),
        svals_ok(ctx@),
        fuel > 0,
        d@.len() >= 1,
        forall|k: int| 0 <= k < rest@.len() ==> !(#[trigger] conj_views(rest@)[k] is And),
    ensures
        r matches Some(s) ==> src_ok(db, tabs, ctx@, &s,
            block_query(view_query(*tree), conj_views(rest@).push(dom_pred((ctx@.len() + ip) as nat, d@)))),
    decreases fuel, 0nat,
{
    let mut leaves: Vec<&'a EQuery> = Vec::new();
    collect_leaves(tree, &mut leaves);
    proof {
        assert(qviews(Seq::<&'a EQuery>::empty()) =~= Seq::<Query>::empty());
        assert(qviews(leaves@) =~= prod_leaves(view_query(*tree)));
    }
    let nl = leaves.len();
    if nl == 0 {
        return None;
    }
    let mut inputs: Vec<Input<'a>> = Vec::new();
    let mut k: usize = 0;
    while k < nl
        invariant
            tables_ok(tabs, db),
            nl == leaves@.len(),
            k <= nl,
            inputs@.len() == k,
            inputs_wf(db, inputs@),
            forall|j: int| 0 <= j < k ==> (#[trigger] inputs@[j]) is Base
                && leaf_ok(db, svals_view(ctx@), view_query(*leaves@[j]), &inputs@[j]),
        decreases nl - k,
    {
        let t = match leaves[k] {
            EQuery::Table(t) => *t,
            _ => { return None; },
        };
        if t >= TABLE_COUNT || tabs.rows[t] >= NULL_ID as usize {
            return None;
        }
        proof {
            assert(table_ok(tabs, db, t as int));
            assert(view_query(*leaves@[k as int]) == Query::Table(t as nat));
        }
        let ghost before = inputs@;
        inputs.push(Input::Base(t));
        proof {
            assert forall|j: int| 0 <= j < k + 1 implies (#[trigger] inputs@[j]) is Base
                && leaf_ok(db, svals_view(ctx@), view_query(*leaves@[j]), &inputs@[j]) by {
                if j < k { assert(inputs@[j] == before[j]); }
            }
            assert forall|j: int| 0 <= j < inputs@.len() implies input_wf(db, #[trigger] &inputs@[j]) by {
                if j < k { assert(inputs@[j] == before[j]); }
            }
        }
        k = k + 1;
    }
    let posmap = make_posmap(&inputs, tabs, Ghost(db));
    if ip >= posmap.len() {
        return None;
    }
    let (lk, lc) = posmap[ip];
    proof { assert(posmap_ok(posmap@, inputs@)); }
    let lt = match &inputs[lk] {
        Input::Base(t) => *t,
        Input::Mat(_) => { return None; },
    };
    proof {
        assert(input_wf(db, &inputs@[lk as int]));
        assert(table_ok(tabs, db, lt as int));
    }
    let kx = match tabs.ix[lt][lc] {
        Some(kx) => kx,
        None => { return None; },
    };
    proof { assert(kix_ok(kx, db.tables[lt as int], lc as int)); }
    let n = tabs.rows[lt];
    let ids = match dom_ids(&kx, d, n / DOM_DIV, Ghost(db.tables[lt as int]), Ghost(lc as int)) {
        Some(v) => v,
        None => { return None; },
    };
    let ida = Arc::new(ids);
    let m = match mat_rows_par(tabs, lt, &ida, workers, dispatch, Ghost(db)) {
        Some(m) => m,
        None => mat_rows(tabs, lt, &*ida, Ghost(db)),
    };
    let ids: &Vec<u32> = &*ida;
    let ghost m0 = m;
    // The restricted inputs: input `lk` replaced by its rows of keys in `d`.
    let mut minputs: Vec<Input<'a>> = Vec::new();
    let mut mo: Option<MRel<'a>> = Some(m);
    let mut k: usize = 0;
    while k < nl
        invariant
            nl == inputs@.len(),
            lk < nl,
            k <= nl,
            minputs@.len() == k,
            forall|j: int| 0 <= j < k && j != lk ==> #[trigger] minputs@[j] == inputs@[j],
            k <= lk ==> mo == Some(m0),
            k > lk ==> minputs@[lk as int] == Input::<'a>::Mat(m0),
        decreases nl - k,
    {
        let ghost before = minputs@;
        if k == lk {
            let mm = match mo.take() {
                Some(mm) => mm,
                None => { return None; },
            };
            minputs.push(Input::Mat(mm));
        } else {
            match &inputs[k] {
                Input::Base(t) => { minputs.push(Input::Base(*t)); },
                Input::Mat(_) => { return None; },
            }
        }
        proof {
            assert forall|j: int| 0 <= j < k + 1 && j != lk implies #[trigger] minputs@[j] == inputs@[j] by {
                if j < k { assert(minputs@[j] == before[j]); }
            }
            if k > lk { assert(minputs@[lk as int] == before[lk as int]); }
        }
        k = k + 1;
    }
    let ghost lv = qviews(leaves@);
    proof {
        assert(swap_ok(db, inputs@, minputs@, lk as int, lt as int, ids@));
        assert forall|j: int| 0 <= j < minputs@.len() implies input_wf(db, #[trigger] &minputs@[j]) by {
            if j != lk { assert(minputs@[j] == inputs@[j]); assert(input_wf(db, &inputs@[j])); }
        }
    }
    let mposmap = make_posmap(&minputs, tabs, Ghost(db));
    let menv = Env { ctx, tabs, inputs: &minputs, posmap: &mposmap };
    // the base inputs' classes hold on the restricted inputs too (their rows are base rows): no pass over the copy
    let benv = Env { ctx, tabs, inputs: &inputs, posmap: &posmap };
    let bcls = match env_classes(&benv, Ghost(db)) {
        Some(c) => c,
        None => { return None; },
    };
    proof {
        assert forall|u: Seq<u32>| full_tuple(db, menv.inputs@, u) implies #[trigger] row_in(env_row(db, &menv, u), bcls@) by {
            lemma_map_row(db, inputs@, minputs@, lk as int, lt as int, ids@, u, inputs@.len());
            let t2 = map_tup(u, lk as int, ids@);
            assert(full_tuple(db, benv.inputs@, t2));
            assert(env_row(db, &menv, u) == env_row(db, &benv, t2));
        }
    }
    let subs = crate::agent::subqueries::subquery_plans::plan_subs(fuel - 1, &menv, workers, dispatch, rest, &bcls, Ghost(db));
    if !check_total(&menv, rest, &subs, &bcls, Ghost(db)) {
        return None;
    }
    let rs_m = match eval_block(&menv, rest, &subs, workers, dispatch, Ghost(db)) {
        Some(rs) => rs,
        None => { return None; },
    };
    let plain = plain_subs(rest.len(), Ghost(&benv), Ghost(db), Ghost(rest@));
    if !check_total(&benv, rest, &plain, &bcls, Ghost(db)) {
        return None;
    }
    if ctx.len() > bcls.len() || ip >= bcls.len() - ctx.len() {
        return None;
    }
    let pos = ctx.len() + ip;
    let kint = match bcls[pos].kind {
        VKind::Int { .. } => true,
        _ => false,
    };
    if !kint {
        return None;
    }
    // The tuples mapped back to the base input's rows.
    let ghost rs_m0 = rs_m;
    let RowSet { n: rn, ids: rids } = rs_m;
    let mut rids = rids;
    let ni = ids.len();
    let mut lcol: Vec<u32> = Vec::with_capacity(rn);
    let mut r: usize = 0;
    while r < rn
        invariant
            rs_m0.n == rn,
            rids@ == rs_m0.ids@,
            rids@.len() == nl,
            lk < nl,
            rids@[lk as int]@.len() == rn,
            ni == ids@.len(),
            r <= rn,
            lcol@.len() == r,
            forall|r2: int| 0 <= r2 < r ==> (#[trigger] rids@[lk as int]@[r2] as int) < ni
                && lcol@[r2] == ids@[rids@[lk as int]@[r2] as int],
        decreases rn - r,
    {
        let v = rids[lk][r];
        if v as usize >= ni {
            return None;
        }
        lcol.push(ids[v as usize]);
        r = r + 1;
    }
    rids.set(lk, lcol);
    let rs = RowSet { n: rn, ids: rids };
    proof {
        assert(rs_mapped(&rs, &rs_m0, lk as int, ids@)) by {
            assert forall|k2: int| 0 <= k2 < rs_m0.ids@.len() && k2 != lk implies #[trigger] rs.ids@[k2] == rs_m0.ids@[k2] by {}
        }
        assert(rowset_wf(db, minputs@, &rs_m0));
        let rv = conj_views(rest@);
        let pd = dom_pred(pos as nat, d@);
        let rv2 = rv.push(pd);
        lemma_dom_exact(db, &benv, &menv, lk as int, lt as int, lc as int, ip as int, ids@, d@, rv, &rs_m0, &rs, bcls@);
        let tv = view_query(*tree);
        lemma_dom_not_and(pos as nat, d@);
        assert forall|x: int| 0 <= x < rv2.len() implies !(#[trigger] rv2[x] is And) by {
            if x < rv.len() { assert(rv2[x] == rv[x]); } else { assert(rv2[x] == pd); }
        }
        lemma_and_all_right(rv2);
        let q2 = block_query(tv, rv2);
        assert(q2 == Query::Filter { pred: and_all_right(rv2), input: Box::new(tv) });
        assert(conjs_total(db, &benv, rv2)) by {
            assert forall|j: int, tup: Seq<u32>| 0 <= j < rv2.len() && full_tuple(db, benv.inputs@, tup) implies
                #[trigger] eval_pred(db, env_row(db, &benv, tup), rv2[j]) is Ok by {
                if j < rv.len() {
                    assert(rv2[j] == rv[j]);
                    assert(conjs_total(db, &benv, conj_views(rest@)));
                }
            }
        }
        assert(lv == prod_leaves(tv));
        assert forall|k2: int| 0 <= k2 < inputs@.len() implies leaf_ok(db, svals_view(ctx@), #[trigger] prod_leaves(block_tree(q2))[k2], &inputs@[k2]) by {
            assert(block_tree(q2) == tv);
            assert(lv[k2] == view_query(*leaves@[k2]));
        }
        assert(block_query_ok(db, svals_view(ctx@), q2, inputs@, rv2));
        assert(block_leaves_ok(db, svals_view(ctx@), q2, inputs@));
        lemma_block_bag(db, &benv, q2, rv2, &rs);
    }
    Some(Src { inputs, posmap, rs })
}

} // verus!
