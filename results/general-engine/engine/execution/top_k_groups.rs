//! ORDER BY .. LIMIT over the columns of a GROUP BY: the first groups of the order chosen before their key columns
//! are built.
//!
//! A statement `SELECT <columns of the groups> .. GROUP BY .. ORDER BY .. LIMIT l OFFSET f` over a FROM block keeps
//! `f + l` rows of possibly millions of groups. When the grouping keeps its merged groups without key columns
//! (`dense_group_by::GOut::Top`), only the ORDER BY columns are built for every group (a narrow relation `N`, key `i` reading
//! its column `i`), the top `f + l` groups are selected on `N` (`order_by_limit::select_top`), and the output columns are
//! built for those groups alone. The answer is the same as sorting the full rows `P` of the body: `N`'s rows hold
//! `P`'s rows at the key columns, so `keys_cmp` agrees on them (`lemma_cmp_narrow`), and the selection's sorted
//! front and remainder give an allowed answer (`engine_link::topk::lemma_topk_ok`).
use vstd::prelude::*;
use vstd::multiset::Multiset;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::spec::order::*;
use crate::spec::scalar::compare;
use crate::spec::typing::db_wf;
use crate::schema::schema_spec;
use crate::exec::ast::*;
use crate::exec::value::*;
use crate::link::query::view_rows;
use crate::bridge::order::{key_val, key_ok, keys_ok, lemma_keys_cmp_antisym, lemma_keys_cmp_trans, lemma_compare_range};
use crate::engine_link::bag::lemma_map_bag;
use crate::engine_link::topk::{lemma_body_keys_ok, lemma_topk_ok};
use crate::gendb_entry::{outcome_ok, supported, Answer};
use crate::gendb_entry::runtime::QueryError;
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS};
use crate::agent::values::sql_values::*;
use crate::agent::storage_access::base_tables::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::aggregation::dense::dense_group_by::{GOut, GTop, gtop_ok, gtop_row, gtop_rows, gtop_col, gtop_val, par_group_top_own, distinct_mixed};
use crate::agent::aggregation::hash::hash_group_top_k::{HTop, htop_ok, htop_row, htop_rows, htop_val, htop_col, lemma_htop_width};
use crate::agent::execution::order_by_limit::{
    icmp, total_on, idx_in, asorted, lo_of, hi_of, select_top, identity, finish, lemma_asorted_pair
};
use crate::agent::execution::query_evaluator::{
    eval_src, check_cols, col_exprs, col_of, project_cols, lemma_eval_cols, FUEL
};
use crate::agent::relations::sources::Src;
use crate::agent::expressions::projection::lemma_project_link;

verus! {

broadcast use vstd::seq_lib::group_to_multiset_ensures;

/// Most output rows (OFFSET + LIMIT) this path selects.
pub const TOP_MAX: u64 = 0x1000;

// ------------------------------------------------------------------------------------ the narrow relation

pub open spec fn nkey_of(k: OrderKey, i: int) -> OrderKey {
    OrderKey { col: i as nat, desc: k.desc, nulls_first: k.nulls_first }
}

pub open spec fn nkeys_ok(nk: Seq<OrderKey>, keys: Seq<OrderKey>) -> bool {
    &&& nk.len() == keys.len()
    &&& forall|i: int| 0 <= i < keys.len() ==> #[trigger] nk[i] == nkey_of(keys[i], i)
}

pub open spec fn narrow_ok<'a>(n: &MRel<'a>, keys: Seq<OrderKey>, p: Seq<Row>) -> bool {
    &&& mrel_wf(n)
    &&& n.len == p.len()
    &&& n.width == keys.len()
    &&& forall|i: int, o: int| 0 <= i < keys.len() && 0 <= o < p.len() ==>
        keys[i].col < p[o].len() && (#[trigger] n.cols@[i]@[o])@ == p[o][keys[i].col as int]
}

proof fn lemma_cmp_pointwise(nk: Seq<OrderKey>, keys: Seq<OrderKey>, ra: Row, rb: Row, pa: Row, pb: Row)
    requires
        nk.len() == keys.len(),
        forall|i: int| 0 <= i < keys.len() ==> #[trigger] key_cmp(nk[i], ra, rb) == key_cmp(keys[i], pa, pb),
    ensures
        keys_cmp(nk, ra, rb) == keys_cmp(keys, pa, pb),
    decreases keys.len(),
{
    if keys.len() > 0 {
        assert(key_cmp(nk[0], ra, rb) == key_cmp(keys[0], pa, pb));
        assert forall|i: int| 0 <= i < keys.drop_first().len() implies
            #[trigger] key_cmp(nk.drop_first()[i], ra, rb) == key_cmp(keys.drop_first()[i], pa, pb) by {
            assert(key_cmp(nk[i + 1], ra, rb) == key_cmp(keys[i + 1], pa, pb));
        }
        lemma_cmp_pointwise(nk.drop_first(), keys.drop_first(), ra, rb, pa, pb);
    }
}

proof fn lemma_cmp_narrow<'a>(n: &MRel<'a>, nk: Seq<OrderKey>, keys: Seq<OrderKey>, p: Seq<Row>, a: usize, b: usize)
    requires narrow_ok(n, keys, p), nkeys_ok(nk, keys), a < n.len, b < n.len,
    ensures icmp(n, nk, a, b) == keys_cmp(keys, p[a as int], p[b as int]),
{
    let ra = mrel_row(n, a as int);
    let rb = mrel_row(n, b as int);
    assert forall|i: int| 0 <= i < keys.len() implies #[trigger] key_cmp(nk[i], ra, rb) == key_cmp(keys[i], p[a as int], p[b as int]) by {
        assert(nk[i] == nkey_of(keys[i], i));
        assert(ra[i] == n.cols@[i]@[a as int]@);
        assert(rb[i] == n.cols@[i]@[b as int]@);
        assert(n.cols@[i]@[a as int]@ == p[a as int][keys[i].col as int]);
        assert(n.cols@[i]@[b as int]@ == p[b as int][keys[i].col as int]);
    }
    lemma_cmp_pointwise(nk, keys, ra, rb, p[a as int], p[b as int]);
}

proof fn lemma_narrow_total<'a>(db: Database, oq: OrderedQuery, p: Seq<Row>, n: &MRel<'a>, nk: Seq<OrderKey>)
    requires
        db.schema == schema_spec(),
        db_wf(db),
        crate::spec::typing::wf_ordered(schema_spec(), oq),
        bag_ok(db, Seq::empty(), oq.body, p),
        narrow_ok(n, oq.keys, p),
        nkeys_ok(nk, oq.keys),
    ensures total_on(n, nk),
{
    reveal(total_on);
    let keys = oq.keys;
    let fams = lemma_body_keys_ok(db, oq);
    let body = denote_body(db, oq)->Ok_0;
    assert forall|a: usize| a < n.len implies keys_ok(nk, fams, #[trigger] mrel_row(n, a as int)) by {
        let j = crate::engine_link::bag::lemma_bag_contains(body, p, a as int);
        assert(keys_ok(keys, fams, body[j]));
        assert(body[j] == p[a as int]);
        let ra = mrel_row(n, a as int);
        assert forall|i: int| 0 <= i < nk.len() implies #[trigger] key_ok(nk[i], fams[i], ra) by {
            assert(key_ok(keys[i], fams[i], p[a as int]));
            assert(nk[i] == nkey_of(keys[i], i));
            assert(ra[i] == n.cols@[i]@[a as int]@);
            assert(key_val(nk[i], ra) == key_val(keys[i], p[a as int]));
        }
    }
    assert forall|a: usize, b: usize| a < n.len && b < n.len implies #[trigger] icmp(n, nk, a, b) == -icmp(n, nk, b, a) by {
        lemma_keys_cmp_antisym(nk, fams, mrel_row(n, a as int), mrel_row(n, b as int));
    }
    assert forall|a: usize, b: usize, c: usize|
        #![trigger icmp(n, nk, a, b), icmp(n, nk, b, c)]
        a < n.len && b < n.len && c < n.len && icmp(n, nk, a, b) <= 0 && icmp(n, nk, b, c) <= 0
        implies icmp(n, nk, a, c) <= 0 by {
        lemma_keys_cmp_trans(nk, fams, mrel_row(n, a as int), mrel_row(n, b as int), mrel_row(n, c as int));
    }
}

pub open spec fn ixp(p: Seq<Row>, v: Seq<usize>) -> Seq<Row> {
    v.map_values(|i: usize| p[i as int])
}

proof fn lemma_top_answer<'a>(db: Database, oq: OrderedQuery, p: Seq<Row>, n: &MRel<'a>, nk: Seq<OrderKey>, v: Seq<usize>)
    requires
        db.schema == schema_spec(),
        db_wf(db),
        crate::spec::typing::wf_ordered(schema_spec(), oq),
        bag_ok(db, Seq::empty(), oq.body, p),
        narrow_ok(n, oq.keys, p),
        nkeys_ok(nk, oq.keys),
        total_on(n, nk),
        v.len() == n.len, idx_in(v, n.len as int),
        v.to_multiset() == Seq::new(n.len as nat, |x: int| x as usize).to_multiset(),
        0 <= hi_of(oq, n.len as nat) < n.len,
        asorted(n, nk, v.subrange(0, hi_of(oq, n.len as nat))),
        forall|i: int, j: int| #![trigger v[i], v[j]] 0 <= i < hi_of(oq, n.len as nat) <= j < n.len
            ==> icmp(n, nk, v[i], v[j]) <= 0,
    ensures
        ordered_ok(db, oq, Ok::<Relation, SqlError>(ixp(p, v).subrange(lo_of(oq, n.len as nat), hi_of(oq, n.len as nat)))),
{
    let len = n.len as int;
    let k = hi_of(oq, len as nat);
    let keys = oq.keys;
    let q = ixp(p, v);
    let f = v.subrange(0, k);
    let t = ixp(p, f);
    let rest = ixp(p, v.subrange(k, len));
    assert(t + rest =~= q);
    // a permutation of the indices gives the rows as a bag
    let id = Seq::new(len as nat, |x: int| x as usize);
    let fm = |i: usize| p[i as int];
    lemma_map_bag(v, id, fm);
    assert(id.map_values(fm) =~= p);
    assert(idx_in(f, len)) by {
        assert forall|i: int| #![trigger f[i]] 0 <= i < f.len() implies (f[i] as int) < len by {
            assert(f[i] == v[i]);
        }
    }
    assert(sorted_by(keys, t)) by {
        assert forall|i: int, j: int| 0 <= i < j < t.len() implies keys_cmp(keys, #[trigger] t[i], #[trigger] t[j]) <= 0 by {
            lemma_asorted_pair(n, nk, f, i, j);
            lemma_cmp_narrow(n, nk, keys, p, f[i], f[j]);
        }
    }
    assert forall|i: int, j: int| 0 <= i < t.len() && 0 <= j < rest.len()
        implies keys_cmp(keys, #[trigger] t[i], #[trigger] rest[j]) <= 0 by {
        assert(t[i] == p[v[i] as int]);
        assert(rest[j] == p[v[k + j] as int]);
        assert(icmp(n, nk, v[i], v[k + j]) <= 0);
        lemma_cmp_narrow(n, nk, keys, p, v[i], v[k + j]);
    }
    let fams = lemma_body_keys_ok(db, oq);
    lemma_topk_ok(db, oq, Ok::<Relation, SqlError>(p), t, rest, fams);
    assert(slice_rows(t, oq.offset, oq.limit) =~= q.subrange(lo_of(oq, len as nat), k));
}

// ------------------------------------------------------------------------------------ building

fn narrow_keys(keys: &Vec<EOrderKey>) -> (nk: Vec<EOrderKey>)
    ensures nkeys_ok(view_order_keys(nk@), view_order_keys(keys@)),
{
    let n = keys.len();
    let mut nk: Vec<EOrderKey> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            n == keys@.len(), i <= n, nk@.len() == i,
            forall|j: int| 0 <= j < i ==> view_order_key(#[trigger] nk@[j]) == nkey_of(view_order_key(keys@[j]), j),
        decreases n - i,
    {
        let k = &keys[i];
        nk.push(EOrderKey { col: i, desc: k.desc, nulls_first: k.nulls_first });
        i = i + 1;
    }
    proof {
        let a = view_order_keys(nk@);
        let b = view_order_keys(keys@);
        assert forall|j: int| 0 <= j < b.len() implies #[trigger] a[j] == nkey_of(b[j], j) by {
            assert(a[j] == view_order_key(nk@[j]));
            assert(b[j] == view_order_key(keys@[j]));
        }
    }
    nk
}

pub open spec fn prow(es: Seq<EExpr>, gr: Row) -> Row {
    Seq::new(es.len(), |c: int| gr[col_of(es, 0, c)])
}

// ------------------------------------------------------------------------------------ the groups

/// The groups of a GROUP BY with their key columns not built: merged dense groups (`dense_group_by::GTop`) or the
/// hash-partitioned groups of a COUNT(DISTINCT) beside other aggregates (`hash_group_top_k::HTop`).
pub enum Grp<'a> {
    T(GTop<'a>),
    H(HTop),
}

pub open spec fn grp_len<'a>(g: &Grp<'a>) -> int {
    match g {
        Grp::T(t) => t.pos@.len() as int,
        Grp::H(h) => h.pos@.len() as int,
    }
}

pub open spec fn grp_row<'a>(db: Database, g: &Grp<'a>, o: int) -> Row {
    match g {
        Grp::T(t) => gtop_row(db, t, o),
        Grp::H(h) => htop_row(h, o),
    }
}

pub open spec fn grp_rows<'a>(db: Database, g: &Grp<'a>) -> Seq<Row> {
    Seq::new(grp_len(g) as nat, |o: int| grp_row(db, g, o))
}

pub open spec fn grp_ok<'a, 'b>(db: Database, env: &Env<'a, 'b>, kv: Seq<Expr>, av: Seq<Agg>, g: &Grp<'a>) -> bool {
    match g {
        Grp::T(t) => gtop_ok(db, env, kv, av, t),
        Grp::H(h) => htop_ok(h, kv.len() as int, av.len() as int),
    }
}

proof fn lemma_grp_facts<'a, 'b>(db: Database, env: &Env<'a, 'b>, kv: Seq<Expr>, av: Seq<Agg>, g: &Grp<'a>)
    requires grp_ok(db, env, kv, av, g),
    ensures
        0 <= grp_len(g) < 0x4000_0000,
        forall|o: int| 0 <= o < grp_len(g) ==> (#[trigger] grp_row(db, g, o)).len() == kv.len() + av.len(),
{
    match g {
        Grp::T(t) => {
            assert forall|o: int| 0 <= o < grp_len(g) implies (#[trigger] grp_row(db, g, o)).len() == kv.len() + av.len() by {
                assert(grp_row(db, g, o) == gtop_row(db, t, o));
                assert(gtop_row(db, t, o).len() == kv.len() + av.len());
            }
        },
        Grp::H(h) => {
            assert forall|o: int| 0 <= o < grp_len(g) implies (#[trigger] grp_row(db, g, o)).len() == kv.len() + av.len() by {
                lemma_htop_width(h, kv.len() as int, av.len() as int, o);
            }
        },
    }
}

fn grp_n<'a>(g: &Grp<'a>) -> (r: usize)
    ensures r as int == grp_len(g),
{
    match g {
        Grp::T(t) => t.pos.len(),
        Grp::H(h) => h.pos.len(),
    }
}

/// Column `c` of entry `o`'s output row (`None`: a value outside the representation).
fn grp_val<'a, 'b>(env: &Env<'a, 'b>, g: &Grp<'a>, c: usize, o: usize, Ghost(db): Ghost<Database>,
    Ghost(kv): Ghost<Seq<Expr>>, Ghost(av): Ghost<Seq<Agg>>) -> (r: Option<SVal<'a>>)
    requires
        env_ok(env, db),
        grp_ok(db, env, kv, av, g),
        c < kv.len() + av.len(),
        o < grp_len(g),
    ensures
        r matches Some(v) ==> v@ == grp_row(db, g, o as int)[c as int] && sval_ok(v),
{
    match g {
        Grp::T(t) => gtop_val(env, t, c, o, Ghost(db), Ghost(kv), Ghost(av)),
        Grp::H(h) => match htop_val(h, c, o, Ghost(kv.len() as int), Ghost(av.len() as int)) {
            Some(v) => Some(v),
            None => None,
        },
    }
}

/// Column `c` of the groups' output rows at the entries `sel` (`None`: a value outside the representation).
fn grp_col<'a, 'b>(env: &Env<'a, 'b>, g: &Grp<'a>, c: usize, sel: &Vec<usize>, Ghost(db): Ghost<Database>,
    Ghost(kv): Ghost<Seq<Expr>>, Ghost(av): Ghost<Seq<Agg>>) -> (r: Option<Vec<SVal<'a>>>)
    requires
        env_ok(env, db),
        grp_ok(db, env, kv, av, g),
        c < kv.len() + av.len(),
        forall|t: int| 0 <= t < sel@.len() ==> (#[trigger] sel@[t] as int) < grp_len(g),
    ensures
        r matches Some(col) ==> col@.len() == sel@.len()
            && forall|t: int| 0 <= t < sel@.len() ==> (#[trigger] col@[t])@ == grp_row(db, g, sel@[t] as int)[c as int]
                && sval_ok(col@[t]),
{
    match g {
        Grp::T(t) => gtop_col(env, t, c, sel, Ghost(db), Ghost(kv), Ghost(av)),
        Grp::H(h) => match htop_col(h, c, sel, Ghost(kv.len() as int), Ghost(av.len() as int)) {
            Some(col) => Some(col),
            None => None,
        },
    }
}

pub open spec fn prows<'a>(db: Database, es: Seq<EExpr>, g: &Grp<'a>) -> Seq<Row> {
    Seq::new(grp_len(g) as nat, |o: int| prow(es, grp_row(db, g, o)))
}

fn sel_cols<'a, 'b>(env: &Env<'a, 'b>, g: &Grp<'a>, es: &Vec<EExpr>, sel: &Vec<usize>, Ghost(db): Ghost<Database>,
    Ghost(kv): Ghost<Seq<Expr>>, Ghost(av): Ghost<Seq<Agg>>) -> (r: Option<Vec<Vec<SVal<'a>>>>)
    requires
        env_ok(env, db),
        grp_ok(db, env, kv, av, g),
        col_exprs(es@, 0, (kv.len() + av.len()) as nat),
        forall|t: int| 0 <= t < sel@.len() ==> (#[trigger] sel@[t] as int) < grp_len(g),
    ensures
        r matches Some(cols) ==> cols@.len() == es@.len()
            && (forall|c: int| 0 <= c < es@.len() ==> (#[trigger] cols@[c])@.len() == sel@.len())
            && forall|c: int, t: int| 0 <= c < es@.len() && 0 <= t < sel@.len() ==>
                (#[trigger] cols@[c]@[t])@ == grp_row(db, g, sel@[t] as int)[col_of(es@, 0, c)] && sval_ok(cols@[c]@[t]),
{
    proof {
        lemma_grp_facts(db, env, kv, av, g);
    }
    let ne = es.len();
    let mut cols: Vec<Vec<SVal<'a>>> = Vec::with_capacity(ne);
    let mut c: usize = 0;
    while c < ne
        invariant
            env_ok(env, db),
            grp_ok(db, env, kv, av, g),
            col_exprs(es@, 0, (kv.len() + av.len()) as nat),
            forall|t: int| 0 <= t < sel@.len() ==> (#[trigger] sel@[t] as int) < grp_len(g),
            ne == es@.len(), c <= ne, cols@.len() == c,
            forall|c2: int| 0 <= c2 < c ==> (#[trigger] cols@[c2])@.len() == sel@.len(),
            forall|c2: int, t: int| 0 <= c2 < c && 0 <= t < sel@.len() ==>
                (#[trigger] cols@[c2]@[t])@ == grp_row(db, g, sel@[t] as int)[col_of(es@, 0, c2)] && sval_ok(cols@[c2]@[t]),
        decreases ne - c,
    {
        let gc = match &es[c] { EExpr::Col(i) => *i, _ => 0 };
        proof {
            assert(es@[c as int] is Col);
            assert(gc as int == col_of(es@, 0, c as int));
        }
        let col = grp_col(env, g, gc, sel, Ghost(db), Ghost(kv), Ghost(av))?;
        let ghost c0 = cols@;
        cols.push(col);
        proof {
            assert forall|c2: int| 0 <= c2 < c + 1 implies (#[trigger] cols@[c2])@.len() == sel@.len() by {
                if c2 < c { assert(cols@[c2] == c0[c2]); }
            }
            assert forall|c2: int, t: int| 0 <= c2 < c + 1 && 0 <= t < sel@.len() implies
                (#[trigger] cols@[c2]@[t])@ == grp_row(db, g, sel@[t] as int)[col_of(es@, 0, c2)] && sval_ok(cols@[c2]@[t]) by {
                if c2 < c { assert(cols@[c2] == c0[c2]); }
            }
        }
        c = c + 1;
    }
    Some(cols)
}

proof fn lemma_prows_bag<'a, 'b>(db: Database, env: &Env<'a, 'b>, es: Seq<EExpr>, kv: Seq<Expr>, av: Seq<Agg>, input: Query, g: &Grp<'a>)
    requires
        col_exprs(es, 0, (kv.len() + av.len()) as nat),
        grp_ok(db, env, kv, av, g),
        bag_ok(db, Seq::empty(), Query::GroupBy { keys: kv, aggs: av, input: Box::new(input) }, grp_rows(db, g)),
    ensures
        bag_ok(db, Seq::empty(), Query::Project { exprs: view_exprs(es), input: Box::new(Query::GroupBy { keys: kv, aggs: av, input: Box::new(input) }) },
            prows(db, es, g)),
{
    let srows = grp_rows(db, g);
    lemma_grp_facts(db, env, kv, av, g);
    let outs = prows(db, es, g);
    let ctx = Seq::<Val>::empty();
    assert forall|i: int| 0 <= i < srows.len() implies eval_exprs(db, ctx + srows[i], view_exprs(es))
        == Ok::<Row, SqlError>(#[trigger] outs[i]) by {
        assert(srows[i] == grp_row(db, g, i));
        assert(srows[i].len() == kv.len() + av.len());
        lemma_eval_cols(db, ctx, srows[i], es, outs[i]);
    }
    lemma_project_link(db, ctx, Query::GroupBy { keys: kv, aggs: av, input: Box::new(input) }, srows, view_exprs(es), outs);
}

/// Rows of output values from the columns `cols` (`cols[c][t]`: column `c` of row `t`).
fn rows_of<'a>(cols: &Vec<Vec<SVal<'a>>>, m: usize) -> (out: Vec<Vec<EVal>>)
    requires forall|c: int| 0 <= c < cols@.len() ==> (#[trigger] cols@[c])@.len() == m,
    ensures
        out@.len() == m,
        forall|t: int| 0 <= t < m ==> view_row((#[trigger] out@[t])@) == Seq::new(cols@.len(), |c: int| cols@[c]@[t]@),
{
    let w = cols.len();
    let mut out: Vec<Vec<EVal>> = Vec::with_capacity(m);
    let mut t: usize = 0;
    while t < m
        invariant
            w == cols@.len(), t <= m, out@.len() == t,
            forall|c: int| 0 <= c < cols@.len() ==> (#[trigger] cols@[c])@.len() == m,
            forall|t2: int| 0 <= t2 < t ==> view_row((#[trigger] out@[t2])@) == Seq::new(cols@.len(), |c: int| cols@[c]@[t2]@),
        decreases m - t,
    {
        let mut r: Vec<EVal> = Vec::with_capacity(w);
        let mut c: usize = 0;
        while c < w
            invariant
                w == cols@.len(), t < m, c <= w, r@.len() == c,
                forall|c2: int| 0 <= c2 < cols@.len() ==> (#[trigger] cols@[c2])@.len() == m,
                forall|j: int| 0 <= j < c ==> (#[trigger] r@[j])@ == cols@[j]@[t as int]@,
            decreases w - c,
        {
            let col = &cols[c];
            proof { assert(col@.len() == m); }
            r.push(to_eval(col[t]));
            c = c + 1;
        }
        proof {
            assert(view_row(r@) =~= Seq::new(cols@.len(), |c: int| cols@[c]@[t as int]@));
        }
        out.push(r);
        t = t + 1;
    }
    out
}

// ------------------------------------------------------------------------------------ candidates by the first key

/// Most output rows (OFFSET + LIMIT) the candidate path selects (its threshold buffer is kept by insertion).
pub const CAND_MAX: usize = 0x100;

/// Sampling stride of `threshold` over many groups.
pub const THR_STRIDE: usize = 16;

/// `key_cmp` of key `k` on two values at its column.
pub open spec fn vcmp(k: OrderKey, a: Val, b: Val) -> int {
    if a is Null && b is Null {
        0
    } else if a is Null {
        if k.nulls_first { -1 } else { 1 }
    } else if b is Null {
        if k.nulls_first { 1 } else { -1 }
    } else {
        let c = match compare(a, b) { Some(c) => c, None => 0 };
        if k.desc { -c } else { c }
    }
}

fn vcmp_exec<'a>(k: &EOrderKey, x: SVal<'a>, y: SVal<'a>) -> (r: i8)
    ensures r as int == vcmp(view_order_key(*k), x@, y@),
{
    match (x, y) {
        (SVal::Null, SVal::Null) => 0,
        (SVal::Null, _) => if k.nulls_first { -1 } else { 1 },
        (_, SVal::Null) => if k.nulls_first { 1 } else { -1 },
        _ => {
            let c: i8 = match compare_sval(x, y) {
                Some(c) => {
                    proof { lemma_compare_range(x@, y@); }
                    c
                },
                None => 0,
            };
            if k.desc { -c } else { c }
        },
    }
}

/// A group whose value at column `gc` is about the `kk`-th first under key `k` (a buffer of the `kk` first values
/// seen, kept sorted by insertion). Any group is a correct threshold for `top_cands`; this one leaves about `kk`
/// candidates. Over many groups only every `THR_STRIDE`-th group is read (the `kk`-th first of the sample leaves
/// about `kk * THR_STRIDE` candidates, still few). `None`: a value that cannot be read.
fn threshold<'a, 'b>(env: &Env<'a, 'b>, g: &Grp<'a>, gc: usize, k: &EOrderKey, kk: usize, Ghost(db): Ghost<Database>,
    Ghost(kv): Ghost<Seq<Expr>>, Ghost(av): Ghost<Seq<Agg>>) -> (r: Option<usize>)
    requires
        env_ok(env, db),
        grp_ok(db, env, kv, av, g),
        gc < kv.len() + av.len(),
        1 <= kk,
    ensures
        r matches Some(o) ==> o < grp_len(g),
{
    proof {
        lemma_grp_facts(db, env, kv, av, g);
    }
    let n = grp_n(g);
    // sample stride: the sample keeps at least `4 * kk` groups
    let st: usize = if kk <= n / (4 * THR_STRIDE) { THR_STRIDE } else { 1 };
    let mut bi: Vec<usize> = Vec::with_capacity(kk);
    let mut bv: Vec<SVal<'a>> = Vec::with_capacity(kk);
    let mut o: usize = 0;
    while o < n
        invariant
            env_ok(env, db),
            grp_ok(db, env, kv, av, g),
            gc < kv.len() + av.len(),
            n == grp_len(g), 1 <= kk, o <= n, st >= 1,
            bi@.len() == bv@.len(), bi@.len() <= kk,
            forall|t: int| 0 <= t < bi@.len() ==> (#[trigger] bi@[t]) < n,
        decreases n - o,
    {
        let v = grp_val(env, g, gc, o, Ghost(db), Ghost(kv), Ghost(av))?;
        let len = bi.len();
        if len < kk || vcmp_exec(k, v, bv[len - 1]) < 0 {
            // the slot of the new value: the end, or the last one's when the buffer is full
            let mut t: usize = if len < kk {
                bi.push(o);
                bv.push(v);
                len
            } else {
                len - 1
            };
            while t > 0 && vcmp_exec(k, v, bv[t - 1]) < 0
                invariant
                    bi@.len() == bv@.len(), bi@.len() <= kk, t < bi@.len(), o < n,
                    forall|t2: int| 0 <= t2 < bi@.len() ==> (#[trigger] bi@[t2]) < n,
                decreases t,
            {
                let pi = bi[t - 1];
                let pv = bv[t - 1];
                bi.set(t, pi);
                bv.set(t, pv);
                t = t - 1;
            }
            bi.set(t, o);
            bv.set(t, v);
        }
        o = if st >= n - o { n } else { o + st };
    }
    if bi.len() == 0 {
        return None;
    }
    Some(bi[bi.len() - 1])
}

proof fn lemma_narrow_total_sub<'a>(db: Database, oq: OrderedQuery, p: Seq<Row>, cand: Seq<usize>, n: &MRel<'a>,
    nk: Seq<OrderKey>)
    requires
        db.schema == schema_spec(),
        db_wf(db),
        crate::spec::typing::wf_ordered(schema_spec(), oq),
        bag_ok(db, Seq::empty(), oq.body, p),
        idx_in(cand, p.len() as int),
        narrow_ok(n, oq.keys, ixp(p, cand)),
        nkeys_ok(nk, oq.keys),
    ensures total_on(n, nk),
{
    reveal(total_on);
    let keys = oq.keys;
    let pc = ixp(p, cand);
    let fams = lemma_body_keys_ok(db, oq);
    let body = denote_body(db, oq)->Ok_0;
    assert forall|a: usize| a < n.len implies keys_ok(nk, fams, #[trigger] mrel_row(n, a as int)) by {
        let o = cand[a as int] as int;
        let j = crate::engine_link::bag::lemma_bag_contains(body, p, o);
        assert(keys_ok(keys, fams, body[j]));
        assert(body[j] == p[o]);
        assert(pc[a as int] == p[o]);
        let ra = mrel_row(n, a as int);
        assert forall|i: int| 0 <= i < nk.len() implies #[trigger] key_ok(nk[i], fams[i], ra) by {
            assert(key_ok(keys[i], fams[i], p[o]));
            assert(nk[i] == nkey_of(keys[i], i));
            assert(ra[i] == n.cols@[i]@[a as int]@);
            assert(key_val(nk[i], ra) == key_val(keys[i], pc[a as int]));
        }
    }
    assert forall|a: usize, b: usize| a < n.len && b < n.len implies #[trigger] icmp(n, nk, a, b) == -icmp(n, nk, b, a) by {
        lemma_keys_cmp_antisym(nk, fams, mrel_row(n, a as int), mrel_row(n, b as int));
    }
    assert forall|a: usize, b: usize, c: usize|
        #![trigger icmp(n, nk, a, b), icmp(n, nk, b, c)]
        a < n.len && b < n.len && c < n.len && icmp(n, nk, a, b) <= 0 && icmp(n, nk, b, c) <= 0
        implies icmp(n, nk, a, c) <= 0 by {
        lemma_keys_cmp_trans(nk, fams, mrel_row(n, a as int), mrel_row(n, b as int), mrel_row(n, c as int));
    }
}

proof fn lemma_key0_ok(db: Database, oq: OrderedQuery, p: Seq<Row>, fams: Seq<int>, o: int)
    requires
        bag_ok(db, Seq::empty(), oq.body, p),
        denote_body(db, oq) matches Ok(body) ==> crate::bridge::order::all_keys_ok(oq.keys, fams, body),
        oq.keys.len() > 0,
        0 <= o < p.len(),
    ensures key_ok(oq.keys[0], fams[0], p[o]),
{
    let body = denote_body(db, oq)->Ok_0;
    let j = crate::engine_link::bag::lemma_bag_contains(body, p, o);
    assert(keys_ok(oq.keys, fams, body[j]));
}

/// The candidates' top-`hi` selection gives an allowed answer: every candidate is not after the threshold row
/// `p[ot]` under the first key, every other row after it, so every candidate is before every other row.
#[verifier::spinoff_prover]
proof fn lemma_cands_answer<'a>(db: Database, oq: OrderedQuery, p: Seq<Row>, n: &MRel<'a>, nk: Seq<OrderKey>,
    cand: Seq<usize>, nc: Seq<usize>, w: Seq<usize>, ot: int)
    requires
        db.schema == schema_spec(),
        db_wf(db),
        crate::spec::typing::wf_ordered(schema_spec(), oq),
        bag_ok(db, Seq::empty(), oq.body, p),
        oq.keys.len() > 0,
        p.len() < 0x4000_0000,
        idx_in(cand, p.len() as int), idx_in(nc, p.len() as int), 0 <= ot < p.len(),
        cand.to_multiset().add(nc.to_multiset()) == Seq::new(p.len(), |x: int| x as usize).to_multiset(),
        forall|t: int| #![trigger cand[t]] 0 <= t < cand.len() ==> key_cmp(oq.keys[0], p[cand[t] as int], p[ot]) <= 0,
        forall|i: int| #![trigger nc[i]] 0 <= i < nc.len() ==> key_cmp(oq.keys[0], p[nc[i] as int], p[ot]) > 0,
        n.len == cand.len(),
        narrow_ok(n, oq.keys, ixp(p, cand)),
        nkeys_ok(nk, oq.keys),
        total_on(n, nk),
        w.len() == n.len, idx_in(w, n.len as int),
        w.to_multiset() == Seq::new(n.len as nat, |x: int| x as usize).to_multiset(),
        0 <= hi_of(oq, p.len()) < n.len,
        asorted(n, nk, w.subrange(0, hi_of(oq, p.len()))),
        forall|i: int, j: int| #![trigger w[i], w[j]] 0 <= i < hi_of(oq, p.len()) <= j < n.len
            ==> icmp(n, nk, w[i], w[j]) <= 0,
    ensures
        ordered_ok(db, oq, Ok::<Relation, SqlError>(ixp(p, w.map_values(|x: usize| cand[x as int])).subrange(
            lo_of(oq, p.len()), hi_of(oq, p.len())))),
{
    let len = p.len() as int;
    let m = n.len as int;
    let k = hi_of(oq, len as nat);
    let keys = oq.keys;
    let pc = ixp(p, cand);
    let cw = w.map_values(|x: usize| cand[x as int]);
    let q = ixp(p, cw);
    let f = w.subrange(0, k);
    let t = ixp(p, cw.subrange(0, k));
    let rest = ixp(p, cw.subrange(k, m)) + ixp(p, nc);
    // the bag: cw is a permutation of the candidates, which with the others are the indices of p
    let idm = Seq::new(m as nat, |x: int| x as usize);
    let fc = |x: usize| cand[x as int];
    lemma_map_bag(w, idm, fc);
    assert(idm.map_values(fc) =~= cand);
    vstd::seq_lib::lemma_multiset_commutative(cw, nc);
    let all = cw + nc;
    let id = Seq::new(len as nat, |x: int| x as usize);
    let fp = |i: usize| p[i as int];
    lemma_map_bag(all, id, fp);
    assert forall|i: int| 0 <= i < len implies #[trigger] id.map_values(fp)[i] == p[i] by {
        assert(id[i] == i as usize);
    }
    assert(id.map_values(fp) =~= p);
    assert(t + rest =~= all.map_values(fp));
    assert(idx_in(f, m)) by {
        assert forall|i: int| #![trigger f[i]] 0 <= i < f.len() implies (f[i] as int) < m by {
            assert(f[i] == w[i]);
        }
    }
    assert(sorted_by(keys, t)) by {
        assert forall|i: int, j: int| 0 <= i < j < t.len() implies keys_cmp(keys, #[trigger] t[i], #[trigger] t[j]) <= 0 by {
            lemma_asorted_pair(n, nk, f, i, j);
            lemma_cmp_narrow(n, nk, keys, pc, f[i], f[j]);
            assert(t[i] == pc[f[i] as int]);
            assert(t[j] == pc[f[j] as int]);
        }
    }
    let fams = lemma_body_keys_ok(db, oq);
    let k0 = keys[0];
    assert forall|i: int, j: int| 0 <= i < t.len() && 0 <= j < rest.len()
        implies keys_cmp(keys, #[trigger] t[i], #[trigger] rest[j]) <= 0 by {
        assert(t[i] == pc[w[i] as int]);
        if j < m - k {
            assert(rest[j] == pc[w[k + j] as int]);
            assert(icmp(n, nk, w[i], w[k + j]) <= 0);
            lemma_cmp_narrow(n, nk, keys, pc, w[i], w[k + j]);
        } else {
            let a = cand[w[i] as int] as int;
            let b = nc[j - (m - k)] as int;
            assert(rest[j] == p[b]);
            assert(t[i] == p[a]);
            assert(key_cmp(k0, p[a], p[ot]) <= 0);
            assert(key_cmp(k0, p[b], p[ot]) > 0);
            lemma_key0_ok(db, oq, p, fams, a);
            lemma_key0_ok(db, oq, p, fams, b);
            lemma_key0_ok(db, oq, p, fams, ot);
            crate::bridge::order::lemma_key_cmp_antisym(k0, fams[0], p[a], p[b]);
            if key_cmp(k0, p[a], p[b]) >= 0 {
                crate::bridge::order::lemma_key_cmp_trans(k0, fams[0], p[b], p[a], p[ot]);
            }
            assert(key_cmp(k0, p[a], p[b]) < 0);
        }
    }
    lemma_topk_ok(db, oq, Ok::<Relation, SqlError>(p), t, rest, fams);
    assert(slice_rows(t, oq.offset, oq.limit) =~= q.subrange(lo_of(oq, len as nat), k));
}

/// `top_answer` over candidates: the groups not after a threshold group under the first ORDER BY key (a pass over
/// the groups reading that one value of each), the narrow relation and the top-`hi` selection over the candidates
/// alone. `None`: a value that cannot be read, too few or too many candidates (the caller's path answers).
fn top_cands<'a, 'b>(env: &Env<'a, 'b>, g: &Grp<'a>, q: &EOrderedQuery, es: &Vec<EExpr>, lo: usize, hi: usize,
    Ghost(db): Ghost<Database>, Ghost(kv): Ghost<Seq<Expr>>, Ghost(av): Ghost<Seq<Agg>>, Ghost(input): Ghost<Query>)
    -> (r: Option<Answer>)
    requires
        env_ok(env, db),
        db.schema == schema_spec(),
        db_wf(db),
        supported(view_ordered(*q)),
        grp_ok(db, env, kv, av, g),
        col_exprs(es@, 0, (kv.len() + av.len()) as nat),
        bag_ok(db, Seq::empty(), view_ordered(*q).body, prows(db, es@, g)),
        forall|i: int| 0 <= i < q.keys@.len() ==> (#[trigger] q.keys@[i]).col < es@.len(),
        q.keys@.len() > 0,
        lo == lo_of(view_ordered(*q), grp_len(g) as nat),
        hi == hi_of(view_ordered(*q), grp_len(g) as nat),
        1 <= hi <= CAND_MAX,
    ensures
        r matches Some(a) ==> outcome_ok(db, view_ordered(*q), Ok::<Answer, QueryError>(a)),
{
    proof {
        lemma_grp_facts(db, env, kv, av, g);
    }
    let ghost voq = view_ordered(*q);
    let ghost p = prows(db, es@, g);
    let ghost vk = view_order_keys(q.keys@);
    let n = grp_n(g);
    let k0 = &q.keys[0];
    let c0 = k0.col;
    let gc0 = match &es[c0] { EExpr::Col(x) => *x, _ => 0 };
    let ghost vk0 = view_order_key(*k0);
    proof {
        assert(es@[c0 as int] is Col);
        assert(gc0 as int == col_of(es@, 0, c0 as int));
        assert(voq.keys == vk);
        assert(vk[0] == vk0);
    }
    let kk = 2 * hi;
    if kk > n / 2 {
        return None;
    }
    let ot = threshold(env, g, gc0, k0, kk, Ghost(db), Ghost(kv), Ghost(av))?;
    let vt = grp_val(env, g, gc0, ot, Ghost(db), Ghost(kv), Ghost(av))?;
    proof {
        assert(p[ot as int] == prow(es@, grp_row(db, g, ot as int)));
    }
    // the candidates, and in the proof the other groups
    let mut cand: Vec<usize> = Vec::new();
    let ghost mut nc: Seq<usize> = Seq::empty();
    let mut o: usize = 0;
    while o < n
        invariant
            env_ok(env, db),
            grp_ok(db, env, kv, av, g),
            col_exprs(es@, 0, (kv.len() + av.len()) as nat),
            n == grp_len(g),
            p == prows(db, es@, g),
            c0 < es@.len(),
            gc0 as int == col_of(es@, 0, c0 as int),
            gc0 < kv.len() + av.len(),
            vk0 == view_order_key(*k0),
            ot < n,
            vt@ == p[ot as int][c0 as int],
            o <= n,
            idx_in(cand@, o as int), idx_in(nc, o as int),
            cand@.to_multiset().add(nc.to_multiset()) == Seq::new(o as nat, |x: int| x as usize).to_multiset(),
            forall|t: int| #![trigger cand@[t]] 0 <= t < cand@.len() ==> vcmp(vk0, p[cand@[t] as int][c0 as int], vt@) <= 0,
            forall|i: int| #![trigger nc[i]] 0 <= i < nc.len() ==> vcmp(vk0, p[nc[i] as int][c0 as int], vt@) > 0,
        decreases n - o,
    {
        let v = grp_val(env, g, gc0, o, Ghost(db), Ghost(kv), Ghost(av))?;
        proof {
            assert(p[o as int] == prow(es@, grp_row(db, g, o as int)));
            assert(v@ == p[o as int][c0 as int]);
        }
        let ghost (c1, n1) = (cand@, nc);
        if vcmp_exec(k0, v, vt) <= 0 {
            cand.push(o);
            proof {
                assert(cand@.to_multiset() == c1.to_multiset().insert(o));
                assert forall|t: int| #![trigger cand@[t]] 0 <= t < cand@.len() implies
                    vcmp(vk0, p[cand@[t] as int][c0 as int], vt@) <= 0 by {
                    if t < c1.len() { assert(cand@[t] == c1[t]); }
                }
            }
        } else {
            proof {
                nc = nc.push(o);
                assert(nc.to_multiset() == n1.to_multiset().insert(o));
                assert forall|i: int| #![trigger nc[i]] 0 <= i < nc.len() implies
                    vcmp(vk0, p[nc[i] as int][c0 as int], vt@) > 0 by {
                    if i < n1.len() { assert(nc[i] == n1[i]); }
                }
            }
        }
        proof {
            let ids0 = Seq::new(o as nat, |x: int| x as usize);
            let ids1 = Seq::new((o + 1) as nat, |x: int| x as usize);
            assert(ids1 =~= ids0.push(o));
            assert(ids1.to_multiset() == ids0.to_multiset().insert(o));
            assert(cand@.to_multiset().add(nc.to_multiset()) =~= ids1.to_multiset());
        }
        o = o + 1;
    }
    let m = cand.len();
    if m < kk || m > n / 2 {
        return None;
    }
    let ghost pc = ixp(p, cand@);
    let nkc = q.keys.len();
    let mut ncols: Vec<Vec<SVal<'a>>> = Vec::with_capacity(nkc);
    let mut i: usize = 0;
    while i < nkc
        invariant
            env_ok(env, db),
            grp_ok(db, env, kv, av, g),
            col_exprs(es@, 0, (kv.len() + av.len()) as nat),
            forall|i2: int| 0 <= i2 < q.keys@.len() ==> (#[trigger] q.keys@[i2]).col < es@.len(),
            n == grp_len(g),
            idx_in(cand@, n as int),
            m == cand@.len(),
            nkc == q.keys@.len(), i <= nkc, ncols@.len() == i,
            p == prows(db, es@, g),
            pc == ixp(p, cand@),
            forall|i2: int| 0 <= i2 < i ==> (#[trigger] ncols@[i2])@.len() == m,
            forall|i2: int, t: int| 0 <= i2 < i && 0 <= t < m ==>
                (#[trigger] ncols@[i2]@[t])@ == pc[t][q.keys@[i2].col as int] && sval_ok(ncols@[i2]@[t]),
        decreases nkc - i,
    {
        let kc = q.keys[i].col;
        let gc = match &es[kc] { EExpr::Col(x) => *x, _ => 0 };
        proof {
            assert(es@[kc as int] is Col);
            assert(gc as int == col_of(es@, 0, kc as int));
            assert forall|t: int| 0 <= t < cand@.len() implies (#[trigger] cand@[t] as int) < grp_len(g) by {}
        }
        let col = grp_col(env, g, gc, &cand, Ghost(db), Ghost(kv), Ghost(av))?;
        let ghost c0s = ncols@;
        ncols.push(col);
        proof {
            assert forall|i2: int| 0 <= i2 < i + 1 implies (#[trigger] ncols@[i2])@.len() == m by {
                if i2 < i { assert(ncols@[i2] == c0s[i2]); }
            }
            assert forall|i2: int, t: int| 0 <= i2 < i + 1 && 0 <= t < m implies
                (#[trigger] ncols@[i2]@[t])@ == pc[t][q.keys@[i2].col as int] && sval_ok(ncols@[i2]@[t]) by {
                if i2 < i {
                    assert(ncols@[i2] == c0s[i2]);
                } else {
                    let o2 = cand@[t] as int;
                    assert(pc[t] == p[o2]);
                    assert(p[o2] == prow(es@, grp_row(db, g, o2)));
                }
            }
        }
        i = i + 1;
    }
    let nrel = MRel { width: nkc, len: m, cols: ncols };
    let nk = narrow_keys(&q.keys);
    let ghost vnk = view_order_keys(nk@);
    proof {
        assert(m < NULL_ID) by {
            assert(grp_len(g) < 0x4000_0000);
        }
        assert(mrel_wf(&nrel));
        assert forall|i2: int, t: int| 0 <= i2 < vk.len() && 0 <= t < pc.len() implies
            vk[i2].col < pc[t].len() && (#[trigger] nrel.cols@[i2]@[t])@ == pc[t][vk[i2].col as int] by {
            assert(vk[i2] == view_order_key(q.keys@[i2]));
            assert(pc[t] == p[cand@[t] as int]);
            assert(p[cand@[t] as int].len() == es@.len());
        }
        assert(narrow_ok(&nrel, vk, pc));
        lemma_narrow_total_sub(db, voq, p, cand@, &nrel, vnk);
        // the first key compares rows as `vcmp` compares their values at its column
        assert forall|t: int| #![trigger cand@[t]] 0 <= t < cand@.len() implies
            key_cmp(vk[0], p[cand@[t] as int], p[ot as int]) <= 0 by {
            assert(p[cand@[t] as int].len() == es@.len());
            assert(p[ot as int].len() == es@.len());
        }
        assert forall|i2: int| #![trigger nc[i2]] 0 <= i2 < nc.len() implies
            key_cmp(vk[0], p[nc[i2] as int], p[ot as int]) > 0 by {
            assert(p[nc[i2] as int].len() == es@.len());
            assert(p[ot as int].len() == es@.len());
        }
    }
    let mut w = identity(m);
    select_top(&nrel, &nk, &mut w, hi);
    proof {
        assert(p.len() == n);
        lemma_cands_answer(db, voq, p, &nrel, vnk, cand@, nc, w@, ot as int);
    }
    let ghost cw = w@.map_values(|x: usize| cand@[x as int]);
    let mut sel: Vec<usize> = Vec::with_capacity(hi - lo);
    let mut t: usize = lo;
    while t < hi
        invariant
            lo <= t <= hi, hi < m, w@.len() == m, idx_in(w@, m as int), m == cand@.len(), idx_in(cand@, n as int),
            cw == w@.map_values(|x: usize| cand@[x as int]),
            sel@ == cw.subrange(lo as int, t as int),
        decreases hi - t,
    {
        let x = w[t];
        sel.push(cand[x]);
        t = t + 1;
        proof {
            assert(sel@ =~= cw.subrange(lo as int, t as int));
        }
    }
    proof {
        assert forall|t2: int| 0 <= t2 < sel@.len() implies (#[trigger] sel@[t2] as int) < grp_len(g) by {
            assert(sel@[t2] == cw[lo + t2]);
            assert(cw[lo + t2] == cand@[w@[lo + t2] as int]);
        }
    }
    let cols = sel_cols(env, g, es, &sel, Ghost(db), Ghost(kv), Ghost(av))?;
    let out = rows_of(&cols, hi - lo);
    proof {
        let want = ixp(p, cw).subrange(lo as int, hi as int);
        assert forall|t2: int| 0 <= t2 < out@.len() implies #[trigger] view_rows(out@)[t2] == want[t2] by {
            let o2 = sel@[t2] as int;
            assert(sel@[t2] == cw[lo + t2]);
            assert(want[t2] == p[o2]);
            assert(view_rows(out@)[t2] == view_row(out@[t2]@));
            assert(view_row(out@[t2]@) =~= p[o2]);
        }
        assert(view_rows(out@) =~= want);
    }
    Some(Answer::Rows(out))
}

/// The answer from groups with key columns on demand: the top rows selected on the ORDER BY columns, the output
/// columns built for them (`None`: few groups for the limit; the caller sorts the full rows).
fn top_answer<'a, 'b>(env: &Env<'a, 'b>, g: &Grp<'a>, q: &EOrderedQuery, es: &Vec<EExpr>, Ghost(db): Ghost<Database>,
    Ghost(kv): Ghost<Seq<Expr>>, Ghost(av): Ghost<Seq<Agg>>, Ghost(input): Ghost<Query>) -> (r: Option<Answer>)
    requires
        env_ok(env, db),
        db.schema == schema_spec(),
        db_wf(db),
        supported(view_ordered(*q)),
        grp_ok(db, env, kv, av, g),
        col_exprs(es@, 0, (kv.len() + av.len()) as nat),
        bag_ok(db, Seq::empty(), view_ordered(*q).body, prows(db, es@, g)),
        forall|i: int| 0 <= i < q.keys@.len() ==> (#[trigger] q.keys@[i]).col < es@.len(),
        q.keys@.len() > 0,
    ensures
        r matches Some(a) ==> outcome_ok(db, view_ordered(*q), Ok::<Answer, QueryError>(a)),
{
    proof {
        lemma_grp_facts(db, env, kv, av, g);
    }
    let ghost voq = view_ordered(*q);
    let ghost p = prows(db, es@, g);
    let n = grp_n(g);
    let lo: usize = if q.offset <= n as u64 { q.offset as usize } else { n };
    let hi: usize = match q.limit {
        Some(l) => if l <= (n - lo) as u64 { lo + l as usize } else { n },
        None => n,
    };
    assert(lo == lo_of(voq, n as nat) && hi == hi_of(voq, n as nat));
    if hi == 0 || hi > n / 8 {
        return None;
    }
    if hi <= CAND_MAX {
        match top_cands(env, g, q, es, lo, hi, Ghost(db), Ghost(kv), Ghost(av), Ghost(input)) {
            Some(a) => { return Some(a); },
            None => {},
        }
    }
    let ident = identity(n);
    let nkc = q.keys.len();
    let mut ncols: Vec<Vec<SVal<'a>>> = Vec::with_capacity(nkc);
    let mut i: usize = 0;
    while i < nkc
        invariant
            env_ok(env, db),
            grp_ok(db, env, kv, av, g),
            col_exprs(es@, 0, (kv.len() + av.len()) as nat),
            forall|i2: int| 0 <= i2 < q.keys@.len() ==> (#[trigger] q.keys@[i2]).col < es@.len(),
            ident@ == Seq::new(n as nat, |x: int| x as usize),
            n == grp_len(g),
            nkc == q.keys@.len(), i <= nkc, ncols@.len() == i,
            p == prows(db, es@, g),
            forall|i2: int| 0 <= i2 < i ==> (#[trigger] ncols@[i2])@.len() == n,
            forall|i2: int, o: int| 0 <= i2 < i && 0 <= o < n ==>
                (#[trigger] ncols@[i2]@[o])@ == p[o][q.keys@[i2].col as int] && sval_ok(ncols@[i2]@[o]),
        decreases nkc - i,
    {
        let kc = q.keys[i].col;
        let gc = match &es[kc] { EExpr::Col(x) => *x, _ => 0 };
        proof {
            assert(es@[kc as int] is Col);
            assert(gc as int == col_of(es@, 0, kc as int));
        }
        let col = grp_col(env, g, gc, &ident, Ghost(db), Ghost(kv), Ghost(av))?;
        let ghost c0 = ncols@;
        ncols.push(col);
        proof {
            assert forall|i2: int| 0 <= i2 < i + 1 implies (#[trigger] ncols@[i2])@.len() == n by {
                if i2 < i { assert(ncols@[i2] == c0[i2]); }
            }
            assert forall|i2: int, o: int| 0 <= i2 < i + 1 && 0 <= o < n implies
                (#[trigger] ncols@[i2]@[o])@ == p[o][q.keys@[i2].col as int] && sval_ok(ncols@[i2]@[o]) by {
                if i2 < i {
                    assert(ncols@[i2] == c0[i2]);
                } else {
                    assert(ident@[o] == o as usize);
                    assert(p[o] == prow(es@, grp_row(db, g, o)));
                }
            }
        }
        i = i + 1;
    }
    let nrel = MRel { width: nkc, len: n, cols: ncols };
    let nk = narrow_keys(&q.keys);
    let ghost vk = view_order_keys(q.keys@);
    let ghost vnk = view_order_keys(nk@);
    proof {
        assert(voq.keys == vk);
        assert(n < NULL_ID) by {
            assert(grp_len(g) < 0x4000_0000);
        }
        assert(mrel_wf(&nrel));
        assert forall|i2: int, o: int| 0 <= i2 < vk.len() && 0 <= o < p.len() implies
            vk[i2].col < p[o].len() && (#[trigger] nrel.cols@[i2]@[o])@ == p[o][vk[i2].col as int] by {
            assert(vk[i2] == view_order_key(q.keys@[i2]));
            assert(p[o].len() == es@.len());
        }
        assert(narrow_ok(&nrel, vk, p));
        lemma_narrow_total(db, voq, p, &nrel, vnk);
    }
    let mut v = identity(n);
    select_top(&nrel, &nk, &mut v, hi);
    proof {
        lemma_top_answer(db, voq, p, &nrel, vnk, v@);
    }
    let mut sel: Vec<usize> = Vec::with_capacity(hi - lo);
    let mut t: usize = lo;
    while t < hi
        invariant
            lo <= t <= hi, hi <= n, v@.len() == n, idx_in(v@, n as int),
            sel@ == v@.subrange(lo as int, t as int),
        decreases hi - t,
    {
        sel.push(v[t]);
        t = t + 1;
        proof {
            assert(sel@ =~= v@.subrange(lo as int, t as int));
        }
    }
    proof {
        assert forall|t2: int| 0 <= t2 < sel@.len() implies (#[trigger] sel@[t2] as int) < grp_len(g) by {
            assert(sel@[t2] == v@[lo + t2]);
        }
    }
    let cols = sel_cols(env, g, es, &sel, Ghost(db), Ghost(kv), Ghost(av))?;
    let out = rows_of(&cols, hi - lo);
    proof {
        let want = ixp(p, v@).subrange(lo as int, hi as int);
        assert forall|t2: int| 0 <= t2 < out@.len() implies #[trigger] view_rows(out@)[t2] == want[t2] by {
            let o = sel@[t2] as int;
            assert(sel@[t2] == v@[lo + t2]);
            assert(want[t2] == p[o]);
            assert(view_rows(out@)[t2] == view_row(out@[t2]@));
            assert(view_row(out@[t2]@) =~= p[o]);
        }
        assert(view_rows(out@) =~= want);
    }
    Some(Answer::Rows(out))
}

fn id_cols(w: usize) -> (es: Vec<EExpr>)
    ensures
        es@.len() == w,
        forall|k: int| 0 <= k < w ==> (#[trigger] es@[k]) == EExpr::Col(k as usize),
{
    let mut es: Vec<EExpr> = Vec::with_capacity(w);
    let mut k: usize = 0;
    while k < w
        invariant k <= w, es@.len() == k, forall|k2: int| 0 <= k2 < k ==> (#[trigger] es@[k2]) == EExpr::Col(k2 as usize),
        decreases w - k,
    {
        es.push(EExpr::Col(k));
        k = k + 1;
    }
    es
}

proof fn lemma_prows_id<'a, 'b>(db: Database, env: &Env<'a, 'b>, es: Seq<EExpr>, kv: Seq<Expr>, av: Seq<Agg>, g: &Grp<'a>)
    requires
        grp_ok(db, env, kv, av, g),
        id_list(es, (kv.len() + av.len()) as int),
    ensures
        prows(db, es, g) == grp_rows(db, g),
{
    lemma_grp_facts(db, env, kv, av, g);
    let p = prows(db, es, g);
    let r = grp_rows(db, g);
    assert forall|o: int| 0 <= o < p.len() implies #[trigger] p[o] == r[o] by {
        let gr = grp_row(db, g, o);
        assert(gr.len() == es.len());
        assert forall|c: int| 0 <= c < es.len() implies #[trigger] prow(es, gr)[c] == gr[c] by {
            assert(es[c] == EExpr::Col(c as usize));
            assert(es[c]->Col_0 == c as usize);
            assert(col_of(es, 0, c) == c);
        }
        assert(prow(es, gr) =~= gr);
    }
    assert(p =~= r);
}

/// `ORDER BY .. LIMIT` over the columns of a GROUP BY over a FROM block (a join with its WHERE): the answer with the
/// output rows of the first groups alone built when the grouping keeps its groups without key columns. The body is
/// a select list of the GROUP BY's columns, or the GROUP BY itself (its columns in order).
/// `None`: another statement shape (the caller's general path answers).
pub fn eval_top(q: &EOrderedQuery, tabs: &Tables, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>)
    -> (r: Option<Answer>)
    requires
        tables_ok(tabs, db),
        db.schema == schema_spec(),
        db_wf(db),
        supported(view_ordered(*q)),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(a) ==> outcome_ok(db, view_ordered(*q), Ok::<Answer, QueryError>(a)),
{
    let lim = match q.limit {
        Some(l) => l,
        None => { return None; },
    };
    if q.keys.len() == 0 || lim > TOP_MAX || q.offset > TOP_MAX {
        return None;
    }
    match &q.body {
        EQuery::Project { exprs, input } => match &**input {
            EQuery::GroupBy { keys, aggs, input: gin } => {
                proof {
                    assert(view_ordered(*q).body == Query::Project { exprs: view_exprs(exprs@), input: Box::new(view_query(**input)) });
                    assert(view_ordered(*q).body == top_body(exprs@, view_query(**input), false));
                }
                top_group(q, exprs, keys, aggs, gin, false, tabs, workers, dispatch, Ghost(db))
            },
            _ => None,
        },
        EQuery::GroupBy { keys, aggs, input: gin } => {
            if keys.len() > 0x1000 || aggs.len() > 0x1000 {
                return None;
            }
            let es = id_cols(keys.len() + aggs.len());
            proof {
                assert(view_ordered(*q).body == top_body(es@, view_query(q.body), true));
            }
            top_group(q, &es, keys, aggs, gin, true, tabs, workers, dispatch, Ghost(db))
        },
        _ => None,
    }
}

/// The groups of `GROUP BY keys, aggs` over the tuple list for `top_group`: with key columns on demand (`Ok`), or
/// as a relation (`Err(Some)`); `Err(None)`: a grouping failed.
fn top_groups<'a, 'b>(env: &Env<'a, 'b>, rs: RowSet, keys: &'a Vec<EExpr>, aggs: &'a Vec<EAgg>, workers: usize,
    dispatch: &mut Dispatch, Ghost(db): Ghost<Database>, Ghost(ginq): Ghost<Query>) -> (r: Result<Grp<'a>, Option<MRel<'a>>>)
    requires
        env_ok(env, db),
        env.ctx@.len() == 0,
        rowset_wf(db, env.inputs@, &rs),
        bag_ok(db, svals_view(env.ctx@), ginq, src_rows(db, env.inputs@, &rs)),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Ok(g) ==> grp_ok(db, env, view_exprs(keys@), view_aggs(aggs@), &g)
            && bag_ok(db, Seq::empty(), Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@), input: Box::new(ginq) },
                grp_rows(db, &g)),
        r matches Err(Some(m)) ==> mrel_wf(&m) && m.width == keys@.len() + aggs@.len()
            && bag_ok(db, Seq::empty(), Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@), input: Box::new(ginq) },
                mrel_rows(&m)),
{
    proof {
        assert(svals_view(env.ctx@) =~= Seq::<Val>::empty());
        crate::exec::ast::lemma_view_exprs_index(keys@);
        crate::exec::ast::lemma_view_aggs_index(aggs@);
    }
    // GROUP BY with a COUNT(DISTINCT) beside other aggregates: the hash-partitioned groups, key columns not built
    let r1 = if distinct_mixed(aggs) || crate::agent::aggregation::hash::partitioned_hash_group_by::hg_prefer(env, keys, Ghost(db)) {
        let hw = crate::agent::support::worker_counts::hg_workers(workers, rs.n);
        crate::agent::aggregation::hash::hash_group_by_driver::hgroup_top(env, rs, keys, aggs, hw, dispatch, Ghost(db), Ghost(ginq))
    } else {
        Err(rs)
    };
    let grp = match r1 {
        Ok(h) => {
            let ghost hv = h;
            let grp = Grp::H(h);
            proof {
                assert(grp_rows(db, &grp) =~= htop_rows(&hv));
            }
            grp
        },
        Err(rs) => {
            // `Err(h)`: the hash-partitioned groups of a GROUP BY the dense grouping does not take
            let res: Result<GOut, HTop> = match par_group_top_own(env, rs, keys, aggs, workers, dispatch, Ghost(db), Ghost(ginq)) {
                Ok(o) => Ok(o),
                Err(rs) => {
                    let r2 = if distinct_mixed(aggs) {
                        Err(rs)
                    } else {
                        let hw = crate::agent::support::worker_counts::hg_workers(workers, rs.n);
                        crate::agent::aggregation::hash::hash_group_by_driver::hgroup_top(env, rs, keys, aggs, hw, dispatch, Ghost(db), Ghost(ginq))
                    };
                    match r2 {
                        Ok(h) => Err(h),
                        Err(rs) => {
                            let m = match crate::agent::aggregation::aggregation_routing::dgroup_block(env, &rs, Some(keys), aggs, workers, dispatch, Ghost(db), Ghost(ginq)) {
                                Some(m) => m,
                                None => match crate::agent::aggregation::general_group_by::eval_group_by(env, &rs, keys, aggs, Ghost(db), Ghost(ginq)) {
                                    Some(m) => m,
                                    None => { return Err(None); },
                                },
                            };
                            Ok(GOut::Rel(m))
                        },
                    }
                },
            };
            match res {
                Err(h) => {
                    let ghost hv = h;
                    let grp = Grp::H(h);
                    proof {
                        assert(grp_rows(db, &grp) =~= htop_rows(&hv));
                    }
                    grp
                },
                Ok(GOut::Rel(m)) => {
                    return Err(Some(m));
                },
                Ok(GOut::Top(g)) => {
                    let ghost gv = g;
                    let grp = Grp::T(g);
                    proof {
                        assert(grp_rows(db, &grp) =~= gtop_rows(db, &gv));
                    }
                    grp
                },
            }
        },
    };
    Ok(grp)
}

/// The body `top_group` answers: the select list `es` over the GROUP BY `gq`, or with `direct` the GROUP BY itself.
pub open spec fn top_body(es: Seq<EExpr>, gq: Query, direct: bool) -> Query {
    if direct { gq } else { Query::Project { exprs: view_exprs(es), input: Box::new(gq) } }
}

pub open spec fn id_list(es: Seq<EExpr>, w: int) -> bool {
    &&& es.len() == w
    &&& w < 0x4000_0000
    &&& forall|k: int| 0 <= k < es.len() ==> (#[trigger] es[k]) == EExpr::Col(k as usize)
}

proof fn lemma_top_prows<'a, 'b>(db: Database, env: &Env<'a, 'b>, es: Seq<EExpr>, kv: Seq<Expr>, av: Seq<Agg>, input: Query,
    g: &Grp<'a>, direct: bool)
    requires
        col_exprs(es, 0, (kv.len() + av.len()) as nat),
        direct ==> id_list(es, (kv.len() + av.len()) as int),
        grp_ok(db, env, kv, av, g),
        bag_ok(db, Seq::empty(), Query::GroupBy { keys: kv, aggs: av, input: Box::new(input) }, grp_rows(db, g)),
    ensures
        bag_ok(db, Seq::empty(), top_body(es, Query::GroupBy { keys: kv, aggs: av, input: Box::new(input) }, direct),
            prows(db, es, g)),
{
    if direct {
        lemma_prows_id(db, env, es, kv, av, g);
    } else {
        lemma_prows_bag(db, env, es, kv, av, input, g);
    }
}

/// The answer from the groups as a relation: the select list's columns (with `direct` the relation itself), sorted.
fn rel_answer<'a>(m: MRel<'a>, q: &EOrderedQuery, es: &Vec<EExpr>, direct: bool, Ghost(db): Ghost<Database>,
    Ghost(gq): Ghost<Query>) -> (a: Answer)
    requires
        mrel_wf(&m),
        db.schema == schema_spec(),
        db_wf(db),
        supported(view_ordered(*q)),
        col_exprs(es@, 0, m.width as nat),
        bag_ok(db, Seq::empty(), gq, mrel_rows(&m)),
        view_ordered(*q).body == top_body(es@, gq, direct),
    ensures
        outcome_ok(db, view_ordered(*q), Ok::<Answer, QueryError>(a)),
{
    if direct {
        finish(&m, q, Ghost(db))
    } else {
        let m2 = project_cols(m, es, 0, Ghost(db), Ghost(Seq::<Val>::empty()), Ghost(gq));
        finish(&m2, q, Ghost(db))
    }
}

/// `eval_top` for the select list `es` over `GROUP BY keys, aggs` over `gin`: the body is `es` over the GROUP BY,
/// or with `direct` the GROUP BY itself (`es` its columns in order).
fn top_group<'a>(q: &EOrderedQuery, es: &Vec<EExpr>, keys: &'a Vec<EExpr>, aggs: &'a Vec<EAgg>, gin: &'a EQuery, direct: bool,
    tabs: &Tables, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>) -> (r: Option<Answer>)
    requires
        tables_ok(tabs, db),
        db.schema == schema_spec(),
        db_wf(db),
        supported(view_ordered(*q)),
        1 <= workers <= MAX_WORKERS,
        view_ordered(*q).body == top_body(es@, Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@),
            input: Box::new(view_query(*gin)) }, direct),
        direct ==> id_list(es@, (keys@.len() + aggs@.len()) as int),
        q.keys@.len() > 0,
    ensures
        r matches Some(a) ==> outcome_ok(db, view_ordered(*q), Ok::<Answer, QueryError>(a)),
{
    // a FROM block of several inputs (one base table goes to the fused scans of `query_evaluator::eval_q`)
    let joined = match gin {
        EQuery::Filter { input: fin, .. } => match &**fin {
            EQuery::Product { .. } => true,
            _ => false,
        },
        EQuery::Product { .. } => true,
        _ => false,
    };
    if !joined && !crate::agent::joins::join_chain_flattening::chain_shape(gin) {
        return None;
    }
    if keys.len() > 0x1000 || aggs.len() > 0x1000 {
        return None;
    }
    let w = keys.len() + aggs.len();
    if !check_cols(es, 0, w) {
        return None;
    }
    let mut i: usize = 0;
    while i < q.keys.len()
        invariant i <= q.keys@.len(), forall|i2: int| 0 <= i2 < i ==> (#[trigger] q.keys@[i2]).col < es@.len(),
        decreases q.keys@.len() - i,
    {
        if q.keys[i].col >= es.len() {
            return None;
        }
        i = i + 1;
    }
    let ghost kv = view_exprs(keys@);
    let ghost av = view_aggs(aggs@);
    let ghost ginq = view_query(*gin);
    let ghost gq = Query::GroupBy { keys: kv, aggs: av, input: Box::new(ginq) };
    proof {
        crate::exec::ast::lemma_view_exprs_index(keys@);
        crate::exec::ast::lemma_view_aggs_index(aggs@);
    }
    let ctx: Vec<SVal> = Vec::new();
    let s = eval_src(FUEL - 2, gin, &ctx, tabs, workers, dispatch, Ghost(db))?;
    proof {
        assert(svals_view(ctx@) =~= Seq::<Val>::empty());
    }
    let Src { inputs, posmap, rs } = s;
    let env = Env { ctx: &ctx, tabs, inputs: &inputs, posmap: &posmap };
    let grp = match top_groups(&env, rs, keys, aggs, workers, dispatch, Ghost(db), Ghost(ginq)) {
        Ok(g) => g,
        Err(None) => { return None; },
        Err(Some(m)) => {
            return Some(rel_answer(m, q, es, direct, Ghost(db), Ghost(gq)));
        },
    };
    proof {
        lemma_top_prows(db, &env, es@, kv, av, ginq, &grp, direct);
        lemma_grp_facts(db, &env, kv, av, &grp);
    }
    match top_answer(&env, &grp, q, es, Ghost(db), Ghost(kv), Ghost(av), Ghost(ginq)) {
        Some(a) => Some(a),
        None => {
            // few groups for the limit: every output row built, then sorted
            let n = grp_n(&grp);
            let ident = identity(n);
            proof {
                assert forall|t: int| 0 <= t < ident@.len() implies (#[trigger] ident@[t] as int) < grp_len(&grp) by {}
            }
            let cols = sel_cols(&env, &grp, es, &ident, Ghost(db), Ghost(kv), Ghost(av))?;
            let m = MRel { width: es.len(), len: n, cols };
            proof {
                let p = prows(db, es@, &grp);
                assert(n < NULL_ID);
                assert(mrel_wf(&m));
                assert forall|o: int| 0 <= o < n implies #[trigger] mrel_rows(&m)[o] == p[o] by {
                    assert(ident@[o] == o as usize);
                    assert(mrel_row(&m, o) =~= p[o]);
                }
                assert(mrel_rows(&m) =~= p);
            }
            Some(finish(&m, q, Ghost(db)))
        },
    }
}

} // verus!
