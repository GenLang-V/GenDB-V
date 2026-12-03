//! GROUP BY over a materialized input (a derived table) on one integer key column of a small value range, every
//! aggregate COUNT(*): the fast path of `dense_group_by::par_group_by` for an outer GROUP BY over a subquery result (the
//! generic path hashes one key tuple per row). One pass finds the key range (every listed tuple has a row of the
//! input, every key value is an integer), a second counts the rows per key value in a dense array, and one output
//! row is built per present value, in increasing key order.
//!
//! Meaning: `cnt[d]` is the number of members of the group of key `lo + d` over the rows so far
//! (`general_group_by::lemma_members_step`); a present value has a member, so its key is a row's key
//! (`general_group_by::lemma_members_none`), and every row's key is present. The output is then bag-equal to the canonical
//! GROUP BY (`dense_group_by::lemma_group_link`).
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::spec::int::*;
use crate::spec::relation::*;
use crate::spec::equality::*;
use crate::exec::ast::*;
use crate::agent::values::sql_values::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::aggregation::general_group_by::{
    keys_of, gargs_of, rows_tagged, gcol_of, lemma_members_step, lemma_members_none
};
use crate::agent::aggregation::dense::dense_group_by::{lemma_group_link, lemma_out_rows, agg_tail, vals_col};
use crate::engine_link::order_free::*;
use crate::engine_link::congruence::{group_key, group_args};
use crate::bridge::collect::lemma_collect_all;
use crate::agent::values::sql_values::{has_tag, vtag, tag_view};

verus! {

/// Largest key value range of the dense counts.
pub const MAT_SPAN: usize = 0x40_0000;

pub open spec fn all_star(av: Seq<Agg>) -> bool {
    forall|j: int| 0 <= j < av.len() ==> #[trigger] av[j] == Agg::CountStar
}

#[verifier::opaque]
pub open spec fn qrow<'a, 'b>(db: Database, env: &Env<'a, 'b>, rs: &RowSet, q: int) -> Row {
    svals_view(env.ctx@) + src_rows(db, env.inputs@, rs)[q]
}

pub open spec fn key_in<'a, 'b>(db: Database, env: &Env<'a, 'b>, rs: &RowSet, i: int, q: int, lo: int, hi: int) -> bool {
    &&& i < qrow(db, env, rs, q).len()
    &&& qrow(db, env, rs, q)[i] is Int
    &&& lo <= qrow(db, env, rs, q)[i]->Int_0 <= hi
}

pub open spec fn null_args(na: int) -> Row {
    Seq::new(na as nat, |j: int| Val::Null)
}

pub open spec fn ikey(x: int) -> Row {
    seq![Val::Int(x)]
}

/// The key column: environment position `i` is position `p` of the tuple row, column `col` of the materialized
/// input `k` holding `m`.
pub open spec fn key_src<'a, 'b>(env: &Env<'a, 'b>, i: int, p: int, k: usize, col: usize, m: &MRel<'a>) -> bool {
    &&& 0 <= p < env.posmap@.len()
    &&& env.posmap@[p] == (k, col)
    &&& i == env.ctx@.len() + p
    &&& (k as int) < env.inputs@.len()
    &&& env.inputs@[k as int] == Input::Mat(*m)
    &&& mrel_wf(m)
    &&& (col as int) < m.width
}

pub proof fn lemma_mat_val<'a, 'b>(db: Database, env: &Env<'a, 'b>, rs: &RowSet, q: int, i: int, p: int, k: usize,
    col: usize, m: &MRel<'a>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, rs),
        0 <= q < rs.n,
        key_src(env, i, p, k, col, m),
        rs.ids@[k as int]@[q] != NULL_ID,
    ensures
        rs.ids@[k as int]@[q] < m.len,
        i < qrow(db, env, rs, q).len(),
        qrow(db, env, rs, q)[i] == m.cols@[col as int]@[rs.ids@[k as int]@[q] as int]@,
{
    reveal(qrow);
    let tup = src_tuple(rs, q);
    let inputs = env.inputs@;
    assert(tuple_ok(db, inputs, tup));
    crate::agent::relations::inputs_and_tuples::lemma_tuple_row_k(db, inputs, tup, inputs.len());
    assert(posmap_ok(env.posmap@, inputs));
    let (k2, c2) = env.posmap@[p];
    assert(k2 == k && c2 == col);
    assert(k < inputs.len() && col < input_width(&inputs[k as int]));
    assert(p == prefix_width(inputs, k as nat) + col);
    let id = tup[k as int];
    assert(id == rs.ids@[k as int]@[q]);
    assert(input_wf(db, &inputs[k as int]));
    assert(id < input_len(db, &inputs[k as int]));
    let row = tuple_row(db, inputs, tup);
    assert(row[p] == slot_row(db, &inputs[k as int], id)[col as int]);
    assert(slot_row(db, &inputs[k as int], id) == mrel_rows(m)[id as int]);
    assert(mrel_rows(m)[id as int] == mrel_row(m, id as int));
    assert(src_rows(db, inputs, rs)[q] == row);
    assert(row.len() == env.posmap@.len());
    assert(svals_view(env.ctx@).len() == env.ctx@.len());
    assert(qrow(db, env, rs, q)[i] == row[p]);
}

pub proof fn lemma_row_input(db: Database, env: Row, kv: Seq<Expr>, av: Seq<Agg>, i: nat, x: int)
    requires
        kv == seq![Expr::Col(i)],
        all_star(av),
        i < env.len(),
        env[i as int] == Val::Int(x),
    ensures
        group_input(db, env, kv, av) == Ok::<(Row, Row), SqlError>((ikey(x), null_args(av.len() as int))),
{
    lemma_eval_exprs_step(db, env, kv);
    assert(kv.drop_last() =~= Seq::<Expr>::empty());
    lemma_eval_exprs_empty(db, env);
    assert(kv.last() == Expr::Col(i));
    assert(Seq::<Val>::empty().push(Val::Int(x)) =~= ikey(x));
    let rs = agg_arg_results(db, env, av);
    lemma_agg_arg_results_index(db, env, av);
    assert forall|j: int| 0 <= j < rs.len() implies #[trigger] rs[j] == Ok::<Val, SqlError>(null_args(av.len() as int)[j]) by {
        assert(av[j] == Agg::CountStar);
    }
    lemma_collect_all(rs, null_args(av.len() as int));
}

pub proof fn lemma_ikey_nd(x: int, y: int)
    ensures row_not_distinct(ikey(x), ikey(y)) == (x == y),
{
    crate::bridge::equality::lemma_val_not_distinct_structural(Val::Int(x), Val::Int(y));
    if x == y {
        assert(val_not_distinct(ikey(x)[0], ikey(y)[0]));
    } else {
        assert(!val_not_distinct(ikey(x)[0], ikey(y)[0]));
    }
}

/// The per-row facts of the list: keys `ikey`, NULL arguments, every group input succeeding.
#[verifier::opaque]
pub open spec fn rows_keyed<'a, 'b>(db: Database, env: &Env<'a, 'b>, rs: &RowSet, kv: Seq<Expr>, av: Seq<Agg>, i: int,
    lo: int, hi: int) -> bool {
    let c = svals_view(env.ctx@);
    let rows = src_rows(db, env.inputs@, rs);
    forall|q: int| 0 <= q < rs.n ==> {
        &&& #[trigger] keys_of(db, c, rows, kv, av)[q] == ikey(qrow(db, env, rs, q)[i]->Int_0)
        &&& gargs_of(db, c, rows, kv, av)[q] == null_args(av.len() as int)
        &&& group_input(db, c + rows[q], kv, av) is Ok
        &&& lo <= qrow(db, env, rs, q)[i]->Int_0 <= hi
    }
}

pub proof fn lemma_rows_keyed<'a, 'b>(db: Database, env: &Env<'a, 'b>, rs: &RowSet, kv: Seq<Expr>, av: Seq<Agg>, i: int,
    lo: int, hi: int)
    requires
        kv == seq![Expr::Col(i as nat)],
        i >= 0,
        all_star(av),
        forall|q: int| 0 <= q < rs.n ==> #[trigger] key_in(db, env, rs, i, q, lo, hi),
    ensures
        rows_keyed(db, env, rs, kv, av, i, lo, hi),
        kso(db, env, rs, kv, av).len() == rs.n,
        argso(db, env, rs, kv, av).len() == rs.n,
{
    reveal(kso);
    reveal(argso);
    let c = svals_view(env.ctx@);
    let rows = src_rows(db, env.inputs@, rs);
    reveal(rows_keyed);
    assert forall|q: int| 0 <= q < rs.n implies {
        &&& #[trigger] keys_of(db, c, rows, kv, av)[q] == ikey(qrow(db, env, rs, q)[i]->Int_0)
        &&& gargs_of(db, c, rows, kv, av)[q] == null_args(av.len() as int)
        &&& group_input(db, c + rows[q], kv, av) is Ok
        &&& lo <= qrow(db, env, rs, q)[i]->Int_0 <= hi
    } by {
        assert(key_in(db, env, rs, i, q, lo, hi));
        let x = qrow(db, env, rs, q)[i]->Int_0;
        reveal(qrow);
        assert(qrow(db, env, rs, q) == c + rows[q]);
        lemma_row_input(db, c + rows[q], kv, av, i as nat, x);
        assert(keys_of(db, c, rows, kv, av)[q] == group_key(db, c, kv, av)(rows[q]));
        assert(gargs_of(db, c, rows, kv, av)[q] == group_args(db, c, kv, av)(rows[q]));
    }
}


pub proof fn lemma_keyed_at<'a, 'b>(db: Database, env: &Env<'a, 'b>, rs: &RowSet, kv: Seq<Expr>, av: Seq<Agg>, i: int,
    lo: int, hi: int, q: int)
    requires rows_keyed(db, env, rs, kv, av, i, lo, hi), 0 <= q < rs.n,
    ensures
        kso(db, env, rs, kv, av)[q] == ikey(xq(db, env, rs, i, q)),
        lo <= xq(db, env, rs, i, q) <= hi,
{
    reveal(rows_keyed);
    reveal(kso);
    let ks = keys_of(db, svals_view(env.ctx@), src_rows(db, env.inputs@, rs), kv, av);
    assert(ks[q] == ikey(qrow(db, env, rs, q)[i]->Int_0));
    assert(lo <= qrow(db, env, rs, q)[i]->Int_0 <= hi);
}

#[verifier::opaque]
pub open spec fn kso<'a, 'b>(db: Database, env: &Env<'a, 'b>, rs: &RowSet, kv: Seq<Expr>, av: Seq<Agg>) -> Seq<Row> {
    keys_of(db, svals_view(env.ctx@), src_rows(db, env.inputs@, rs), kv, av)
}

#[verifier::opaque]
pub open spec fn argso<'a, 'b>(db: Database, env: &Env<'a, 'b>, rs: &RowSet, kv: Seq<Expr>, av: Seq<Agg>) -> Seq<Row> {
    gargs_of(db, svals_view(env.ctx@), src_rows(db, env.inputs@, rs), kv, av)
}

/// The key of tuple `q` (an integer by `key_in`).
pub open spec fn xq<'a, 'b>(db: Database, env: &Env<'a, 'b>, rs: &RowSet, i: int, q: int) -> int {
    qrow(db, env, rs, q)[i]->Int_0
}

#[verifier::opaque]
pub open spec fn counts_ok(cnt: Seq<u32>, ks: Seq<Row>, args: Seq<Row>, lo: int, r: int) -> bool {
    forall|d: int| 0 <= d < cnt.len() ==> (#[trigger] cnt[d]) as int == group_members(ks.take(r), args.take(r), ikey(lo + d)).len()
}

/// Pass 1: every listed tuple holds a row of input `k` whose key is an integer; the range of the keys (`None`: a
/// NULL-padded tuple or a key that is not an integer).
fn key_range<'a, 'b>(env: &Env<'a, 'b>, rs: &RowSet, ids: &Vec<u32>, vals: &Vec<SVal<'a>>, i: usize, p: usize, k: usize,
    col: usize, m: &MRel<'a>, Ghost(db): Ghost<Database>) -> (r: Option<(i64, i64)>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, rs),
        key_src(env, i as int, p as int, k, col, m),
        ids@ == rs.ids@[k as int]@,
        vals@ == m.cols@[col as int]@,
    ensures
        r matches Some((lo, hi)) ==> lo <= hi
            && forall|q: int| 0 <= q < rs.n ==> #[trigger] key_in(db, env, rs, i as int, q, lo as int, hi as int),
{
    let n = rs.n;
    if n == 0 {
        return None;
    }
    proof {
        assert(rs.ids@[k as int]@.len() == n);
        assert(m.cols@[col as int]@.len() == m.len);
    }
    let mut lo: i64 = i64::MAX;
    let mut hi: i64 = i64::MIN;
    let mut r: usize = 0;
    while r < n
        invariant
            env_ok(env, db),
            rowset_wf(db, env.inputs@, rs),
            key_src(env, i as int, p as int, k, col, m),
            ids@ == rs.ids@[k as int]@,
            vals@ == m.cols@[col as int]@,
            vals@.len() == m.len,
            n == rs.n,
            ids@.len() == n,
            r <= n,
            r > 0 ==> lo <= hi,
            forall|q: int| 0 <= q < r ==> #[trigger] key_in(db, env, rs, i as int, q, lo as int, hi as int),
        decreases n - r,
    {
        let id = ids[r];
        if id == NULL_ID {
            return None;
        }
        proof {
            lemma_mat_val(db, env, rs, r as int, i as int, p as int, k, col, m);
        }
        let x = match vals[id as usize] {
            SVal::Int(x) => x,
            _ => {
                return None;
            },
        };
        let ghost (lo0, hi0) = (lo, hi);
        if x < lo {
            lo = x;
        }
        if x > hi {
            hi = x;
        }
        proof {
            assert forall|q: int| 0 <= q < r + 1 implies #[trigger] key_in(db, env, rs, i as int, q, lo as int, hi as int) by {
                if q < r {
                    assert(key_in(db, env, rs, i as int, q, lo0 as int, hi0 as int));
                }
            }
        }
        r = r + 1;
    }
    Some((lo, hi))
}

proof fn lemma_count_step(c0: Seq<u32>, c1: Seq<u32>, ks: Seq<Row>, args: Seq<Row>, lo: int, r: int, xr: int, dx: int)
    requires
        counts_ok(c0, ks, args, lo, r),
        0 <= r < ks.len(),
        ks.len() == args.len(),
        ks[r] == ikey(xr),
        dx == xr - lo,
        0 <= dx < c0.len(),
        c0[dx] < u32::MAX,
        c1 == c0.update(dx, (c0[dx] + 1) as u32),
    ensures
        counts_ok(c1, ks, args, lo, r + 1),
{
    reveal(counts_ok);
    assert forall|d: int| 0 <= d < c1.len() implies (#[trigger] c1[d]) as int == group_members(ks.take(r + 1), args.take(r + 1), ikey(lo + d)).len() by {
        lemma_members_step(ks, args, r, ikey(lo + d));
        lemma_ikey_nd(xr, lo + d);
        assert(c0[d] as int == group_members(ks.take(r), args.take(r), ikey(lo + d)).len());
        if d != dx {
            assert(xr != lo + d);
        }
    }
}

/// Pass 2: the members of every key value of `lo ..= hi`, counted (`None`: a count overflow).
#[verifier::spinoff_prover]
fn count_keys<'a, 'b>(env: &Env<'a, 'b>, rs: &RowSet, ids: &Vec<u32>, vals: &Vec<SVal<'a>>, i: usize, p: usize, k: usize,
    col: usize, m: &MRel<'a>, lo: i64, hi: i64, Ghost(db): Ghost<Database>, Ghost(kv): Ghost<Seq<Expr>>,
    Ghost(av): Ghost<Seq<Agg>>) -> (r: Option<Vec<u32>>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, rs),
        key_src(env, i as int, p as int, k, col, m),
        ids@ == rs.ids@[k as int]@,
        vals@ == m.cols@[col as int]@,
        lo <= hi,
        hi - lo < MAT_SPAN,
        rows_keyed(db, env, rs, kv, av, i as int, lo as int, hi as int),
        kso(db, env, rs, kv, av).len() == rs.n,
        argso(db, env, rs, kv, av).len() == rs.n,
    ensures
        r matches Some(cnt) ==> {
            &&& cnt@.len() == hi - lo + 1
            &&& counts_ok(cnt@, kso(db, env, rs, kv, av), argso(db, env, rs, kv, av), lo as int, rs.n as int)
            &&& forall|q: int| 0 <= q < rs.n ==> #[trigger] cnt@[xq(db, env, rs, i as int, q) - lo] > 0
        },
{
    let ghost ks = kso(db, env, rs, kv, av);
    let ghost args = argso(db, env, rs, kv, av);
    let ghost loi = lo as int;
    let n = rs.n;
    proof {
        assert(rs.ids@[k as int]@.len() == n);
        assert(m.cols@[col as int]@.len() == m.len);
    }
    let span = (hi - lo) as usize + 1;
    let mut cnt: Vec<u32> = crate::gendb_entry::work::filled(span, 0u32);
    proof {
        reveal(counts_ok);
        assert forall|d: int| 0 <= d < span implies (#[trigger] cnt@[d]) as int == group_members(ks.take(0), args.take(0), ikey(loi + d)).len() by {
            lemma_members_none(ks, args, 0, ikey(loi + d));
        }
        assert(counts_ok(cnt@, ks, args, loi, 0));
    }
    let mut r: usize = 0;
    while r < n
        invariant
            env_ok(env, db),
            rowset_wf(db, env.inputs@, rs),
            key_src(env, i as int, p as int, k, col, m),
            ids@ == rs.ids@[k as int]@,
            vals@ == m.cols@[col as int]@,
            vals@.len() == m.len,
            n == rs.n,
            ids@.len() == n,
            loi == lo as int,
            lo <= hi,
            hi - lo < MAT_SPAN,
            span == hi - lo + 1,
            rows_keyed(db, env, rs, kv, av, i as int, lo as int, hi as int),
            ks == kso(db, env, rs, kv, av),
            args == argso(db, env, rs, kv, av),
            ks.len() == n,
            args.len() == n,
            r <= n,
            cnt@.len() == span,
            counts_ok(cnt@, ks, args, loi, r as int),
            forall|q: int| 0 <= q < r ==> #[trigger] cnt@[xq(db, env, rs, i as int, q) - loi] > 0,
        decreases n - r,
    {
        let id = ids[r];
        if id == NULL_ID {
            return None;
        }
        proof {
            lemma_mat_val(db, env, rs, r as int, i as int, p as int, k, col, m);
            lemma_keyed_at(db, env, rs, kv, av, i as int, lo as int, hi as int, r as int);
            assert(ks[r as int] == ikey(xq(db, env, rs, i as int, r as int)));
        }
        let x = match vals[id as usize] {
            SVal::Int(x) => x,
            _ => {
                return None;
            },
        };
        let ghost xr = x as int;
        proof {
            assert(xr == xq(db, env, rs, i as int, r as int));
            assert(ks[r as int] == ikey(xr));
        }
        if x < lo || x > hi {
            return None;
        }
        let dx = (x - lo) as usize;
        let ghost c0 = cnt@;
        let cur = cnt[dx];
        if cur >= u32::MAX - 1 {
            return None;
        }
        cnt.set(dx, cur + 1);
        proof {
            lemma_count_step(c0, cnt@, ks, args, loi, r as int, xr, dx as int);
            assert forall|q: int| 0 <= q < r + 1 implies #[trigger] cnt@[xq(db, env, rs, i as int, q) - loi] > 0 by {
                if q < r {
                    assert(c0[xq(db, env, rs, i as int, q) - loi] > 0);
                }
            }
        }
        r = r + 1;
    }
    Some(cnt)
}

/// The present key values of the counts, increasing: per output row its offset `dsel[o]`, key value and count.
pub open spec fn present_ok<'a>(cnt: Seq<u32>, lo: int, kcol: Seq<SVal<'a>>, ccol: Seq<SVal<'a>>, outkeys: Seq<Row>,
    dsel: Seq<int>, d: int) -> bool {
    &&& kcol.len() == outkeys.len()
    &&& ccol.len() == outkeys.len()
    &&& dsel.len() == outkeys.len()
    &&& outkeys.len() <= d
    &&& forall|o: int| 0 <= o < outkeys.len() ==> 0 <= #[trigger] dsel[o] < d
    &&& forall|o1: int, o2: int| 0 <= o1 < o2 < outkeys.len() ==> #[trigger] dsel[o1] < #[trigger] dsel[o2]
    &&& forall|o: int| 0 <= o < outkeys.len() ==> #[trigger] outkeys[o] == ikey(lo + dsel[o])
    &&& forall|o: int| 0 <= o < outkeys.len() ==> (#[trigger] kcol[o])@ == Val::Int(lo + dsel[o])
    &&& forall|o: int| 0 <= o < outkeys.len() ==> (#[trigger] ccol[o])@ == Val::Int(cnt[dsel[o]] as int)
    &&& forall|o: int| 0 <= o < outkeys.len() ==> cnt[#[trigger] dsel[o]] > 0
    &&& forall|d2: int| 0 <= d2 < d && #[trigger] cnt[d2] > 0 ==> outkeys.contains(ikey(lo + d2))
}

fn present_keys<'a>(cnt: &Vec<u32>, lo: i64, hi: i64) -> (r: (Vec<SVal<'a>>, Vec<SVal<'a>>, Ghost<Seq<Row>>, Ghost<Seq<int>>))
    requires
        cnt@.len() == hi - lo + 1,
        lo <= hi,
        hi - lo < MAT_SPAN,
    ensures
        present_ok(cnt@, lo as int, r.0@, r.1@, r.2@, r.3@, cnt@.len() as int),
{
    let span = cnt.len();
    let ghost loi = lo as int;
    let mut kcol: Vec<SVal<'a>> = Vec::new();
    let mut ccol: Vec<SVal<'a>> = Vec::new();
    let ghost mut outkeys: Seq<Row> = Seq::empty();
    let ghost mut dsel: Seq<int> = Seq::empty();
    let mut d: usize = 0;
    while d < span
        invariant
            span == cnt@.len(),
            span == hi - lo + 1,
            loi == lo as int,
            hi - lo < MAT_SPAN,
            d <= span,
            present_ok(cnt@, loi, kcol@, ccol@, outkeys, dsel, d as int),
        decreases span - d,
    {
        let cv = cnt[d];
        let ghost (k0, c0, o0, s0) = (kcol@, ccol@, outkeys, dsel);
        if cv > 0 {
            kcol.push(SVal::Int(lo + d as i64));
            ccol.push(SVal::Int(cv as i64));
            proof {
                outkeys = outkeys.push(ikey(loi + d));
                dsel = dsel.push(d as int);
            }
        }
        proof {
            let len0 = o0.len();
            assert forall|o: int| 0 <= o < len0 implies #[trigger] outkeys[o] == o0[o] && dsel[o] == s0[o]
                && kcol@[o] == k0[o] && ccol@[o] == c0[o] by {}
            assert forall|d2: int| 0 <= d2 < d + 1 && #[trigger] cnt@[d2] > 0 implies outkeys.contains(ikey(loi + d2)) by {
                if d2 == d {
                    assert(outkeys[len0 as int] == ikey(loi + d2));
                } else {
                    assert(o0.contains(ikey(loi + d2)));
                    let w = choose|w: int| 0 <= w < o0.len() && o0[w] == ikey(loi + d2);
                    assert(outkeys[w] == ikey(loi + d2));
                }
            }
            assert(present_ok(cnt@, loi, kcol@, ccol@, outkeys, dsel, d + 1));
        }
        d = d + 1;
    }
    (kcol, ccol, Ghost(outkeys), Ghost(dsel))
}

#[verifier::spinoff_prover]
pub proof fn lemma_mat_link<'a, 'b>(db: Database, env: &Env<'a, 'b>, rs: &RowSet, input: Query, kv: Seq<Expr>, av: Seq<Agg>,
    i: int, lo: int, hi: int, cnt: Seq<u32>, kcol: Seq<SVal<'a>>, ccol: Seq<SVal<'a>>, outkeys: Seq<Row>, dsel: Seq<int>,
    out: &MRel<'a>)
    requires
        bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, rs)),
        kv == seq![Expr::Col(i as nat)],
        all_star(av),
        lo <= hi,
        hi - lo < MAT_SPAN,
        rows_keyed(db, env, rs, kv, av, i, lo, hi),
        kso(db, env, rs, kv, av).len() == rs.n,
        argso(db, env, rs, kv, av).len() == rs.n,
        cnt.len() == hi - lo + 1,
        counts_ok(cnt, kso(db, env, rs, kv, av), argso(db, env, rs, kv, av), lo, rs.n as int),
        forall|q: int| 0 <= q < rs.n ==> #[trigger] cnt[xq(db, env, rs, i, q) - lo] > 0,
        present_ok(cnt, lo, kcol, ccol, outkeys, dsel, cnt.len() as int),
        out.width == 1 + av.len(),
        out.len == outkeys.len(),
        out.cols@.len() == out.width,
        forall|q: int| 0 <= q < out.width ==> (#[trigger] out.cols@[q])@.len() == out.len,
        out.cols@[0]@ == kcol,
        forall|q: int| 1 <= q < out.width ==> #[trigger] out.cols@[q]@ == ccol,
    ensures
        mrel_wf(out),
        bag_ok(db, svals_view(env.ctx@), Query::GroupBy { keys: kv, aggs: av, input: Box::new(input) }, mrel_rows(out)),
{
    reveal(rows_keyed);
    reveal(counts_ok);
    reveal(kso);
    reveal(argso);
    let c = svals_view(env.ctx@);
    let rows = src_rows(db, env.inputs@, rs);
    let ks = kso(db, env, rs, kv, av);
    let args = argso(db, env, rs, kv, av);
    let n = rs.n as int;
    assert(ks.take(n) =~= ks);
    assert(args.take(n) =~= args);
    // the output key rows: distinct, keys of rows, and every row's key
    assert(outkeys.no_duplicates()) by {
        assert forall|o1: int, o2: int| 0 <= o1 < outkeys.len() && 0 <= o2 < outkeys.len() && o1 != o2 implies
            outkeys[o1] != outkeys[o2] by {
            if o1 < o2 {
                assert(dsel[o1] < dsel[o2]);
            } else {
                assert(dsel[o2] < dsel[o1]);
            }
            assert(outkeys[o1] == ikey(lo + dsel[o1]));
            assert(outkeys[o2] == ikey(lo + dsel[o2]));
            assert(outkeys[o1][0] != outkeys[o2][0]);
        }
    }
    assert forall|o: int| 0 <= o < outkeys.len() implies ks.contains(#[trigger] outkeys[o]) by {
        let dd = dsel[o];
        assert(cnt[dd] > 0);
        assert(outkeys[o] == ikey(lo + dd));
        assert(cnt[dd] as int == group_members(ks.take(n), args.take(n), ikey(lo + dd)).len());
        if !ks.contains(outkeys[o]) {
            assert forall|q: int| 0 <= q < n implies !row_not_distinct(#[trigger] ks[q], outkeys[o]) by {
                let x = xq(db, env, rs, i, q);
                assert(ks[q] == ikey(x));
                lemma_ikey_nd(x, lo + dd);
                if x == lo + dd {
                    assert(ks[q] == outkeys[o]);
                }
            }
            lemma_members_none(ks, args, n, outkeys[o]);
        }
    }
    assert forall|q: int| 0 <= q < n implies outkeys.contains(#[trigger] ks[q]) by {
        let x = xq(db, env, rs, i, q);
        assert(ks[q] == ikey(x));
        assert(lo <= x <= hi);
        assert(cnt[x - lo] > 0);
        assert(outkeys.contains(ikey(lo + (x - lo))));
        assert(lo + (x - lo) == x);
    }
    // the key tags: every key an integer
    let tags = seq![(2u8, 0u32)];
    assert forall|q: int| 0 <= q < n implies (#[trigger] ks[q]).len() == tags.len() by {
        assert(ks[q] == ikey(xq(db, env, rs, i, q)));
    }
    assert forall|q: int, pp: int| 0 <= q < n && 0 <= pp < tags.len() implies has_tag(#[trigger] ks[q][pp], tags[pp]) by {
        assert(ks[q] == ikey(xq(db, env, rs, i, q)));
        assert(pp == 0);
        assert(vtag(ks[q][pp]) == (2int, 0int));
        assert(tag_view(tags[pp]) == (2int, 0int));
    }
    assert(rows_tagged(ks, n, tags));
    assert forall|q: int| 0 <= q < rows.len() implies #[trigger] group_input(db, c + rows[q], kv, av) is Ok by {
        assert(ks[q] == ks[q]);
    }
    // the output relation: keys, then the counts
    let na = av.len() as int;
    assert(out.len < NULL_ID) by {
        assert(outkeys.len() <= cnt.len());
    }
    assert forall|q: int, o: int| 0 <= q < out.width && 0 <= o < out.len implies sval_ok(#[trigger] out.cols@[q]@[o]) by {
        if q == 0 {
            assert(out.cols@[q]@[o] == kcol[o]);
            assert(kcol[o]@ == Val::Int(lo + dsel[o]));
        } else {
            assert(out.cols@[q]@[o] == ccol[o]);
            assert(ccol[o]@ == Val::Int(cnt[dsel[o]] as int));
        }
    }
    assert(mrel_wf(out));
    assert forall|o: int| 0 <= o < outkeys.len() implies (#[trigger] outkeys[o]).len() == 1 by {
        assert(outkeys[o] == ikey(lo + dsel[o]));
    }
    assert forall|pp: int, o: int| 0 <= pp < 1 && 0 <= o < outkeys.len() implies (#[trigger] out.cols@[pp]@[o])@ == outkeys[o][pp] by {
        assert(pp == 0);
        assert(out.cols@[0]@[o] == kcol[o]);
        assert(outkeys[o] == ikey(lo + dsel[o]));
    }
    assert forall|jj: int, o: int| 0 <= jj < av.len() && 0 <= o < outkeys.len() implies
        agg_value(av[jj], gcol_of(ks, args, outkeys, n)(o, jj)) == Ok::<Val, SqlError>((#[trigger] out.cols@[1 + jj]@[o])@) by {
        let mem = group_members(ks.take(n), args.take(n), outkeys[o]);
        assert(outkeys[o] == ikey(lo + dsel[o]));
        assert(cnt[dsel[o]] as int == mem.len());
        assert(av[jj] == Agg::CountStar);
        assert(gcol_of(ks, args, outkeys, n)(o, jj) == column(mem, jj));
        assert(column(mem, jj).len() == mem.len());
        assert(out.cols@[1 + jj]@ == ccol);
        assert(int_in_range(IntKind::Int8, mem.len() as int));
    }
    lemma_out_rows(out, outkeys, av, ks, args, n, 1);
    assert forall|o: int| 0 <= o < outkeys.len() implies #[trigger] aggs_order_free(av, group_members(ks, args, outkeys[o])) by {
        assert forall|jj: int| 0 <= jj < av.len() implies #[trigger] agg_order_free(av[jj], column(group_members(ks, args, outkeys[o]), jj)) by {
            assert(av[jj] == Agg::CountStar);
        }
    }
    let aggrows = Seq::new(outkeys.len(), |o: int| agg_tail(out, 1, na, o));
    lemma_group_link(db, c, rows, input, kv, av, tags, outkeys, aggrows, mrel_rows(out));
}

/// `GROUP BY keys` with `aggs` over the tuple list when the one key is a column of a materialized input holding
/// integers of a range below `MAT_SPAN` on every listed tuple, and every aggregate is COUNT(*) (`None`: not this
/// shape, an empty list, a NULL-padded tuple, a key that is not an integer, a wider range, or a count overflow).
pub fn mat_count_group<'a, 'b>(env: &Env<'a, 'b>, rs: &RowSet, keys: &Vec<EExpr>, aggs: &'a Vec<EAgg>,
    Ghost(db): Ghost<Database>, Ghost(input): Ghost<Query>) -> (r: Option<MRel<'a>>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, rs),
        bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, rs)),
    ensures
        r matches Some(m) ==> mrel_wf(&m) && m.width == keys@.len() + aggs@.len()
            && bag_ok(db, svals_view(env.ctx@), Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@), input: Box::new(input) }, mrel_rows(&m)),
{
    let ghost kv = view_exprs(keys@);
    let ghost av = view_aggs(aggs@);
    proof {
        crate::exec::ast::lemma_view_exprs_index(keys@);
        crate::exec::ast::lemma_view_aggs_index(aggs@);
    }
    if keys.len() != 1 {
        return None;
    }
    let i = match &keys[0] {
        EExpr::Col(i) => *i,
        _ => {
            return None;
        },
    };
    proof {
        assert(kv =~= seq![Expr::Col(i as nat)]);
    }
    let na = aggs.len();
    let mut j: usize = 0;
    while j < na
        invariant
            na == aggs@.len(),
            av == view_aggs(aggs@),
            av.len() == na,
            j <= na,
            forall|j2: int| 0 <= j2 < j ==> #[trigger] av[j2] == Agg::CountStar,
        decreases na - j,
    {
        match &aggs[j] {
            EAgg::CountStar => {},
            _ => {
                return None;
            },
        }
        j = j + 1;
    }
    let nc = env.ctx.len();
    if i < nc || na >= 0x1_0000 {
        return None;
    }
    let p = i - nc;
    if p >= env.posmap.len() {
        return None;
    }
    let (k, col) = env.posmap[p];
    proof {
        assert(env.posmap@[p as int] == (k, col));
        assert(posmap_ok(env.posmap@, env.inputs@));
        assert(k < env.inputs@.len() && col < input_width(&env.inputs@[k as int]));
    }
    let mr: &MRel<'a> = match &env.inputs[k] {
        Input::Mat(m) => m,
        _ => {
            return None;
        },
    };
    proof {
        assert(input_wf(db, &env.inputs@[k as int]));
        assert(key_src(env, i as int, p as int, k, col, mr));
    }
    let ids: &Vec<u32> = &rs.ids[k];
    let vals: &Vec<SVal<'a>> = &mr.cols[col];
    let (lo, hi) = key_range(env, rs, ids, vals, i, p, k, col, mr, Ghost(db))?;
    if (hi as i128) - (lo as i128) >= MAT_SPAN as i128 {
        return None;
    }
    proof {
        lemma_rows_keyed(db, env, rs, kv, av, i as int, lo as int, hi as int);
    }
    let cnt = count_keys(env, rs, ids, vals, i, p, k, col, mr, lo, hi, Ghost(db), Ghost(kv), Ghost(av))?;
    let (kcol, ccol, Ghost(outkeys), Ghost(dsel)) = present_keys(&cnt, lo, hi);
    let m = kcol.len();
    let ghost kc = kcol@;
    let mut cols: Vec<Vec<SVal<'a>>> = Vec::new();
    cols.push(kcol);
    let mut j: usize = 0;
    while j < na
        invariant
            j <= na,
            cols@.len() == 1 + j,
            cols@[0]@ == kc,
            cols@[0]@.len() == m,
            forall|q: int| 0 <= q < 1 + j ==> (#[trigger] cols@[q])@.len() == m,
            forall|q: int| 1 <= q < 1 + j ==> #[trigger] cols@[q]@ == ccol@,
            ccol@.len() == m,
        decreases na - j,
    {
        let ghost before = cols@;
        cols.push(ccol.clone());
        proof {
            assert(cols@[0] == before[0]);
            assert forall|q: int| 1 <= q < 2 + j implies #[trigger] cols@[q]@ == ccol@ by {
                if q < 1 + j {
                    assert(cols@[q] == before[q]);
                }
            }
            assert forall|q: int| 0 <= q < 2 + j implies (#[trigger] cols@[q])@.len() == m by {
                if q < 1 + j {
                    assert(cols@[q] == before[q]);
                }
            }
        }
        j = j + 1;
    }
    let out = MRel { width: 1 + na, len: m, cols };
    proof {
        assert(all_star(av));
        lemma_mat_link(db, env, rs, input, kv, av, i as int, lo as int, hi as int, cnt@, kc, ccol@, outkeys, dsel, &out);
    }
    Some(out)
}

// ------------------------------------------------------------------------------- over integer values of rows

/// The per-row facts of a row list whose key position holds the integers `vals`: keys `ikey`, NULL arguments,
/// every group input succeeding, every value inside `lo ..= hi`.
#[verifier::opaque]
pub open spec fn vrows_keyed(db: Database, c: Row, rows: Seq<Row>, kv: Seq<Expr>, av: Seq<Agg>, vals: Seq<i64>, lo: int,
    hi: int) -> bool {
    forall|q: int| 0 <= q < rows.len() ==> {
        &&& #[trigger] keys_of(db, c, rows, kv, av)[q] == ikey(vals[q] as int)
        &&& gargs_of(db, c, rows, kv, av)[q] == null_args(av.len() as int)
        &&& group_input(db, c + rows[q], kv, av) is Ok
        &&& lo <= vals[q] <= hi
    }
}

pub proof fn lemma_vrows_keyed(db: Database, c: Row, rows: Seq<Row>, kv: Seq<Expr>, av: Seq<Agg>, vals: Seq<i64>, p: int,
    lo: int, hi: int)
    requires
        kv == seq![Expr::Col((c.len() + p) as nat)],
        p >= 0,
        all_star(av),
        vals_col(rows, p, vals),
        forall|q: int| 0 <= q < vals.len() ==> lo <= #[trigger] vals[q] <= hi,
    ensures
        vrows_keyed(db, c, rows, kv, av, vals, lo, hi),
{
    reveal(vrows_keyed);
    let i = c.len() + p;
    assert forall|q: int| 0 <= q < rows.len() implies {
        &&& #[trigger] keys_of(db, c, rows, kv, av)[q] == ikey(vals[q] as int)
        &&& gargs_of(db, c, rows, kv, av)[q] == null_args(av.len() as int)
        &&& group_input(db, c + rows[q], kv, av) is Ok
        &&& lo <= vals[q] <= hi
    } by {
        assert(p < rows[q].len() && rows[q][p] == Val::Int(vals[q] as int));
        assert((c + rows[q])[i] == rows[q][p]);
        lemma_row_input(db, c + rows[q], kv, av, i as nat, vals[q] as int);
        assert(keys_of(db, c, rows, kv, av)[q] == group_key(db, c, kv, av)(rows[q]));
        assert(gargs_of(db, c, rows, kv, av)[q] == group_args(db, c, kv, av)(rows[q]));
        assert(lo <= vals[q] <= hi);
    }
}

fn vals_range(vals: &Vec<i64>) -> (r: Option<(i64, i64)>)
    ensures
        r matches Some((lo, hi)) ==> lo <= hi && forall|q: int| 0 <= q < vals@.len() ==> lo <= #[trigger] vals@[q] <= hi,
{
    let n = vals.len();
    if n == 0 {
        return None;
    }
    let mut lo: i64 = vals[0];
    let mut hi: i64 = vals[0];
    let mut r: usize = 1;
    while r < n
        invariant
            n == vals@.len(),
            1 <= r <= n,
            lo <= hi,
            forall|q: int| 0 <= q < r ==> lo <= #[trigger] vals@[q] <= hi,
        decreases n - r,
    {
        let x = vals[r];
        if x < lo {
            lo = x;
        }
        if x > hi {
            hi = x;
        }
        r = r + 1;
    }
    Some((lo, hi))
}

fn vals_counts(vals: &Vec<i64>, lo: i64, hi: i64, Ghost(ks): Ghost<Seq<Row>>, Ghost(args): Ghost<Seq<Row>>)
    -> (r: Option<Vec<u32>>)
    requires
        lo <= hi,
        hi - lo < MAT_SPAN,
        ks.len() == vals@.len(),
        args.len() == vals@.len(),
        forall|q: int| 0 <= q < vals@.len() ==> #[trigger] ks[q] == ikey(vals@[q] as int) && lo <= vals@[q] <= hi,
    ensures
        r matches Some(cnt) ==> {
            &&& cnt@.len() == hi - lo + 1
            &&& counts_ok(cnt@, ks, args, lo as int, vals@.len() as int)
            &&& forall|q: int| 0 <= q < vals@.len() ==> #[trigger] cnt@[vals@[q] - lo] > 0
        },
{
    let ghost loi = lo as int;
    let n = vals.len();
    let span = (hi - lo) as usize + 1;
    let mut cnt: Vec<u32> = crate::gendb_entry::work::filled(span, 0u32);
    proof {
        reveal(counts_ok);
        assert forall|d: int| 0 <= d < span implies (#[trigger] cnt@[d]) as int == group_members(ks.take(0), args.take(0), ikey(loi + d)).len() by {
            lemma_members_none(ks, args, 0, ikey(loi + d));
        }
    }
    let mut r: usize = 0;
    while r < n
        invariant
            n == vals@.len(),
            loi == lo as int,
            lo <= hi,
            hi - lo < MAT_SPAN,
            span == hi - lo + 1,
            ks.len() == n,
            args.len() == n,
            forall|q: int| 0 <= q < n ==> #[trigger] ks[q] == ikey(vals@[q] as int) && lo <= vals@[q] <= hi,
            r <= n,
            cnt@.len() == span,
            counts_ok(cnt@, ks, args, loi, r as int),
            forall|q: int| 0 <= q < r ==> #[trigger] cnt@[vals@[q] - loi] > 0,
        decreases n - r,
    {
        let x = vals[r];
        proof {
            assert(ks[r as int] == ikey(x as int));
        }
        let dx = (x - lo) as usize;
        let ghost c0 = cnt@;
        let cur = cnt[dx];
        if cur >= u32::MAX - 1 {
            return None;
        }
        cnt.set(dx, cur + 1);
        proof {
            lemma_count_step(c0, cnt@, ks, args, loi, r as int, x as int, dx as int);
            assert forall|q: int| 0 <= q < r + 1 implies #[trigger] cnt@[vals@[q] - loi] > 0 by {
                if q < r {
                    assert(c0[vals@[q] - loi] > 0);
                }
            }
        }
        r = r + 1;
    }
    Some(cnt)
}

#[verifier::spinoff_prover]
pub proof fn lemma_vals_keys<'a>(db: Database, c: Row, rows: Seq<Row>, kv: Seq<Expr>, av: Seq<Agg>,
    vals: Seq<i64>, lo: int, hi: int, cnt: Seq<u32>, kcol: Seq<SVal<'a>>, ccol: Seq<SVal<'a>>, outkeys: Seq<Row>,
    dsel: Seq<int>)
    requires
        lo <= hi,
        vals.len() == rows.len(),
        vrows_keyed(db, c, rows, kv, av, vals, lo, hi),
        cnt.len() == hi - lo + 1,
        counts_ok(cnt, keys_of(db, c, rows, kv, av), gargs_of(db, c, rows, kv, av), lo, rows.len() as int),
        forall|q: int| 0 <= q < rows.len() ==> #[trigger] cnt[vals[q] - lo] > 0,
        present_ok(cnt, lo, kcol, ccol, outkeys, dsel, cnt.len() as int),
    ensures
        ({
            let ks = keys_of(db, c, rows, kv, av);
            &&& outkeys.no_duplicates()
            &&& forall|o: int| 0 <= o < outkeys.len() ==> ks.contains(#[trigger] outkeys[o])
            &&& forall|q: int| 0 <= q < rows.len() ==> outkeys.contains(#[trigger] ks[q])
            &&& rows_tagged(ks, rows.len() as int, seq![(2u8, 0u32)])
            &&& forall|q: int| 0 <= q < rows.len() ==> #[trigger] group_input(db, c + rows[q], kv, av) is Ok
        }),
{
    reveal(vrows_keyed);
    reveal(counts_ok);
    let ks = keys_of(db, c, rows, kv, av);
    let args = gargs_of(db, c, rows, kv, av);
    let n = rows.len() as int;
    assert(ks.take(n) =~= ks);
    assert(args.take(n) =~= args);
    assert(outkeys.no_duplicates()) by {
        assert forall|o1: int, o2: int| 0 <= o1 < outkeys.len() && 0 <= o2 < outkeys.len() && o1 != o2 implies
            outkeys[o1] != outkeys[o2] by {
            if o1 < o2 {
                assert(dsel[o1] < dsel[o2]);
            } else {
                assert(dsel[o2] < dsel[o1]);
            }
            assert(outkeys[o1] == ikey(lo + dsel[o1]));
            assert(outkeys[o2] == ikey(lo + dsel[o2]));
            assert(outkeys[o1][0] != outkeys[o2][0]);
        }
    }
    assert forall|o: int| 0 <= o < outkeys.len() implies ks.contains(#[trigger] outkeys[o]) by {
        let dd = dsel[o];
        assert(cnt[dd] > 0);
        assert(outkeys[o] == ikey(lo + dd));
        assert(cnt[dd] as int == group_members(ks.take(n), args.take(n), ikey(lo + dd)).len());
        if !ks.contains(outkeys[o]) {
            assert forall|q: int| 0 <= q < n implies !row_not_distinct(#[trigger] ks[q], outkeys[o]) by {
                let x = vals[q] as int;
                assert(ks[q] == ikey(x));
                lemma_ikey_nd(x, lo + dd);
                if x == lo + dd {
                    assert(ks[q] == outkeys[o]);
                }
            }
            lemma_members_none(ks, args, n, outkeys[o]);
        }
    }
    assert forall|q: int| 0 <= q < n implies outkeys.contains(#[trigger] ks[q]) by {
        let x = vals[q] as int;
        assert(ks[q] == ikey(x));
        assert(lo <= x <= hi);
        assert(cnt[x - lo] > 0);
        assert(outkeys.contains(ikey(lo + (x - lo))));
        assert(lo + (x - lo) == x);
    }
    let tags = seq![(2u8, 0u32)];
    assert forall|q: int| 0 <= q < n implies (#[trigger] ks[q]).len() == tags.len() by {
        assert(ks[q] == ikey(vals[q] as int));
    }
    assert forall|q: int, pp: int| 0 <= q < n && 0 <= pp < tags.len() implies has_tag(#[trigger] ks[q][pp], tags[pp]) by {
        assert(ks[q] == ikey(vals[q] as int));
        assert(pp == 0);
        assert(vtag(ks[q][pp]) == (2int, 0int));
        assert(tag_view(tags[pp]) == (2int, 0int));
    }
    assert(rows_tagged(ks, n, tags));
    assert forall|q: int| 0 <= q < rows.len() implies #[trigger] group_input(db, c + rows[q], kv, av) is Ok by {
        assert(ks[q] == ks[q]);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_vals_cells<'a>(ks: Seq<Row>, args: Seq<Row>, n: int, av: Seq<Agg>, lo: int, cnt: Seq<u32>,
    kcol: Seq<SVal<'a>>, ccol: Seq<SVal<'a>>, outkeys: Seq<Row>, dsel: Seq<int>, out: &MRel<'a>)
    requires
        all_star(av),
        0 <= n,
        ks.len() == n,
        args.len() == n,
        counts_ok(cnt, ks, args, lo, n),
        present_ok(cnt, lo, kcol, ccol, outkeys, dsel, cnt.len() as int),
        cnt.len() < MAT_SPAN + 1,
        out.width == 1 + av.len(),
        out.len == outkeys.len(),
        out.cols@.len() == out.width,
        forall|q: int| 0 <= q < out.width ==> (#[trigger] out.cols@[q])@.len() == out.len,
        out.cols@[0]@ == kcol,
        forall|q: int| 1 <= q < out.width ==> #[trigger] out.cols@[q]@ == ccol,
    ensures
        mrel_wf(out),
        forall|o: int| 0 <= o < outkeys.len() ==> (#[trigger] outkeys[o]).len() == 1,
        forall|pp: int, o: int| 0 <= pp < 1 && 0 <= o < outkeys.len() ==> (#[trigger] out.cols@[pp]@[o])@ == outkeys[o][pp],
        forall|jj: int, o: int| 0 <= jj < av.len() && 0 <= o < outkeys.len() ==>
            agg_value(av[jj], gcol_of(ks, args, outkeys, n)(o, jj)) == Ok::<Val, SqlError>((#[trigger] out.cols@[1 + jj]@[o])@),
        forall|o: int| 0 <= o < outkeys.len() ==> #[trigger] aggs_order_free(av, group_members(ks, args, outkeys[o])),
{
    reveal(counts_ok);
    assert(ks.take(n) =~= ks);
    assert(args.take(n) =~= args);
    assert(out.len < NULL_ID) by {
        assert(outkeys.len() <= cnt.len());
    }
    assert forall|q: int, o: int| 0 <= q < out.width && 0 <= o < out.len implies sval_ok(#[trigger] out.cols@[q]@[o]) by {
        if q == 0 {
            assert(out.cols@[q]@[o] == kcol[o]);
            assert(kcol[o]@ == Val::Int(lo + dsel[o]));
        } else {
            assert(out.cols@[q]@[o] == ccol[o]);
            assert(ccol[o]@ == Val::Int(cnt[dsel[o]] as int));
        }
    }
    assert(mrel_wf(out));
    assert forall|o: int| 0 <= o < outkeys.len() implies (#[trigger] outkeys[o]).len() == 1 by {
        assert(outkeys[o] == ikey(lo + dsel[o]));
    }
    assert forall|pp: int, o: int| 0 <= pp < 1 && 0 <= o < outkeys.len() implies (#[trigger] out.cols@[pp]@[o])@ == outkeys[o][pp] by {
        assert(pp == 0);
        assert(out.cols@[0]@[o] == kcol[o]);
        assert(outkeys[o] == ikey(lo + dsel[o]));
    }
    assert forall|jj: int, o: int| 0 <= jj < av.len() && 0 <= o < outkeys.len() implies
        agg_value(av[jj], gcol_of(ks, args, outkeys, n)(o, jj)) == Ok::<Val, SqlError>((#[trigger] out.cols@[1 + jj]@[o])@) by {
        let mem = group_members(ks.take(n), args.take(n), outkeys[o]);
        assert(outkeys[o] == ikey(lo + dsel[o]));
        assert(cnt[dsel[o]] as int == mem.len());
        assert(av[jj] == Agg::CountStar);
        assert(gcol_of(ks, args, outkeys, n)(o, jj) == column(mem, jj));
        assert(column(mem, jj).len() == mem.len());
        assert(out.cols@[1 + jj]@ == ccol);
        assert(int_in_range(IntKind::Int8, mem.len() as int));
    }
    assert forall|o: int| 0 <= o < outkeys.len() implies #[trigger] aggs_order_free(av, group_members(ks, args, outkeys[o])) by {
        assert forall|jj: int| 0 <= jj < av.len() implies #[trigger] agg_order_free(av[jj], column(group_members(ks, args, outkeys[o]), jj)) by {
            assert(av[jj] == Agg::CountStar);
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_vals_link<'a>(db: Database, c: Row, rows: Seq<Row>, input: Query, kv: Seq<Expr>, av: Seq<Agg>,
    vals: Seq<i64>, lo: int, hi: int, cnt: Seq<u32>, kcol: Seq<SVal<'a>>, ccol: Seq<SVal<'a>>, outkeys: Seq<Row>,
    dsel: Seq<int>, out: &MRel<'a>)
    requires
        bag_ok(db, c, input, rows),
        kv.len() == 1,
        all_star(av),
        lo <= hi,
        hi - lo < MAT_SPAN,
        vals.len() == rows.len(),
        vrows_keyed(db, c, rows, kv, av, vals, lo, hi),
        cnt.len() == hi - lo + 1,
        counts_ok(cnt, keys_of(db, c, rows, kv, av), gargs_of(db, c, rows, kv, av), lo, rows.len() as int),
        forall|q: int| 0 <= q < rows.len() ==> #[trigger] cnt[vals[q] - lo] > 0,
        present_ok(cnt, lo, kcol, ccol, outkeys, dsel, cnt.len() as int),
        out.width == 1 + av.len(),
        out.len == outkeys.len(),
        out.cols@.len() == out.width,
        forall|q: int| 0 <= q < out.width ==> (#[trigger] out.cols@[q])@.len() == out.len,
        out.cols@[0]@ == kcol,
        forall|q: int| 1 <= q < out.width ==> #[trigger] out.cols@[q]@ == ccol,
    ensures
        mrel_wf(out),
        bag_ok(db, c, Query::GroupBy { keys: kv, aggs: av, input: Box::new(input) }, mrel_rows(out)),
{
    let ks = keys_of(db, c, rows, kv, av);
    let args = gargs_of(db, c, rows, kv, av);
    let n = rows.len() as int;
    lemma_vals_keys(db, c, rows, kv, av, vals, lo, hi, cnt, kcol, ccol, outkeys, dsel);
    lemma_vals_cells(ks, args, n, av, lo, cnt, kcol, ccol, outkeys, dsel, out);
    lemma_out_rows(out, outkeys, av, ks, args, n, 1);
    assert(ks.take(n) =~= ks);
    assert(args.take(n) =~= args);
    let na = av.len() as int;
    let aggrows = Seq::new(outkeys.len(), |o: int| agg_tail(out, 1, na, o));
    lemma_group_link(db, c, rows, input, kv, av, seq![(2u8, 0u32)], outkeys, aggrows, mrel_rows(out));
}

/// Whether `GROUP BY keys` with `aggs` is one key at environment position `nc + p` with every aggregate COUNT(*)
/// (the shape `vals_count_group` takes).
pub fn vals_shape(keys: &Vec<EExpr>, aggs: &Vec<EAgg>, nc: usize, p: usize) -> (r: bool)
    ensures
        r ==> keys@.len() == 1 && view_exprs(keys@) =~= seq![Expr::Col((nc + p) as nat)] && all_star(view_aggs(aggs@))
            && aggs@.len() < 0x1_0000,
{
    proof {
        crate::exec::ast::lemma_view_exprs_index(keys@);
        crate::exec::ast::lemma_view_aggs_index(aggs@);
    }
    if keys.len() != 1 || aggs.len() >= 0x1_0000 || p >= usize::MAX - nc {
        return false;
    }
    match &keys[0] {
        EExpr::Col(i) => {
            if *i != nc + p {
                return false;
            }
        },
        _ => {
            return false;
        },
    }
    let na = aggs.len();
    let mut j: usize = 0;
    while j < na
        invariant
            na == aggs@.len(),
            view_aggs(aggs@).len() == na,
            j <= na,
            forall|j2: int| 0 <= j2 < j ==> #[trigger] view_aggs(aggs@)[j2] == Agg::CountStar,
        decreases na - j,
    {
        proof {
            crate::exec::ast::lemma_view_aggs_index(aggs@);
        }
        match &aggs[j] {
            EAgg::CountStar => {},
            _ => {
                return false;
            },
        }
        j = j + 1;
    }
    true
}

/// `GROUP BY keys` with `aggs` over the ghost rows `rows` (bag-equal to `input`'s outcome) whose position `p` holds
/// the integers `vals`, when the one key is environment position `nc + p` and every aggregate is COUNT(*): dense
/// counts of the values, one output row per present value in increasing order (`None`: not this shape, no rows, a
/// value range of `MAT_SPAN` or more, or a count overflow).
pub fn vals_count_group<'a>(nc: usize, p: usize, vals: &Vec<i64>, keys: &Vec<EExpr>, aggs: &'a Vec<EAgg>,
    Ghost(db): Ghost<Database>, Ghost(c): Ghost<Row>, Ghost(rows): Ghost<Seq<Row>>, Ghost(input): Ghost<Query>)
    -> (r: Option<MRel<'a>>)
    requires
        c.len() == nc,
        bag_ok(db, c, input, rows),
        vals_col(rows, p as int, vals@),
    ensures
        r matches Some(m) ==> mrel_wf(&m) && m.width == keys@.len() + aggs@.len()
            && bag_ok(db, c, Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@), input: Box::new(input) }, mrel_rows(&m)),
{
    let ghost kv = view_exprs(keys@);
    let ghost av = view_aggs(aggs@);
    if !vals_shape(keys, aggs, nc, p) {
        return None;
    }
    let na = aggs.len();
    let (lo, hi) = vals_range(vals)?;
    if (hi as i128) - (lo as i128) >= MAT_SPAN as i128 {
        return None;
    }
    proof {
        lemma_vrows_keyed(db, c, rows, kv, av, vals@, p as int, lo as int, hi as int);
        reveal(vrows_keyed);
        assert forall|q: int| 0 <= q < vals@.len() implies #[trigger] keys_of(db, c, rows, kv, av)[q] == ikey(vals@[q] as int)
            && lo <= vals@[q] <= hi by {
            assert(keys_of(db, c, rows, kv, av)[q] == ikey(vals@[q] as int));
        }
    }
    let cnt = vals_counts(vals, lo, hi, Ghost(keys_of(db, c, rows, kv, av)), Ghost(gargs_of(db, c, rows, kv, av)))?;
    let (kcol, ccol, Ghost(outkeys), Ghost(dsel)) = present_keys(&cnt, lo, hi);
    let m = kcol.len();
    let ghost kc = kcol@;
    let mut cols: Vec<Vec<SVal<'a>>> = Vec::new();
    cols.push(kcol);
    let mut j: usize = 0;
    while j < na
        invariant
            j <= na,
            cols@.len() == 1 + j,
            cols@[0]@ == kc,
            cols@[0]@.len() == m,
            forall|q: int| 0 <= q < 1 + j ==> (#[trigger] cols@[q])@.len() == m,
            forall|q: int| 1 <= q < 1 + j ==> #[trigger] cols@[q]@ == ccol@,
            ccol@.len() == m,
        decreases na - j,
    {
        let ghost before = cols@;
        cols.push(ccol.clone());
        proof {
            assert(cols@[0] == before[0]);
            assert forall|q: int| 1 <= q < 2 + j implies #[trigger] cols@[q]@ == ccol@ by {
                if q < 1 + j {
                    assert(cols@[q] == before[q]);
                }
            }
            assert forall|q: int| 0 <= q < 2 + j implies (#[trigger] cols@[q])@.len() == m by {
                if q < 1 + j {
                    assert(cols@[q] == before[q]);
                }
            }
        }
        j = j + 1;
    }
    let out = MRel { width: 1 + na, len: m, cols };
    proof {
        crate::exec::ast::lemma_view_aggs_index(aggs@);
        lemma_vals_link(db, c, rows, input, kv, av, vals@, lo as int, hi as int, cnt@, kc, ccol@, outkeys, dsel, &out);
    }
    Some(out)
}

} // verus!
