//! From the final group table (the groups of all qualifying orders) to the statement's outcome (`finalize`): the SQL
//! error 22003 when a group counts more than int8 rows, otherwise one row (priority, count) per group, sorted by the
//! priority.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::limits::int8_max;
use crate::spec::ast::*;
use crate::spec::order::*;
use crate::exec::value::*;
use crate::exec::ast::EOrderKey;
use crate::exec::relational::order::{sort_rows_exec, view_keys};
use crate::bridge::order::{keys_ok, key_ok, all_keys_ok, lemma_sort_rows, lemma_keys_cmp_trans, lemma_sorted_push};
use crate::spec::text::lex_cmp;
use crate::gendb_entry::results::*;
use crate::link::query::*;
use crate::agent::cols::*;
use crate::agent::lists::*;
use crate::agent::table::*;
use crate::agent::normal::*;

verus! {

/// The final table: the groups of the qualifying orders of all rows.
pub open spec fn final_ok(l: LCols, o: OCols, w: Win, pd: int, t1: int, reps: Seq<usize>, counts: Seq<u64>) -> bool {
    &&& win_of(w, pd, t1)
    &&& reps.len() == counts.len()
    &&& tbl_ok(o, reps, counts, reps.len() as int, q_list(l, o, w, 0, o.no as int))
}

/// The GROUP BY key of a representative row.
pub open spec fn key_row(o: OCols, r: usize) -> Row {
    seq![Val::Text(prio(o, r as int))]
}

/// The group keys of the table, slot by slot.
pub open spec fn table_keys(o: OCols, reps: Seq<usize>) -> Seq<Row> {
    reps.map_values(|r: usize| key_row(o, r))
}

/// The output row of a group.
pub open spec fn group_row(o: OCols, r: usize, n: u64) -> Row {
    seq![Val::Text(prio(o, r as int)), Val::Int(n as int)]
}

/// The final table's slots are the groups of the normal form, with their counts.
pub proof fn lemma_final_table(l: LCols, o: OCols, w: Win, pd: int, t1: int, reps: Seq<usize>, counts: Seq<u64>)
    requires final_ok(l, o, w, pd, t1, reps, counts),
    ensures ({
        let g = q4_spec(l, pd, t1);
        let xs = crows(o);
        let ks = table_keys(o, reps);
        &&& ks.len() == reps.len()
        &&& forall|t: int| 0 <= t < reps.len() ==> #[trigger] ks[t] == key_row(o, reps[t])
        &&& forall|t: int| 0 <= t < reps.len() ==> gcount(g, xs, #[trigger] key_row(o, reps[t])) == counts[t]
        &&& forall|t: int| 0 <= t < reps.len() ==> (#[trigger] reps[t]) < o.no
        &&& ks.no_duplicates()
        &&& forall|k: Row| #[trigger] ks.contains(k) <==> gcount(g, xs, k) > 0
    }),
{
    let g = q4_spec(l, pd, t1);
    let xs = crows(o);
    let ks = table_keys(o, reps);
    let n = reps.len() as int;
    let p = q_list(l, o, w, 0, o.no as int);
    lemma_tbl_facts(o, reps, counts, n, p);
    assert(xs.subrange(0, o.no as int) =~= xs);
    assert forall|t: int| 0 <= t < n implies gcount(g, xs, #[trigger] key_row(o, reps[t])) == counts[t] by {
        lemma_gcount_list(l, o, w, pd, t1, 0, o.no as int, prio(o, reps[t] as int));
    }
    assert forall|a: int, b: int| 0 <= a < ks.len() && 0 <= b < ks.len() && a != b implies ks[a] != ks[b] by {
        assert(tkey(o, reps, a) != tkey(o, reps, b));
        if ks[a] == ks[b] {
            assert(ks[a][0] == ks[b][0]);
        }
    }
    assert forall|k: Row| #[trigger] ks.contains(k) <==> gcount(g, xs, k) > 0 by {
        if ks.contains(k) {
            let t = choose|t: int| 0 <= t < ks.len() && ks[t] == k;
            assert(p.contains(reps[t]));
            let m = choose|m: int| 0 <= m < p.len() && p[m] == reps[t];
            lemma_cnt_pos(o, p, m, prio(o, reps[t] as int));
            lemma_gcount_list(l, o, w, pd, t1, 0, o.no as int, prio(o, reps[t] as int));
        }
        if gcount(g, xs, k) > 0 {
            if !(k.len() == 1 && k[0] is Text) {
                lemma_gcount_other(l, o, pd, t1, 0, o.no as int, k);
            } else {
                let kb = k[0]->Text_0;
                assert(k =~= seq![Val::Text(kb)]);
                lemma_gcount_list(l, o, w, pd, t1, 0, o.no as int, kb);
                lemma_cnt_witness(o, p, kb);
                let m = choose|m: int| 0 <= m < p.len() && prio(o, #[trigger] p[m] as int) == kb;
                assert(in_tbl(o, reps, n, prio(o, p[m] as int)));
                let s = choose|s: int| 0 <= s < n && tkey(o, reps, s) == prio(o, p[m] as int);
                assert(ks[s] == k);
            }
        }
    }
}

/// Within int8 counts the groups are inside `group_caps` (COUNT is the only aggregate).
pub proof fn lemma_group_caps(l: LCols, o: OCols, w: Win, pd: int, t1: int, reps: Seq<usize>, counts: Seq<u64>)
    requires
        final_ok(l, o, w, pd, t1, reps, counts),
        forall|t: int| 0 <= t < counts.len() ==> (#[trigger] counts[t]) <= int8_max(),
    ensures group_caps(q4_spec(l, pd, t1), crows(o)),
{
    let g = q4_spec(l, pd, t1);
    let xs = crows(o);
    let ks = table_keys(o, reps);
    lemma_final_table(l, o, w, pd, t1, reps, counts);
    assert forall|k: Row, j: int| #![trigger gcount(g, xs, k), g.aggs[j]] 0 <= j < g.aggs.len() && g.aggs[j] is Count implies gcount(g, xs, k) <= int8_max() by {
        if gcount(g, xs, k) > 0 {
            assert(ks.contains(k));
            let t = choose|t: int| 0 <= t < ks.len() && ks[t] == k;
            assert(gcount(g, xs, key_row(o, reps[t])) == counts[t]);
        }
    }
}

/// The output rows of the table (in table order) are the result rows as a multiset, each with a text key.
pub proof fn lemma_rows_multiset(l: LCols, o: OCols, w: Win, pd: int, t1: int, reps: Seq<usize>, counts: Seq<u64>, u: Seq<Row>)
    requires
        final_ok(l, o, w, pd, t1, reps, counts),
        u.len() == reps.len(),
        forall|t: int| 0 <= t < reps.len() ==> #[trigger] u[t] == group_row(o, reps[t], counts[t]),
    ensures
        u.to_multiset() == result_rows(q4_spec(l, pd, t1), crows(o)).to_multiset(),
        all_keys_ok(ast_order_keys(), seq![3int], u),
{
    let g = q4_spec(l, pd, t1);
    let xs = crows(o);
    let ks = table_keys(o, reps);
    let keys = ast_order_keys();
    let fams = seq![3int];
    lemma_final_table(l, o, w, pd, t1, reps, counts);
    assert forall|t: int| 0 <= t < u.len() implies keys_ok(keys, fams, #[trigger] u[t]) by {
        assert forall|i: int| 0 <= i < keys.len() implies #[trigger] key_ok(keys[i], fams[i], u[t]) by {
            assert(u[t][0] == Val::Text(prio(o, reps[t] as int)));
        }
    }
    lemma_gkeys(g, xs);
    lemma_nodup_same_multiset(ks, gkeys(g, xs));
    let f = |k: Row| out_row(g, xs, k);
    lemma_map_multiset(ks, gkeys(g, xs), f);
    assert forall|t: int| 0 <= t < u.len() implies #[trigger] u[t] == ks.map_values(f)[t] by {
        let k = ks[t];
        assert(k == key_row(o, reps[t]));
        assert(gcount(g, xs, k) == counts[t]);
        let fr = full_row(g, xs, k);
        assert(agg_outs(g, xs, k) =~= seq![Val::Int(counts[t] as int)]);
        lemma_select_identity(fr, seq![0nat, 1nat]);
        assert(fr =~= group_row(o, reps[t], counts[t]));
    }
    assert(u =~= ks.map_values(f));
    assert(result_rows(g, xs) == gkeys(g, xs).map_values(f));
}

/// The output rows of the table, sorted by the ORDER BY keys, are an allowed output.
pub proof fn lemma_rows_result(l: LCols, o: OCols, w: Win, pd: int, t1: int, reps: Seq<usize>, counts: Seq<u64>, u: Seq<Row>)
    requires
        final_ok(l, o, w, pd, t1, reps, counts),
        u.len() == reps.len(),
        forall|t: int| 0 <= t < reps.len() ==> #[trigger] u[t] == group_row(o, reps[t], counts[t]),
    ensures result_ok(q4_spec(l, pd, t1), ast_order_keys(), 0, None, crows(o), sort_rows(ast_order_keys(), u)),
{
    let keys = ast_order_keys();
    let fams = seq![3int];
    lemma_rows_multiset(l, o, w, pd, t1, reps, counts, u);
    lemma_sort_rows(keys, fams, u);
    let p = sort_rows(keys, u);
    lemma_result_ok_from(q4_spec(l, pd, t1), keys, 0, None, crows(o), p);
    lemma_slice_all(p);
}

/// The table's rows, when in key order, are an allowed output as they are.
pub proof fn lemma_rows_result_sorted(l: LCols, o: OCols, w: Win, pd: int, t1: int, reps: Seq<usize>, counts: Seq<u64>,
    u: Seq<Row>)
    requires
        final_ok(l, o, w, pd, t1, reps, counts),
        u.len() == reps.len(),
        forall|t: int| 0 <= t < reps.len() ==> #[trigger] u[t] == group_row(o, reps[t], counts[t]),
        sorted_by(ast_order_keys(), u),
    ensures result_ok(q4_spec(l, pd, t1), ast_order_keys(), 0, None, crows(o), u),
{
    lemma_rows_multiset(l, o, w, pd, t1, reps, counts, u);
    lemma_result_ok_from(q4_spec(l, pd, t1), ast_order_keys(), 0, None, crows(o), u);
    lemma_slice_all(u);
}

/// The ORDER BY comparison of two group rows is the byte order of their priorities.
pub proof fn lemma_keys_cmp_rows(o: OCols, r1: usize, c1: u64, r2: usize, c2: u64)
    ensures keys_cmp(ast_order_keys(), group_row(o, r1, c1), group_row(o, r2, c2)) == lex_cmp(prio(o, r1 as int), prio(o, r2 as int)),
{
    let keys = ast_order_keys();
    let a = group_row(o, r1, c1);
    let b = group_row(o, r2, c2);
    assert(keys.drop_first() =~= Seq::<OrderKey>::empty());
    assert(keys_cmp(keys.drop_first(), a, b) == 0);
    assert(key_cmp(keys[0], a, b) == lex_cmp(prio(o, r1 as int), prio(o, r2 as int)));
}

/// `lex_cmp` of the priority bytes `[a, b)` and `[c, d)`.
pub fn bytes_lex(o: &OCols, a: usize, b: usize, c: usize, d: usize) -> (r: i8)
    requires a <= b <= o.pbytes@.len(), c <= d <= o.pbytes@.len(),
    ensures r as int == lex_cmp(o.pbytes@.subrange(a as int, b as int), o.pbytes@.subrange(c as int, d as int)),
{
    let ghost x = o.pbytes@.subrange(a as int, b as int);
    let ghost y = o.pbytes@.subrange(c as int, d as int);
    let n1 = b - a;
    let n2 = d - c;
    let mut i: usize = 0;
    proof {
        assert(x.subrange(0, x.len() as int) =~= x);
        assert(y.subrange(0, y.len() as int) =~= y);
    }
    while i < n1 && i < n2
        invariant
            a <= b <= o.pbytes@.len(),
            c <= d <= o.pbytes@.len(),
            n1 == b - a,
            n2 == d - c,
            x == o.pbytes@.subrange(a as int, b as int),
            y == o.pbytes@.subrange(c as int, d as int),
            i <= n1,
            i <= n2,
            lex_cmp(x.subrange(i as int, n1 as int), y.subrange(i as int, n2 as int)) == lex_cmp(x, y),
        decreases n1 - i,
    {
        let ghost sa = x.subrange(i as int, n1 as int);
        let ghost sb = y.subrange(i as int, n2 as int);
        let p = o.pbytes[a + i];
        let q = o.pbytes[c + i];
        proof {
            assert(sa[0] == p && sb[0] == q);
        }
        if p < q {
            return -1;
        } else if p > q {
            return 1;
        }
        proof {
            assert(sa.drop_first() =~= x.subrange(i + 1, n1 as int));
            assert(sb.drop_first() =~= y.subrange(i + 1, n2 as int));
        }
        i = i + 1;
    }
    proof {
        let sa = x.subrange(i as int, n1 as int);
        let sb = y.subrange(i as int, n2 as int);
        assert(i == n1 ==> sa.len() == 0);
        assert(i == n2 ==> sb.len() == 0);
    }
    if i < n1 { 1 } else if i < n2 { -1 } else { 0 }
}

/// The output rows of a table, in table order.
pub open spec fn table_rows(o: OCols, reps: Seq<usize>, counts: Seq<u64>) -> Seq<Row> {
    Seq::new(reps.len(), |t: int| group_row(o, reps[t], counts[t]))
}

/// Whether every group's priority is not below the one before: then the table's rows are in key order.
pub fn rows_in_order(o: &OCols, reps: &Vec<usize>, Ghost(counts): Ghost<Seq<u64>>) -> (r: bool)
    requires
        ocols_wf(*o),
        counts.len() == reps@.len(),
        forall|x: int| 0 <= x < reps@.len() ==> (#[trigger] reps@[x]) < o.no,
    ensures
        r ==> sorted_by(ast_order_keys(), table_rows(*o, reps@, counts)),
{
    let n = reps.len();
    let ghost u = table_rows(*o, reps@, counts);
    let ghost keys = ast_order_keys();
    let ghost fams = seq![3int];
    proof {
        assert forall|t: int| 0 <= t < u.len() implies keys_ok(keys, fams, #[trigger] u[t]) by {
            assert forall|i: int| 0 <= i < keys.len() implies #[trigger] key_ok(keys[i], fams[i], u[t]) by {
                assert(u[t][0] == Val::Text(prio(*o, reps@[t] as int)));
            }
        }
        assert(sorted_by(keys, u.subrange(0, if n > 0 { 1int } else { 0int })));
    }
    let mut t: usize = 1;
    while t < n
        invariant
            ocols_wf(*o),
            n == reps@.len(),
            n == counts.len(),
            forall|x: int| 0 <= x < n ==> (#[trigger] reps@[x]) < o.no,
            u == table_rows(*o, reps@, counts),
            all_keys_ok(keys, fams, u),
            fams == seq![3int],
            keys == ast_order_keys(),
            1 <= t,
            n > 0 ==> t <= n,
            n > 0 ==> sorted_by(keys, u.subrange(0, t as int)),
        decreases n - t,
    {
        let (a, b) = prio_extent(o, reps[t - 1]);
        let (c, d) = prio_extent(o, reps[t]);
        let cmp = bytes_lex(o, a, b, c, d);
        if cmp > 0 {
            return false;
        }
        proof {
            lemma_keys_cmp_rows(*o, reps@[t - 1], counts[t - 1], reps@[t as int], counts[t as int]);
            assert(u[t - 1] == group_row(*o, reps@[t - 1], counts[t - 1]));
            assert(u[t as int] == group_row(*o, reps@[t as int], counts[t as int]));
            let s = u.subrange(0, t as int);
            assert forall|i: int| 0 <= i < s.len() implies keys_cmp(keys, #[trigger] s[i], u[t as int]) <= 0 by {
                if i < t - 1 {
                    assert(s[i] == u[i] && s[t - 1] == u[t - 1]);
                    assert(keys_cmp(keys, s[i], s[t - 1]) <= 0);
                    lemma_keys_cmp_trans(keys, fams, u[i], u[t - 1], u[t as int]);
                }
            }
            lemma_sorted_push(keys, s, u[t as int]);
            assert(s.push(u[t as int]) =~= u.subrange(0, t + 1));
        }
        t = t + 1;
    }
    proof {
        if n > 0 {
            assert(u.subrange(0, n as int) =~= u);
        }
    }
    true
}

/// Column parts of a table: text offsets (from 0) and bytes of the priorities, and the counts as int8, row `x` for
/// slot `x`.
pub open spec fn cols_ok(o: OCols, reps: Seq<usize>, counts: Seq<u64>, offs: Seq<usize>, bytes: Seq<u8>, cv: Seq<i64>) -> bool {
    let n = reps.len() as int;
    &&& counts.len() == n
    &&& offs.len() == n + 1
    &&& cv.len() == n
    &&& offs[0] == 0
    &&& offs[n] == bytes.len()
    &&& forall|x: int| 0 <= x < n ==> #[trigger] offs[x] <= offs[x + 1] && offs[x + 1] <= bytes.len()
    &&& forall|x: int| 0 <= x < n ==> bytes.subrange(offs[x] as int, #[trigger] offs[x + 1] as int) == prio(o, reps[x] as int)
    &&& forall|x: int| 0 <= x < n ==> (#[trigger] counts[x]) <= int8_max() && cv[x] as int == counts[x] as int
}

/// The column parts of the table's rows; `None` when a count exceeds int8.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub fn build_parts(o: &OCols, reps: &Vec<usize>, counts: &Vec<u64>) -> (r: Option<(Vec<usize>, Vec<u8>, Vec<i64>)>)
    requires
        ocols_wf(*o),
        counts@.len() == reps@.len(),
        forall|x: int| 0 <= x < reps@.len() ==> (#[trigger] reps@[x]) < o.no,
    ensures
        r matches Some(c) ==> cols_ok(*o, reps@, counts@, c.0@, c.1@, c.2@),
{
    let n = reps.len();
    let (mut offs, mut bytes) = text_column();
    let mut cv: Vec<i64> = Vec::new();
    let mut t: usize = 0;
    while t < n
        invariant
            ocols_wf(*o),
            n == reps@.len(),
            n == counts@.len(),
            forall|x: int| 0 <= x < n ==> (#[trigger] reps@[x]) < o.no,
            t <= n,
            offs@.len() == t + 1,
            offs@[0] == 0,
            offs@.last() == bytes@.len(),
            cv@.len() == t,
            forall|x: int| 0 <= x < t ==> #[trigger] offs@[x] <= offs@[x + 1] && offs@[x + 1] <= bytes@.len(),
            forall|x: int| 0 <= x < t ==> bytes@.subrange(offs@[x] as int, #[trigger] offs@[x + 1] as int) == prio(*o, reps@[x] as int),
            forall|x: int| 0 <= x < t ==> (#[trigger] counts@[x]) <= int8_max() && cv@[x] as int == counts@[x] as int,
        decreases n - t,
    {
        let c = counts[t];
        if c > 0x7fff_ffff_ffff_ffff {
            return None;
        }
        let (a, b) = prio_extent(o, reps[t]);
        if bytes.len() > usize::MAX - (b - a) {
            return None;
        }
        let ghost (o0, b0, c0) = (offs@, bytes@, cv@);
        push_text(&mut offs, &mut bytes, &o.pbytes[a..b]);
        cv.push(c as i64);
        proof {
            assert(offs@[0] == o0[0]);
            assert forall|x: int| 0 <= x < t + 1 implies #[trigger] offs@[x] <= offs@[x + 1] && offs@[x + 1] <= bytes@.len() by {
                if x < t {
                    assert(offs@[x] == o0[x] && offs@[x + 1] == o0[x + 1]);
                }
            }
            assert forall|x: int| 0 <= x < t + 1 implies bytes@.subrange(offs@[x] as int, #[trigger] offs@[x + 1] as int) == prio(*o, reps@[x] as int) by {
                if x < t {
                    assert(offs@[x] == o0[x] && offs@[x + 1] == o0[x + 1]);
                    assert(bytes@.subrange(o0[x] as int, o0[x + 1] as int) =~= b0.subrange(o0[x] as int, o0[x + 1] as int));
                } else {
                    assert(bytes@.subrange(b0.len() as int, bytes@.len() as int) =~= o.pbytes@.subrange(a as int, b as int));
                }
            }
            assert forall|x: int| 0 <= x < t + 1 implies (#[trigger] counts@[x]) <= int8_max() && cv@[x] as int == counts@[x] as int by {
                if x < t {
                    assert(cv@[x] == c0[x]);
                }
            }
        }
        t = t + 1;
    }
    Some((offs, bytes, cv))
}

/// The column parts as a columnar answer: its rows are the table's rows.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub fn wrap_columns(offs: Vec<usize>, bytes: Vec<u8>, cv: Vec<i64>, Ghost(o): Ghost<OCols>, Ghost(reps): Ghost<Seq<usize>>,
    Ghost(counts): Ghost<Seq<u64>>) -> (rc: ResultColumns)
    requires cols_ok(o, reps, counts, offs@, bytes@, cv@),
    ensures columns_wf(rc), columns_view(rc) == table_rows(o, reps, counts),
{
    let n = cv.len();
    let ghost (f, b, v) = (offs@, bytes@, cv@);
    let mut cols: Vec<ResultColumn> = Vec::new();
    cols.push(ResultColumn::Text { offsets: offs, bytes });
    cols.push(ResultColumn::Int(cv));
    let rc = ResultColumns { rows: n, columns: cols };
    proof {
        let u = table_rows(o, reps, counts);
        let c0 = rc.columns@[0];
        let c1 = rc.columns@[1];
        assert(column_wf(c0, n as nat)) by {
            assert forall|i: int| 0 <= i < n implies #[trigger] f[i] <= f[i + 1] && f[i + 1] <= b.len() by {}
        }
        assert(column_wf(c1, n as nat));
        assert forall|k: int| 0 <= k < rc.columns@.len() implies column_wf(#[trigger] rc.columns@[k], rc.rows as nat) by {}
        assert forall|i: int| 0 <= i < u.len() implies #[trigger] u[i].len() == rc.columns@.len() by {}
        assert forall|i: int, k: int| 0 <= i < u.len() && 0 <= k < rc.columns@.len() implies
            #[trigger] u[i][k] == column_value(rc.columns@[k], i) by {
            assert(u[i] == group_row(o, reps[i], counts[i]));
            if k == 0 {
                assert(b.subrange(f[i] as int, f[i + 1] as int) == prio(o, reps[i] as int));
                assert(column_value(c0, i) == Val::Text(b.subrange(f[i] as int, f[i + 1] as int)));
            } else {
                assert(v[i] as int == counts[i] as int);
                assert(column_value(c1, i) == Val::Int(v[i] as int));
            }
        }
        lemma_columns_view_eq(rc, u);
    }
    rc
}

/// The table's rows as columns (priority text, count); `None` when a count exceeds int8.
fn build_columns(o: &OCols, reps: &Vec<usize>, counts: &Vec<u64>) -> (r: Option<ResultColumns>)
    requires
        ocols_wf(*o),
        counts@.len() == reps@.len(),
        forall|x: int| 0 <= x < reps@.len() ==> (#[trigger] reps@[x]) < o.no,
    ensures
        r matches Some(c) ==> columns_wf(c) && columns_view(c) == table_rows(*o, reps@, counts@)
            && forall|x: int| 0 <= x < counts@.len() ==> (#[trigger] counts@[x]) <= int8_max(),
{
    match build_parts(o, reps, counts) {
        Some((offs, bytes, cv)) => Some(wrap_columns(offs, bytes, cv, Ghost(*o), Ghost(reps@), Ghost(counts@))),
        None => None,
    }
}

/// The columnar answer of the final table from its column parts, its groups in priority order.
pub fn columns_from(offs: Vec<usize>, bytes: Vec<u8>, cv: Vec<i64>, Ghost(o): Ghost<OCols>, Ghost(reps): Ghost<Seq<usize>>,
    Ghost(counts): Ghost<Seq<u64>>, Ghost(l): Ghost<LCols>, Ghost(w): Ghost<Win>, Ghost(pd): Ghost<int>, Ghost(t1): Ghost<int>)
    -> (c: ResultColumns)
    requires
        final_ok(l, o, w, pd, t1, reps, counts),
        cols_ok(o, reps, counts, offs@, bytes@, cv@),
        sorted_by(ast_order_keys(), table_rows(o, reps, counts)),
    ensures
        columns_wf(c) && group_caps(q4_spec(l, pd, t1), crows(o))
            && result_ok(q4_spec(l, pd, t1), ast_order_keys(), 0, None, crows(o), columns_view(c)),
{
    let c = wrap_columns(offs, bytes, cv, Ghost(o), Ghost(reps), Ghost(counts));
    proof {
        let u = table_rows(o, reps, counts);
        lemma_rows_result_sorted(l, o, w, pd, t1, reps, counts, u);
        lemma_group_caps(l, o, w, pd, t1, reps, counts);
    }
    c
}

/// The table as a columnar answer (priority text, count), when its groups are in priority order (checked) and every
/// count fits int8; `None` otherwise.
pub fn columns_out(o: &OCols, reps: &Vec<usize>, counts: &Vec<u64>, Ghost(l): Ghost<LCols>, Ghost(w): Ghost<Win>,
    Ghost(pd): Ghost<int>, Ghost(t1): Ghost<int>) -> (r: Option<ResultColumns>)
    requires
        ocols_wf(*o),
        final_ok(l, *o, w, pd, t1, reps@, counts@),
    ensures
        r matches Some(c) ==> columns_wf(c) && group_caps(q4_spec(l, pd, t1), crows(*o))
            && result_ok(q4_spec(l, pd, t1), ast_order_keys(), 0, None, crows(*o), columns_view(c)),
{
    proof {
        lemma_final_table(l, *o, w, pd, t1, reps@, counts@);
    }
    if !rows_in_order(o, reps, Ghost(counts@)) {
        return None;
    }
    let r = build_columns(o, reps, counts);
    proof {
        if r is Some {
            let u = table_rows(*o, reps@, counts@);
            lemma_rows_result_sorted(l, *o, w, pd, t1, reps@, counts@, u);
            lemma_group_caps(l, *o, w, pd, t1, reps@, counts@);
        }
    }
    r
}



/// The priority bytes `[a, b)` against `[c, d)` in byte order: negative, zero or positive (no claim: it orders the
/// groups for speed only).
#[inline(always)]
fn bytes_cmp(o: &OCols, a: usize, b: usize, c: usize, d: usize) -> (r: i8)
    requires a <= b <= o.pbytes@.len(), c <= d <= o.pbytes@.len(),
    no_unwind
{
    let n1 = b - a;
    let n2 = d - c;
    let n = if n1 < n2 { n1 } else { n2 };
    let mut i: usize = 0;
    while i < n
        invariant i <= n, n <= n1, n <= n2, a + n1 == b, c + n2 == d, b <= o.pbytes@.len(), d <= o.pbytes@.len(),
        decreases n - i,
    {
        let x = o.pbytes[a + i];
        let y = o.pbytes[c + i];
        if x != y {
            return if x < y { -1 } else { 1 };
        }
        i = i + 1;
    }
    if n1 < n2 { -1 } else if n1 > n2 { 1 } else { 0 }
}

/// Group numbers `0..n` ordered by their priority bytes (a bottom-up merge sort); only the bounds are claimed, the
/// caller checks that the result is a permutation.
pub fn sort_groups(o: &OCols, reps: &Vec<usize>) -> (perm: Vec<usize>)
    requires
        ocols_wf(*o),
        forall|x: int| 0 <= x < reps@.len() ==> #[trigger] reps@[x] < o.no,
    ensures
        perm@.len() == reps@.len(),
        forall|i: int| 0 <= i < perm@.len() ==> #[trigger] perm@[i] < reps@.len(),
{
    let n = reps.len();
    let mut ea: Vec<usize> = Vec::new();
    let mut eb: Vec<usize> = Vec::new();
    // The first 8 bytes of each priority as a big-endian number (zero-padded): compared first.
    let mut pk: Vec<u64> = Vec::new();
    let mut src: Vec<usize> = Vec::new();
    let mut g: usize = 0;
    while g < n
        invariant
            ocols_wf(*o),
            n == reps@.len(),
            forall|x: int| 0 <= x < reps@.len() ==> #[trigger] reps@[x] < o.no,
            g <= n,
            ea@.len() == g,
            eb@.len() == g,
            pk@.len() == g,
            src@.len() == g,
            forall|x: int| 0 <= x < g ==> #[trigger] ea@[x] <= eb@[x] <= o.pbytes@.len(),
            forall|x: int| 0 <= x < g ==> #[trigger] src@[x] < n,
        decreases n - g,
    {
        let (a, b) = prio_extent(o, reps[g]);
        let mut v: u64 = 0;
        let mut t: usize = 0;
        while t < 8
            invariant a <= b <= o.pbytes@.len(), t <= 8,
            decreases 8 - t,
        {
            let byte: u64 = if t < b - a { o.pbytes[a + t] as u64 } else { 0 };
            v = (v << 8u64) | byte;
            t = t + 1;
        }
        ea.push(a);
        eb.push(b);
        pk.push(v);
        src.push(g);
        g = g + 1;
    }
    let mut dst: Vec<usize> = vec![0usize; n];
    let mut wd: usize = 1;
    while wd < n
        invariant
            n == ea@.len(),
            n == eb@.len(),
            n == pk@.len(),
            forall|x: int| 0 <= x < n ==> #[trigger] ea@[x] <= eb@[x] <= o.pbytes@.len(),
            src@.len() == n,
            dst@.len() == n,
            forall|x: int| 0 <= x < n ==> #[trigger] src@[x] < n,
            forall|x: int| 0 <= x < n ==> #[trigger] dst@[x] < n,
            wd >= 1,
        decreases n - wd,
    {
        let mut lo: usize = 0;
        while lo < n
            invariant
                n == ea@.len(),
                n == eb@.len(),
                n == pk@.len(),
                forall|x: int| 0 <= x < n ==> #[trigger] ea@[x] <= eb@[x] <= o.pbytes@.len(),
                src@.len() == n,
                dst@.len() == n,
                forall|x: int| 0 <= x < n ==> #[trigger] src@[x] < n,
                forall|x: int| 0 <= x < n ==> #[trigger] dst@[x] < n,
                wd >= 1,
                lo <= n,
            decreases n - lo,
        {
            let mid = if n - lo > wd { lo + wd } else { n };
            let hi = if n - mid > wd { mid + wd } else { n };
            let mut i = lo;
            let mut j = mid;
            let mut k = lo;
            while k < hi
                invariant
                    n == ea@.len(),
                    n == eb@.len(),
                    n == pk@.len(),
                    forall|x: int| 0 <= x < n ==> #[trigger] ea@[x] <= eb@[x] <= o.pbytes@.len(),
                    src@.len() == n,
                    dst@.len() == n,
                    forall|x: int| 0 <= x < n ==> #[trigger] src@[x] < n,
                    forall|x: int| 0 <= x < n ==> #[trigger] dst@[x] < n,
                    lo <= i <= mid,
                    mid <= j <= hi,
                    hi <= n,
                    k - lo == (i - lo) + (j - mid),
                decreases hi - k,
            {
                let take_i = if i < mid {
                    if j < hi {
                        let x = src[i];
                        let y = src[j];
                        if pk[x] != pk[y] { pk[x] < pk[y] } else { bytes_cmp(o, ea[x], eb[x], ea[y], eb[y]) <= 0 }
                    } else {
                        true
                    }
                } else {
                    false
                };
                if take_i {
                    dst.set(k, src[i]);
                    i = i + 1;
                } else {
                    dst.set(k, src[j]);
                    j = j + 1;
                }
                k = k + 1;
            }
            lo = hi;
        }
        let t = src;
        src = dst;
        dst = t;
        wd = if wd > n / 2 { n } else { wd * 2 };
    }
    src
}

/// Some entry among the first `n` of `perm` is `s`.
pub open spec fn covered(perm: Seq<usize>, n: int, s: int) -> bool {
    exists|i: int| 0 <= i < n && #[trigger] perm[i] == s
}

/// The table in the order `perm` (a permutation of its slots) is again a table of `p`.
proof fn lemma_perm_tbl(o: OCols, p: Seq<usize>, reps: Seq<usize>, counts: Seq<u64>, perm: Seq<usize>, r2: Seq<usize>,
    c2: Seq<u64>)
    requires
        reps.len() == counts.len(),
        tbl_ok(o, reps, counts, reps.len() as int, p),
        perm.len() == reps.len(),
        r2.len() == reps.len(),
        c2.len() == reps.len(),
        forall|i: int| 0 <= i < perm.len() ==> #[trigger] perm[i] < reps.len(),
        forall|i: int| 0 <= i < perm.len() ==> #[trigger] r2[i] == reps[perm[i] as int] && c2[i] == counts[perm[i] as int],
        forall|i: int, j: int| 0 <= i < perm.len() && 0 <= j < perm.len() && i != j ==> perm[i] != perm[j],
        forall|s: int| 0 <= s < reps.len() ==> #[trigger] covered(perm, perm.len() as int, s),
    ensures tbl_ok(o, r2, c2, r2.len() as int, p),
{
    let n = reps.len() as int;
    lemma_tbl_facts(o, reps, counts, n, p);
    reveal(tbl_ok);
    assert forall|s: int| 0 <= s < n implies (#[trigger] r2[s]) < o.no && p.contains(r2[s]) by {
        assert(r2[s] == reps[perm[s] as int]);
    }
    assert forall|s: int| 0 <= s < n implies #[trigger] c2[s] as int == cnt_list(o, p, tkey(o, r2, s)) by {
        assert(r2[s] == reps[perm[s] as int]);
    }
    assert forall|s: int, t: int| 0 <= s < n && 0 <= t < n && s != t implies tkey(o, r2, s) != tkey(o, r2, t) by {
        assert(r2[s] == reps[perm[s] as int]);
        assert(r2[t] == reps[perm[t] as int]);
        assert(perm[s] != perm[t]);
    }
    assert forall|m: int| 0 <= m < p.len() implies in_tbl(o, r2, n, prio(o, (#[trigger] p[m]) as int)) by {
        assert(in_tbl(o, reps, n, prio(o, p[m] as int)));
        let g = choose|g: int| 0 <= g < n && tkey(o, reps, g) == prio(o, p[m] as int);
        assert(covered(perm, perm.len() as int, g));
        let i = choose|i: int| 0 <= i < perm.len() && #[trigger] perm[i] == g;
        assert(r2[i] == reps[perm[i] as int]);
        assert(tkey(o, r2, i) == prio(o, p[m] as int));
    }
}

/// A table of `p` with its groups in priority order; the table unchanged when the sort's order is not a permutation.
pub fn sort_table(o: &OCols, reps: Vec<usize>, counts: Vec<u64>, Ghost(p): Ghost<Seq<usize>>) -> (r: (Vec<usize>, Vec<u64>))
    requires
        ocols_wf(*o),
        reps@.len() == counts@.len(),
        tbl_ok(*o, reps@, counts@, reps@.len() as int, p),
    ensures
        r.0@.len() == r.1@.len(),
        tbl_ok(*o, r.0@, r.1@, r.0@.len() as int, p),
{
    let n = reps.len();
    proof {
        lemma_tbl_facts(*o, reps@, counts@, n as int, p);
    }
    if n < 2 {
        return (reps, counts);
    }
    let perm = sort_groups(o, &reps);
    let mut seen: Vec<bool> = vec![false; n];
    let mut i: usize = 0;
    while i < n
        invariant
            n == perm@.len(),
            n == seen@.len(),
            i <= n,
            n == reps@.len(),
            reps@.len() == counts@.len(),
            tbl_ok(*o, reps@, counts@, n as int, p),
            forall|x: int| 0 <= x < n ==> #[trigger] perm@[x] < n,
            forall|s: int| 0 <= s < n && #[trigger] seen@[s] ==> covered(perm@, i as int, s),
            forall|x: int| 0 <= x < i ==> #[trigger] seen@[perm@[x] as int],
            forall|x: int, y: int| 0 <= x < i && 0 <= y < i && x != y ==> perm@[x] != perm@[y],
        decreases n - i,
    {
        let v = perm[i];
        if seen[v] {
            return (reps, counts);
        }
        let ghost s0 = seen@;
        seen.set(v, true);
        proof {
            assert forall|s: int| 0 <= s < n && #[trigger] seen@[s] implies covered(perm@, i + 1, s) by {
                if s != v {
                    assert(s0[s]);
                    assert(covered(perm@, i as int, s));
                    let x = choose|x: int| 0 <= x < i && #[trigger] perm@[x] == s;
                    assert(0 <= x < i + 1 && perm@[x] == s);
                } else {
                    assert(perm@[i as int] == s);
                }
            }
            assert forall|x: int| 0 <= x < i + 1 implies #[trigger] seen@[perm@[x] as int] by {
                if x < i {
                    assert(s0[perm@[x] as int]);
                }
            }
            assert forall|x: int, y: int| 0 <= x < i + 1 && 0 <= y < i + 1 && x != y implies perm@[x] != perm@[y] by {
                if x == i && y < i {
                    assert(s0[perm@[y] as int]);
                }
                if y == i && x < i {
                    assert(s0[perm@[x] as int]);
                }
            }
        }
        i = i + 1;
    }
    let mut s: usize = 0;
    while s < n
        invariant
            n == seen@.len(),
            n == perm@.len(),
            s <= n,
            n == reps@.len(),
            reps@.len() == counts@.len(),
            tbl_ok(*o, reps@, counts@, n as int, p),
            forall|t: int| 0 <= t < n && #[trigger] seen@[t] ==> covered(perm@, n as int, t),
            forall|t: int| 0 <= t < s ==> #[trigger] covered(perm@, n as int, t),
        decreases n - s,
    {
        if !seen[s] {
            return (reps, counts);
        }
        proof {
            assert(seen@[s as int]);
        }
        s = s + 1;
    }
    let mut r2: Vec<usize> = Vec::new();
    let mut c2: Vec<u64> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            n == perm@.len(),
            n == reps@.len(),
            n == counts@.len(),
            forall|x: int| 0 <= x < n ==> #[trigger] perm@[x] < n,
            i <= n,
            r2@.len() == i,
            c2@.len() == i,
            forall|x: int| 0 <= x < i ==> #[trigger] r2@[x] == reps@[perm@[x] as int] && c2@[x] == counts@[perm@[x] as int],
        decreases n - i,
    {
        let g = perm[i];
        r2.push(reps[g]);
        c2.push(counts[g]);
        i = i + 1;
    }
    proof {
        lemma_perm_tbl(*o, p, reps@, counts@, perm@, r2@, c2@);
    }
    (r2, c2)
}

/// The final table with its groups in priority order (so that the rows are checked in order with one comparison per
/// row).
pub fn order_table(o: &OCols, reps: Vec<usize>, counts: Vec<u64>, Ghost(l): Ghost<LCols>, Ghost(w): Ghost<Win>,
    Ghost(pd): Ghost<int>, Ghost(t1): Ghost<int>) -> (r: (Vec<usize>, Vec<u64>))
    requires
        ocols_wf(*o),
        final_ok(l, *o, w, pd, t1, reps@, counts@),
    ensures
        final_ok(l, *o, w, pd, t1, r.0@, r.1@),
{
    sort_table(o, reps, counts, Ghost(q_list(l, *o, w, 0, o.no as int)))
}

/// What `finalize` decides.
pub enum Outcome {
    /// The result rows, sorted.
    Rows(Vec<Vec<EVal>>),
    /// Some group counts more than int8 rows.
    CountError,
}

/// The ORDER BY key `o_orderpriority` as an executable key.
fn order_keys() -> (keys: Vec<EOrderKey>)
    ensures view_keys(keys@) == ast_order_keys(),
{
    let mut keys: Vec<EOrderKey> = Vec::new();
    keys.push(EOrderKey { col: 0, desc: false, nulls_first: false });
    proof {
        assert(view_keys(keys@) =~= ast_order_keys());
    }
    keys
}

/// The priority bytes of row `r`, copied.
fn prio_bytes(o: &OCols, r: usize) -> (v: Vec<u8>)
    requires ocols_wf(*o), r < o.no,
    ensures v@ == prio(*o, r as int),
{
    let (a, b) = prio_extent(o, r);
    let mut v: Vec<u8> = Vec::new();
    let mut i = a;
    while i < b
        invariant a <= i <= b <= o.pbytes@.len(), v@ == o.pbytes@.subrange(a as int, i as int),
        decreases b - i,
    {
        v.push(o.pbytes[i]);
        i = i + 1;
        proof {
            assert(v@ =~= o.pbytes@.subrange(a as int, i as int));
        }
    }
    v
}

/// The outcome of the statement from the final table.
pub fn finalize(o: &OCols, reps: &Vec<usize>, counts: &Vec<u64>, Ghost(l): Ghost<LCols>, Ghost(w): Ghost<Win>,
    Ghost(pd): Ghost<int>, Ghost(t1): Ghost<int>) -> (r: Outcome)
    requires
        ocols_wf(*o),
        final_ok(l, *o, w, pd, t1, reps@, counts@),
    ensures
        r matches Outcome::Rows(rows) ==> group_caps(q4_spec(l, pd, t1), crows(*o))
            && result_ok(q4_spec(l, pd, t1), ast_order_keys(), 0, None, crows(*o), view_rows(rows@)),
        r is CountError ==> exists|k: Row| #[trigger] gcount(q4_spec(l, pd, t1), crows(*o), k) > int8_max(),
{
    proof {
        lemma_final_table(l, *o, w, pd, t1, reps@, counts@);
    }
    let n = reps.len();
    let mut rows: Vec<Vec<EVal>> = Vec::new();
    let mut t: usize = 0;
    while t < n
        invariant
            ocols_wf(*o),
            final_ok(l, *o, w, pd, t1, reps@, counts@),
            n == reps@.len(),
            n == counts@.len(),
            forall|x: int| 0 <= x < n ==> (#[trigger] reps@[x]) < o.no,
            forall|x: int| 0 <= x < n ==> gcount(q4_spec(l, pd, t1), crows(*o), #[trigger] key_row(*o, reps@[x])) == counts@[x],
            t <= n,
            rows@.len() == t,
            forall|x: int| 0 <= x < t ==> (#[trigger] counts@[x]) <= int8_max(),
            forall|x: int| 0 <= x < t ==> view_row((#[trigger] rows@[x])@) == group_row(*o, reps@[x], counts@[x]),
        decreases n - t,
    {
        let c = counts[t];
        if c > 0x7fff_ffff_ffff_ffff {
            proof {
                assert(gcount(q4_spec(l, pd, t1), crows(*o), key_row(*o, reps@[t as int])) > int8_max());
            }
            return Outcome::CountError;
        }
        let v = prio_bytes(o, reps[t]);
        let mut row: Vec<EVal> = Vec::new();
        row.push(EVal::Text(v));
        row.push(EVal::Int(c as i64));
        proof {
            assert(view_row(row@) =~= group_row(*o, reps@[t as int], c));
        }
        rows.push(row);
        t = t + 1;
    }
    let keys = order_keys();
    let ghost u = view_rows(rows@);
    let sorted = sort_rows_exec(&keys, rows);
    proof {
        assert forall|x: int| 0 <= x < n implies #[trigger] u[x] == group_row(*o, reps@[x], counts@[x]) by {}
        lemma_rows_result(l, *o, w, pd, t1, reps@, counts@, u);
        lemma_group_caps(l, *o, w, pd, t1, reps@, counts@);
    }
    Outcome::Rows(sorted)
}

} // verus!
