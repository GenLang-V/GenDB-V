//! From the picked supplier rows to the fixed claim.
//!
//! Supplier row `i` contributes an output row exactly when its key is a group key whose SUM is the largest one `m`
//! (`pick_of`); the group keys are distinct, so it contributes at most one row, `out_row_of(S[i], m)`
//! (`lemma_row_part`). Hence the body's rows are the output rows of the picked supplier rows in row order
//! (`lemma_body_picks`). On the general path `emit_rows` builds them from the stored text columns and `query` sorts
//! them by `s_suppkey` (`sort_rows_exec`), which is the canonical sorted output `denote_top` of every bound database
//! (`lemma_rows_all`, through `bridge::order::lemma_denote_top_ok`). On the fast path `emit_columns` writes the
//! picks, already in key order, as columns (`lemma_cols_all`).
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::relation::product_rows;
use crate::spec::order::*;
use crate::gendb_entry::bound_db;
use crate::gendb_entry::stores::{Stores, StoresView};
use crate::query::{param_domain, query_spec_at, lemma_query_wf_at};
use crate::exec::value::{EVal, ERow, view_row};
use crate::exec::ast::{EOrderKey, view_order_keys};
use crate::exec::relational::order::sort_rows_exec;
use crate::gendb_entry::results::{ResultColumn, ResultColumns, columns_wf, column_wf, columns_view, column_value, text_column, push_text, lemma_columns_view_eq};
use crate::bridge::order::lemma_denote_top_ok;
use crate::link::query::*;
use crate::link::join::{keep, lemma_keep_push, lemma_keep_none, lemma_keep_append};
use crate::link::outcome::{lemma_view_rows, lemma_view_rows_push, lemma_outcome_sorted};
use crate::stores::flat_supplier::interface as si;
use crate::agent::common::selection::{range_filter, lemma_range_filter_bounds, lemma_range_filter_has, lemma_range_filter_members};
use crate::agent::normal::*;
use crate::agent::cols::*;
use crate::agent::groups::*;
use crate::agent::body::*;

verus! {

/// Supplier row `i` is picked: its key is a group key whose SUM is `m`.
pub open spec fn pick_of(g: QuerySpec, xs: Seq<Row>, srows: Seq<Row>, m: int) -> spec_fn(int) -> bool {
    |i: int| gkeys(g, xs).contains(seq![srows[i][0]]) && gsum(g, xs, seq![srows[i][0]], 0) == m
}

/// The output row of supplier row `s` with the SUM `m`: `s_suppkey, s_name, s_address, s_phone, total_revenue`.
pub open spec fn out_row_of(s: Row, m: int) -> Row {
    seq![s[0], s[1], s[2], s[4], Val::Num { coeff: m, scale: 4 }]
}

/// The output rows of the supplier rows listed in `idxs`.
pub open spec fn picked_rows(srows: Seq<Row>, idxs: Seq<int>, m: int) -> Seq<Row> {
    idxs.map_values(|i: int| out_row_of(srows[i], m))
}

/// One more left row of a product: its pairs with every right row come last.
pub proof fn lemma_product_push(a: Seq<Row>, x: Row, b: Seq<Row>)
    ensures product_rows(a.push(x), b) == product_rows(a, b) + b.map_values(|r: Row| x + r),
{
    assert(a.push(x).drop_last() =~= a);
}

/// A condition that holds on exactly one row `t[j]` keeps that row.
pub proof fn lemma_keep_single(t: Seq<Row>, f: spec_fn(Row) -> bool, j: int)
    requires
        0 <= j < t.len(),
        f(t[j]),
        forall|i: int| 0 <= i < t.len() && i != j ==> !f(#[trigger] t[i]),
    ensures keep(t, f) == seq![t[j]],
    decreases t.len(),
{
    let d = t.drop_last();
    assert(t == d.push(t.last()));
    lemma_keep_push(d, t.last(), f);
    if j == t.len() - 1 {
        assert forall|i: int| 0 <= i < d.len() implies !f(#[trigger] d[i]) by {
            assert(d[i] == t[i]);
        }
        lemma_keep_none(d, f);
        assert(Seq::<Row>::empty().push(t[j]) =~= seq![t[j]]);
    } else {
        assert forall|i: int| 0 <= i < d.len() && i != j implies !f(#[trigger] d[i]) by {
            assert(d[i] == t[i]);
        }
        assert(d[j] == t[j]);
        lemma_keep_single(d, f, j);
        assert(!f(t[t.len() - 1]));
    }
}

/// The body's rows of one supplier row `S[i]`: its output row when picked, none otherwise.
pub proof fn lemma_row_part(lrows: Seq<Row>, b: QBounds, srows: Seq<Row>, m: int, i: int)
    requires li_rows_ok(lrows), supp_rows_ok(srows), 0 <= i < srows.len(),
    ensures ({
        let g = q_spec(b);
        let xs = xs_of(lrows);
        keep(grp_rows(g, xs).map_values(|r: Row| srows[i] + r), cond_of(m)).map_values(|pr: Row| select(pr, out_cols()))
            == if pick_of(g, xs, srows, m)(i) { seq![out_row_of(srows[i], m)] } else { Seq::<Row>::empty() }
    }),
{
    let g = q_spec(b);
    let xs = xs_of(lrows);
    let s = srows[i];
    let gk = gkeys(g, xs);
    let rr = grp_rows(g, xs);
    let t = rr.map_values(|r: Row| s + r);
    let f = cond_of(m);
    let key = seq![s[0]];
    lemma_gkeys(g, xs);
    // `t[j]` passes exactly when group `j` is the key `[s_suppkey]` with SUM `m`
    assert forall|j: int| 0 <= j < t.len() implies #[trigger] f(t[j]) == (gk[j] == key && gsum(g, xs, gk[j], 0) == m) by {
        lemma_grp_row(lrows, b, j);
        assert(gk.contains(gk[j]));
        lemma_gkey_shape(lrows, b, gk[j]);
        assert(t[j] == s + rr[j]);
        assert(t[j][0] == s[0] && t[j][7] == rr[j][0] && t[j][8] == rr[j][1]);
        if gk[j][0] == s[0] {
            assert(gk[j] =~= key);
        }
    }
    if pick_of(g, xs, srows, m)(i) {
        let j = choose|j: int| 0 <= j < gk.len() && gk[j] == key;
        assert forall|i2: int| 0 <= i2 < t.len() && i2 != j implies !f(#[trigger] t[i2]) by {
            assert(gk[i2] != gk[j]);
        }
        lemma_keep_single(t, f, j);
        lemma_grp_row(lrows, b, j);
        assert(select(t[j], out_cols()) =~= out_row_of(s, m));
        assert(seq![t[j]].map_values(|pr: Row| select(pr, out_cols())) =~= seq![out_row_of(s, m)]);
    } else {
        assert forall|j: int| 0 <= j < t.len() implies !f(#[trigger] t[j]) by {
            if f(t[j]) {
                assert(gk.contains(gk[j]));
            }
        }
        lemma_keep_none(t, f);
        assert(Seq::<Row>::empty().map_values(|pr: Row| select(pr, out_cols())) =~= Seq::<Row>::empty());
    }
}

/// The body's rows over the first `hi` supplier rows are the output rows of the picked ones among them.
pub proof fn lemma_body_picks(lrows: Seq<Row>, b: QBounds, srows: Seq<Row>, m: int, hi: int)
    requires li_rows_ok(lrows), supp_rows_ok(srows), 0 <= hi <= srows.len(),
    ensures ({
        let g = q_spec(b);
        let xs = xs_of(lrows);
        body_rows(srows.take(hi), grp_rows(g, xs), m) == picked_rows(srows, range_filter(0, hi, pick_of(g, xs, srows, m)), m)
    }),
    decreases hi,
{
    let g = q_spec(b);
    let xs = xs_of(lrows);
    let rr = grp_rows(g, xs);
    let f = cond_of(m);
    let p = pick_of(g, xs, srows, m);
    if hi == 0 {
        assert(srows.take(0) =~= Seq::<Row>::empty());
        assert(product_rows(Seq::<Row>::empty(), rr) == Seq::<Row>::empty());
        assert(keep(Seq::<Row>::empty(), f) == Seq::<Row>::empty());
        assert(body_rows(srows.take(0), rr, m) =~= Seq::<Row>::empty());
        assert(picked_rows(srows, range_filter(0, 0, p), m) =~= Seq::<Row>::empty());
    } else {
        lemma_body_picks(lrows, b, srows, m, hi - 1);
        let a = srows.take(hi - 1);
        let s = srows[hi - 1];
        assert(srows.take(hi) =~= a.push(s));
        lemma_product_push(a, s, rr);
        let part = rr.map_values(|r: Row| s + r);
        lemma_keep_append(product_rows(a, rr), part, f);
        let sel = |pr: Row| select(pr, out_cols());
        assert((keep(product_rows(a, rr), f) + keep(part, f)).map_values(sel)
            =~= keep(product_rows(a, rr), f).map_values(sel) + keep(part, f).map_values(sel));
        lemma_row_part(lrows, b, srows, m, hi - 1);
        let r0 = range_filter(0, hi - 1, p);
        if p(hi - 1) {
            assert(range_filter(0, hi, p) == r0.push(hi - 1));
            assert(picked_rows(srows, r0.push(hi - 1), m) =~= picked_rows(srows, r0, m) + seq![out_row_of(s, m)]);
        } else {
            assert(range_filter(0, hi, p) == r0);
            assert(picked_rows(srows, r0, m) + Seq::<Row>::empty() =~= picked_rows(srows, r0, m));
        }
    }
}

/// A copy of the bytes of a text value.
pub fn to_vec(s: &[u8]) -> (v: Vec<u8>)
    ensures v@ == s@,
{
    let n = s.len();
    let mut v: Vec<u8> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant n == s@.len(), i <= n, v@ == s@.subrange(0, i as int),
        decreases n - i,
    {
        v.push(s[i]);
        i = i + 1;
        assert(v@ =~= s@.subrange(0, i as int));
    }
    assert(s@.subrange(0, n as int) =~= s@);
    v
}

/// The output row of supplier row `i` with the SUM `m`, from the stored columns.
pub fn out_row(stores: &mut Stores, k: &SuppKeys, i: usize, m: i128, Ghost(srels): Ghost<Seq<Seq<Row>>>) -> (row: Vec<EVal>)
    requires si::represents(old(stores)@.flat_supplier, srels), keys_match(*k, srels[0]), i < k.ns,
    ensures final(stores)@ == old(stores)@, view_row(row@) == out_row_of(srels[0][i as int], m as int),
{
    let name = si::read_s_name_at(&mut stores.flat_supplier, i, Ghost(srels));
    let addr = si::read_s_address_at(&mut stores.flat_supplier, i, Ghost(srels));
    let phone = si::read_s_phone_at(&mut stores.flat_supplier, i, Ghost(srels));
    let mut row: Vec<EVal> = Vec::new();
    row.push(EVal::Int(k.keys[i]));
    row.push(EVal::Text(to_vec(name)));
    row.push(EVal::Text(to_vec(addr)));
    row.push(EVal::Text(to_vec(phone)));
    row.push(EVal::Num { coeff: m, scale: 4 });
    proof {
        assert(view_row(row@) =~= out_row_of(srels[0][i as int], m as int));
    }
    row
}

/// `push_text` by one bulk copy of the value's bytes.
pub fn push_bytes(offsets: &mut Vec<usize>, bytes: &mut Vec<u8>, value: &[u8])
    requires
        old(offsets)@.len() >= 1,
        old(offsets)@.last() == old(bytes)@.len(),
        old(bytes)@.len() + value@.len() <= usize::MAX,
    ensures
        final(bytes)@ == old(bytes)@ + value@,
        final(offsets)@ == old(offsets)@.push(final(bytes)@.len() as usize),
        final(offsets)@.last() == final(bytes)@.len(),
{
    bytes.extend_from_slice(value);
    proof {
        assert forall|i: int| 0 <= i < bytes@.len() implies #[trigger] bytes@[i] == (old(bytes)@ + value@)[i] by {
            if i >= old(bytes)@.len() {
                assert(cloned::<u8>(value@[i - old(bytes)@.len()], bytes@[i]));
            }
        }
        assert(bytes@ =~= old(bytes)@ + value@);
    }
    let len = bytes.len();
    offsets.push(len);
}

/// A text column `col` of the `n` rows `srows`, read as one range from row 0: offsets `off` (as stored) and the bytes
/// from `off[0]` to `off[n]`.
pub open spec fn text_range_ok(off: Seq<i64>, bytes: Seq<u8>, srows: Seq<Row>, col: int, n: int) -> bool {
    &&& off.len() == n + 1
    &&& 0 <= off[0]
    &&& forall|a: int, b: int| 0 <= a <= b <= n ==> off[a] <= off[b]
    &&& bytes.len() == off[n] - off[0]
    &&& forall|j: int| 0 <= j < n ==> #[trigger] srows[j][col] == Val::Text(bytes.subrange(off[j] - off[0], off[j + 1] - off[0]))
}

/// The bytes of row `i` of a text column read as one range (`text_range_ok`).
pub fn text_of<'a>(off: &[i64], bytes: &'a [u8], i: usize, Ghost(srows): Ghost<Seq<Row>>, Ghost(col): Ghost<int>,
    Ghost(n): Ghost<int>) -> (r: &'a [u8])
    requires text_range_ok(off@, bytes@, srows, col, n), i < n,
    ensures srows[i as int][col] == Val::Text(r@),
{
    proof {
        assert(off@[0] <= off@[i as int] <= off@[i + 1] <= off@[n]);
    }
    let a = (off[i] - off[0]) as usize;
    let b = (off[i + 1] - off[0]) as usize;
    let (_, tail) = bytes.split_at(a);
    let (v, _) = tail.split_at(b - a);
    proof {
        assert(v@ =~= bytes@.subrange(a as int, b as int));
        assert(srows[i as int][col] == Val::Text(bytes@.subrange(off@[i as int] - off@[0], off@[i + 1] - off@[0])));
    }
    v
}

/// The output rows of the supplier rows listed in `idxs` (row positions `sel`) as a columnar answer: `s_suppkey`,
/// `s_name`, `s_address`, `s_phone` and the SUM `m` (no allocation per row).
pub fn emit_columns(stores: &mut Stores, k: &SuppKeys, idxs: &Vec<usize>, m: i128, Ghost(srels): Ghost<Seq<Seq<Row>>>,
    Ghost(sel): Ghost<Seq<int>>) -> (r: Option<ResultColumns>)
    requires
        si::represents(old(stores)@.flat_supplier, srels),
        keys_match(*k, srels[0]),
        idxs_ok(idxs@, sel, k.ns),
    ensures
        final(stores)@ == old(stores)@,
        r matches Some(cols) ==> columns_wf(cols) && columns_view(cols) == picked_rows(srels[0], sel, m as int),
{
    let n = idxs.len();
    let ghost s0 = stores@;
    let ghost srows = srels[0];
    let ns = k.ns;
    if ns == 0 {
        return None;
    }
    // each text column as one range of all supplier rows (two requests each), sliced per picked row
    let (n_off, n_bytes) = si::read_s_name_range(&mut stores.flat_supplier, 0, ns, Ghost(srels));
    let (a_off, a_bytes) = si::read_s_address_range(&mut stores.flat_supplier, 0, ns, Ghost(srels));
    let (p_off, p_bytes) = si::read_s_phone_range(&mut stores.flat_supplier, 0, ns, Ghost(srels));
    proof {
        assert forall|j: int| 0 <= j < ns implies #[trigger] srows[j][1]
            == Val::Text(n_bytes@.subrange(n_off@[j] - n_off@[0], n_off@[j + 1] - n_off@[0])) by {
            assert(srels[0][0 + j] == srows[j]);
        }
        assert forall|j: int| 0 <= j < ns implies #[trigger] srows[j][2]
            == Val::Text(a_bytes@.subrange(a_off@[j] - a_off@[0], a_off@[j + 1] - a_off@[0])) by {
            assert(srels[0][0 + j] == srows[j]);
        }
        assert forall|j: int| 0 <= j < ns implies #[trigger] srows[j][4]
            == Val::Text(p_bytes@.subrange(p_off@[j] - p_off@[0], p_off@[j + 1] - p_off@[0])) by {
            assert(srels[0][0 + j] == srows[j]);
        }
    }
    let mut keys: Vec<i64> = Vec::with_capacity(n);
    let mut sums: Vec<i128> = Vec::with_capacity(n);
    let (mut no, mut nb) = text_column();
    let (mut ao, mut ab) = text_column();
    let (mut po, mut pb) = text_column();
    let mut t: usize = 0;
    while t < n
        invariant
            n == idxs@.len(),
            t <= n,
            idxs_ok(idxs@, sel, k.ns),
            keys_match(*k, srows),
            ns == k.ns, ns >= 1,
            text_range_ok(n_off@, n_bytes@, srows, 1, ns as int),
            text_range_ok(a_off@, a_bytes@, srows, 2, ns as int),
            text_range_ok(p_off@, p_bytes@, srows, 4, ns as int),
            srows == srels[0],
            si::represents(stores@.flat_supplier, srels),
            stores@ == s0,
            s0 == old(stores)@,
            keys@.len() == t,
            sums@.len() == t,
            no@.len() == t + 1, ao@.len() == t + 1, po@.len() == t + 1,
            no@.last() == nb@.len(), ao@.last() == ab@.len(), po@.last() == pb@.len(),
            forall|i: int| 0 <= i < t ==> #[trigger] no@[i] <= no@[i + 1] && no@[i + 1] <= nb@.len(),
            forall|i: int| 0 <= i < t ==> #[trigger] ao@[i] <= ao@[i + 1] && ao@[i + 1] <= ab@.len(),
            forall|i: int| 0 <= i < t ==> #[trigger] po@[i] <= po@[i + 1] && po@[i + 1] <= pb@.len(),
            forall|i: int| 0 <= i < t ==> Val::Int(#[trigger] keys@[i] as int) == srows[sel[i]][0] && sums@[i] == m,
            forall|i: int| 0 <= i < t ==> Val::Text(nb@.subrange(#[trigger] no@[i] as int, no@[i + 1] as int)) == srows[sel[i]][1],
            forall|i: int| 0 <= i < t ==> Val::Text(ab@.subrange(#[trigger] ao@[i] as int, ao@[i + 1] as int)) == srows[sel[i]][2],
            forall|i: int| 0 <= i < t ==> Val::Text(pb@.subrange(#[trigger] po@[i] as int, po@[i + 1] as int)) == srows[sel[i]][4],
        decreases n - t,
    {
        let i = idxs[t];
        proof {
            assert(i as int == sel[t as int]);
        }
        let name = text_of(n_off, n_bytes, i, Ghost(srows), Ghost(1int), Ghost(ns as int));
        let addr = text_of(a_off, a_bytes, i, Ghost(srows), Ghost(2int), Ghost(ns as int));
        let phone = text_of(p_off, p_bytes, i, Ghost(srows), Ghost(4int), Ghost(ns as int));
        keys.push(k.keys[i]);
        sums.push(m);
        if nb.len() > usize::MAX - name.len() || ab.len() > usize::MAX - addr.len() || pb.len() > usize::MAX - phone.len() {
            // never: the bytes of a stored column fit memory (the caller then emits rows)
            return None;
        }
        let ghost (no0, nb0, ao0, ab0, po0, pb0) = (no@, nb@, ao@, ab@, po@, pb@);
        push_bytes(&mut no, &mut nb, name);
        push_bytes(&mut ao, &mut ab, addr);
        push_bytes(&mut po, &mut pb, phone);
        proof {
            assert(srows[i as int][0] == Val::Int(k.keys@[i as int] as int));
            assert forall|u: int| 0 <= u < t + 1 implies Val::Text(nb@.subrange(#[trigger] no@[u] as int, no@[u + 1] as int)) == srows[sel[u]][1] by {
                if u < t {
                    assert(nb@.subrange(no@[u] as int, no@[u + 1] as int) =~= nb0.subrange(no0[u] as int, no0[u + 1] as int));
                } else {
                    assert(nb@.subrange(no@[u] as int, no@[u + 1] as int) =~= name@);
                }
            }
            assert forall|u: int| 0 <= u < t + 1 implies Val::Text(ab@.subrange(#[trigger] ao@[u] as int, ao@[u + 1] as int)) == srows[sel[u]][2] by {
                if u < t {
                    assert(ab@.subrange(ao@[u] as int, ao@[u + 1] as int) =~= ab0.subrange(ao0[u] as int, ao0[u + 1] as int));
                } else {
                    assert(ab@.subrange(ao@[u] as int, ao@[u + 1] as int) =~= addr@);
                }
            }
            assert forall|u: int| 0 <= u < t + 1 implies Val::Text(pb@.subrange(#[trigger] po@[u] as int, po@[u + 1] as int)) == srows[sel[u]][4] by {
                if u < t {
                    assert(pb@.subrange(po@[u] as int, po@[u + 1] as int) =~= pb0.subrange(po0[u] as int, po0[u + 1] as int));
                } else {
                    assert(pb@.subrange(po@[u] as int, po@[u + 1] as int) =~= phone@);
                }
            }
        }
        t = t + 1;
    }
    let ghost (kv, sv) = (keys@, sums@);
    let ghost (nov, nbv, aov, abv, pov, pbv) = (no@, nb@, ao@, ab@, po@, pb@);
    let mut columns: Vec<ResultColumn> = Vec::new();
    columns.push(ResultColumn::Int(keys));
    columns.push(ResultColumn::Text { offsets: no, bytes: nb });
    columns.push(ResultColumn::Text { offsets: ao, bytes: ab });
    columns.push(ResultColumn::Text { offsets: po, bytes: pb });
    columns.push(ResultColumn::Num { coeffs: sums, scale: 4 });
    proof {
        assert(columns@.len() == 5);
        assert(columns@[0] is Int && columns@[0]->Int_0@ == kv);
        assert(columns@[1] is Text && columns@[1]->Text_offsets@ == nov && columns@[1]->Text_bytes@ == nbv);
        assert(columns@[2] is Text && columns@[2]->Text_offsets@ == aov && columns@[2]->Text_bytes@ == abv);
        assert(columns@[3] is Text && columns@[3]->Text_offsets@ == pov && columns@[3]->Text_bytes@ == pbv);
        assert(columns@[4] is Num && columns@[4]->Num_coeffs@ == sv && columns@[4]->Num_scale == 4);
    }
    let r = ResultColumns { rows: n, columns };
    proof {
        let rows = picked_rows(srows, sel, m as int);
        assert forall|i: int, cc: int| 0 <= i < rows.len() && 0 <= cc < r.columns@.len() implies
            #[trigger] rows[i][cc] == column_value(r.columns@[cc], i) by {
            assert(rows[i] == out_row_of(srows[sel[i]], m as int));
            if cc == 0 {
                assert(column_value(r.columns@[0], i) == Val::Int(kv[i] as int));
            } else if cc == 1 {
                assert(column_value(r.columns@[1], i) == Val::Text(nbv.subrange(nov[i] as int, nov[i + 1] as int)));
            } else if cc == 2 {
                assert(column_value(r.columns@[2], i) == Val::Text(abv.subrange(aov[i] as int, aov[i + 1] as int)));
            } else if cc == 3 {
                assert(column_value(r.columns@[3], i) == Val::Text(pbv.subrange(pov[i] as int, pov[i + 1] as int)));
            } else {
                assert(column_value(r.columns@[4], i) == Val::Num { coeff: sv[i] as int, scale: 4 });
            }
        }
        assert forall|i: int| 0 <= i < rows.len() implies #[trigger] rows[i].len() == r.columns@.len() by {
            assert(rows[i] == out_row_of(srows[sel[i]], m as int));
        }
        lemma_columns_view_eq(r, rows);
        assert forall|cc: int| 0 <= cc < r.columns@.len() implies column_wf(#[trigger] r.columns@[cc], r.rows as nat) by {}
    }
    Some(r)
}

/// `idxs` lists the row positions `sel`, each below `ns`.
pub open spec fn idxs_ok(idxs: Seq<usize>, sel: Seq<int>, ns: usize) -> bool {
    &&& idxs.len() == sel.len()
    &&& forall|t: int| 0 <= t < sel.len() ==> (#[trigger] idxs[t]) as int == sel[t] && sel[t] < ns
}

/// The output rows of the supplier rows listed in `idxs` (row positions `sel`).
pub fn emit_rows(stores: &mut Stores, k: &SuppKeys, idxs: &Vec<usize>, m: i128, Ghost(srels): Ghost<Seq<Seq<Row>>>,
    Ghost(sel): Ghost<Seq<int>>) -> (rows: Vec<ERow>)
    requires
        si::represents(old(stores)@.flat_supplier, srels),
        keys_match(*k, srels[0]),
        idxs_ok(idxs@, sel, k.ns),
    ensures
        final(stores)@ == old(stores)@,
        view_rows(rows@) == picked_rows(srels[0], sel, m as int),
{
    let mut rows: Vec<ERow> = Vec::new();
    let mut t: usize = 0;
    let ghost s0 = stores@;
    proof {
        lemma_view_rows(rows@);
        assert(sel.take(0) =~= Seq::<int>::empty());
        assert(picked_rows(srels[0], sel.take(0), m as int) =~= Seq::<Row>::empty());
    }
    while t < idxs.len()
        invariant
            t <= idxs@.len(),
            idxs@.len() == sel.len(),
            idxs_ok(idxs@, sel, k.ns),
            si::represents(stores@.flat_supplier, srels),
            stores@ == s0,
            s0 == old(stores)@,
            keys_match(*k, srels[0]),
            view_rows(rows@) == picked_rows(srels[0], sel.take(t as int), m as int),
        decreases idxs@.len() - t,
    {
        let i = idxs[t];
        let row = out_row(stores, k, i, m, Ghost(srels));
        proof {
            lemma_view_rows_push(rows@, row);
            assert(sel.take(t + 1) =~= sel.take(t as int).push(sel[t as int]));
            assert(picked_rows(srels[0], sel.take(t + 1), m as int)
                =~= picked_rows(srels[0], sel.take(t as int), m as int).push(out_row_of(srels[0][i as int], m as int)));
        }
        rows.push(row);
        t = t + 1;
    }
    proof {
        assert(sel.take(sel.len() as int) =~= sel);
    }
    rows
}

/// `ORDER BY s_suppkey` as executable keys.
pub fn order_keys() -> (keys: Vec<EOrderKey>)
    ensures view_order_keys(keys@) == ast_order_keys(),
{
    let mut keys: Vec<EOrderKey> = Vec::new();
    keys.push(EOrderKey { col: 0, desc: false, nulls_first: false });
    proof {
        assert(view_order_keys(keys@) =~= ast_order_keys());
    }
    keys
}

/// The rows of the picked supplier rows, sorted by `s_suppkey`, are an allowed output of every bound database.
pub proof fn lemma_rows_all(sv: StoresView, c: Cols, k: SuppKeys, lrels: Seq<Seq<Row>>, srels: Seq<Seq<Row>>, ps: Seq<Literal>,
    b: QBounds, t1: int, sel: Seq<int>)
    requires
        read_facts(sv, c, k, lrels, srels, ps),
        bounds_ok(ps, b, t1),
        group_caps(q_spec(b), crows(c)),
        sel == range_filter(0, k.ns as int, pick_of(q_spec(b), crows(c), srels[0], max_sum(q_spec(b), crows(c)))),
    ensures
        forall|db: Database| #[trigger] bound_db(sv, db) ==> ordered_ok(db, query_spec_at(ps), Ok::<Relation, SqlError>(
            sort_rows(ast_order_keys(), picked_rows(srels[0], sel, max_sum(q_spec(b), crows(c)))))),
{
    let g = q_spec(b);
    let m = max_sum(g, crows(c));
    let srows = srels[0];
    let out = picked_rows(srows, sel, m);
    assert forall|db: Database| #[trigger] bound_db(sv, db) implies ordered_ok(db, query_spec_at(ps), Ok::<Relation, SqlError>(
        sort_rows(ast_order_keys(), out))) by {
        lemma_bound(sv, db, c, k, lrels, srels, ps);
        let lrows = db.tables[0];
        assert(supp_rows_ok(srows)) by {
            assert forall|j: int| 0 <= j < srows.len() implies (#[trigger] srows[j]).len() == 7 && srows[j][0] is Int by {
                assert(keys_match(k, srows));
            }
        }
        assert(db_hyps(db, lrows, srows));
        assert(xs_of(lrows) == crows(c));
        lemma_body_ok(db, lrows, srows, ps, b, t1);
        lemma_body_picks(lrows, b, srows, m, srows.len() as int);
        assert(srows.take(srows.len() as int) =~= srows);
        lemma_query_shape(ps);
        lemma_query_wf_at(ps);
        lemma_denote_top_ok(db, query_spec_at(ps));
        let s = sort_rows(ast_order_keys(), out);
        assert(slice_rows(s, 0, None) =~= s);
    }
}

/// A range filter lists its rows in strictly increasing order (so without duplicates).
pub proof fn lemma_range_filter_increasing(lo: int, hi: int, p: spec_fn(int) -> bool)
    ensures
        forall|t: int, u: int| 0 <= t < u < range_filter(lo, hi, p).len() ==>
            #[trigger] range_filter(lo, hi, p)[t] < #[trigger] range_filter(lo, hi, p)[u],
        range_filter(lo, hi, p).no_duplicates(),
    decreases hi - lo,
{
    if hi > lo {
        lemma_range_filter_increasing(lo, hi - 1, p);
        lemma_range_filter_bounds(lo, hi - 1, p);
        let s = range_filter(lo, hi - 1, p);
        let s2 = range_filter(lo, hi, p);
        assert forall|t: int, u: int| 0 <= t < u < s2.len() implies #[trigger] s2[t] < #[trigger] s2[u] by {
            if u < s.len() {
                assert(s2[t] == s[t] && s2[u] == s[u]);
            } else {
                assert(s2[t] == s[t]);
            }
        }
    }
}

/// Supplier rows `idxs` with strictly increasing keys, exactly the rows satisfying `pk`: the same multiset of rows
/// as the canonical selection `range_filter(0, ns, pk)`.
pub proof fn lemma_sel_perm(keys: Seq<i64>, pk: spec_fn(int) -> bool, idxs: Seq<usize>)
    requires crate::agent::fast::picks_ok(idxs, keys, pk),
    ensures ({
        let sel = idxs.map_values(|i: usize| i as int);
        sel.to_multiset() == range_filter(0, keys.len() as int, pk).to_multiset()
    }),
{
    let ns = keys.len() as int;
    let sel = idxs.map_values(|i: usize| i as int);
    let rf = range_filter(0, ns, pk);
    lemma_range_filter_increasing(0, ns, pk);
    lemma_range_filter_bounds(0, ns, pk);
    assert(sel.no_duplicates()) by {
        assert forall|t: int, u: int| 0 <= t < sel.len() && 0 <= u < sel.len() && t != u implies sel[t] != sel[u] by {
            if t < u {
                assert(keys[idxs[t] as int] < keys[idxs[u] as int]);
            } else {
                assert(keys[idxs[u] as int] < keys[idxs[t] as int]);
            }
        }
    }
    assert forall|x: int| sel.contains(x) <==> rf.contains(x) by {
        if sel.contains(x) {
            let t = choose|t: int| 0 <= t < sel.len() && sel[t] == x;
            assert(idxs[t] < keys.len());
            assert(pk(x));
            lemma_range_filter_has(0, ns, pk, x);
        }
        if rf.contains(x) {
            let t = choose|t: int| 0 <= t < rf.len() && rf[t] == x;
            lemma_range_filter_members(0, ns, pk, t);
            let u = choose|u: int| 0 <= u < idxs.len() && idxs[u] == x;
            assert(sel[u] == x);
        }
    }
    lemma_nodup_same_multiset(sel, rf);
}

/// The output rows of supplier rows with strictly increasing keys are sorted by `s_suppkey`.
pub proof fn lemma_out_sorted(srows: Seq<Row>, k: SuppKeys, idxs: Seq<usize>, m: int)
    requires
        keys_match(k, srows),
        forall|t: int| 0 <= t < idxs.len() ==> (#[trigger] idxs[t]) < k.keys@.len(),
        forall|t: int, u: int| 0 <= t < u < idxs.len() ==> k.keys@[#[trigger] idxs[t] as int] < k.keys@[#[trigger] idxs[u] as int],
    ensures sorted_by(ast_order_keys(), picked_rows(srows, idxs.map_values(|i: usize| i as int), m)),
{
    let out = picked_rows(srows, idxs.map_values(|i: usize| i as int), m);
    assert forall|t: int, u: int| 0 <= t < u < out.len() implies keys_cmp(ast_order_keys(), #[trigger] out[t], #[trigger] out[u]) <= 0 by {
        let (i, j) = (idxs[t] as int, idxs[u] as int);
        assert(k.keys@[i] < k.keys@[j]);
        assert(srows[i][0] == Val::Int(k.keys@[i] as int));
        assert(srows[j][0] == Val::Int(k.keys@[j] as int));
        assert(out[t] == out_row_of(srows[i], m));
        assert(out[u] == out_row_of(srows[j], m));
        let ks = ast_order_keys();
        assert(key_cmp(ks[0], out[t], out[u]) == -1);
        assert(ks.drop_first().len() == 0);
    }
}

/// Rows of supplier rows `idxs` with strictly increasing keys, exactly the picked ones: an allowed output of every
/// bound database (a sorted permutation of the body's rows).
pub proof fn lemma_cols_all(sv: StoresView, c: Cols, k: SuppKeys, lrels: Seq<Seq<Row>>, srels: Seq<Seq<Row>>, ps: Seq<Literal>,
    b: QBounds, t1: int, idxs: Seq<usize>)
    requires
        read_facts(sv, c, k, lrels, srels, ps),
        bounds_ok(ps, b, t1),
        group_caps(q_spec(b), crows(c)),
        crate::agent::fast::picks_ok(idxs, k.keys@, pick_of(q_spec(b), crows(c), srels[0], max_sum(q_spec(b), crows(c)))),
    ensures
        forall|db: Database| #[trigger] bound_db(sv, db) ==> ordered_ok(db, query_spec_at(ps), Ok::<Relation, SqlError>(
            picked_rows(srels[0], idxs.map_values(|i: usize| i as int), max_sum(q_spec(b), crows(c))))),
{
    let g = q_spec(b);
    let m = max_sum(g, crows(c));
    let srows = srels[0];
    let pk = pick_of(g, crows(c), srows, m);
    let sel = idxs.map_values(|i: usize| i as int);
    let rf = range_filter(0, k.ns as int, pk);
    let out = picked_rows(srows, sel, m);
    assert(keys_match(k, srows));
    lemma_sel_perm(k.keys@, pk, idxs);
    let f = |i: int| out_row_of(srows[i], m);
    lemma_map_multiset(sel, rf, f);
    assert(picked_rows(srows, sel, m) =~= sel.map_values(f));
    assert(picked_rows(srows, rf, m) =~= rf.map_values(f));
    lemma_out_sorted(srows, k, idxs, m);
    assert forall|db: Database| #[trigger] bound_db(sv, db) implies ordered_ok(db, query_spec_at(ps), Ok::<Relation, SqlError>(out)) by {
        lemma_cols_db(sv, db, c, k, lrels, srels, ps, b, t1, sel);
    }
}

/// One bound database: the body's rows are the canonical picked rows, and any sorted permutation is allowed.
pub proof fn lemma_cols_db(sv: StoresView, db: Database, c: Cols, k: SuppKeys, lrels: Seq<Seq<Row>>, srels: Seq<Seq<Row>>,
    ps: Seq<Literal>, b: QBounds, t1: int, sel: Seq<int>)
    requires
        bound_db(sv, db),
        read_facts(sv, c, k, lrels, srels, ps),
        bounds_ok(ps, b, t1),
        group_caps(q_spec(b), crows(c)),
        ({
            let m = max_sum(q_spec(b), crows(c));
            let rf = range_filter(0, k.ns as int, pick_of(q_spec(b), crows(c), srels[0], m));
            &&& picked_rows(srels[0], sel, m).to_multiset() == picked_rows(srels[0], rf, m).to_multiset()
            &&& sorted_by(ast_order_keys(), picked_rows(srels[0], sel, m))
        }),
    ensures ordered_ok(db, query_spec_at(ps), Ok::<Relation, SqlError>(picked_rows(srels[0], sel, max_sum(q_spec(b), crows(c))))),
{
    let g = q_spec(b);
    let m = max_sum(g, crows(c));
    let srows = srels[0];
    let rf = range_filter(0, k.ns as int, pick_of(g, crows(c), srows, m));
    let out = picked_rows(srows, sel, m);
    lemma_bound(sv, db, c, k, lrels, srels, ps);
    let lrows = db.tables[0];
    assert(keys_match(k, srows));
    assert(supp_rows_ok(srows)) by {
        assert forall|j: int| 0 <= j < srows.len() implies (#[trigger] srows[j]).len() == 7 && srows[j][0] is Int by {}
    }
    assert(db_hyps(db, lrows, srows));
    assert(xs_of(lrows) == crows(c));
    lemma_body_ok(db, lrows, srows, ps, b, t1);
    lemma_body_picks(lrows, b, srows, m, srows.len() as int);
    assert(srows.take(srows.len() as int) =~= srows);
    lemma_query_shape(ps);
    lemma_outcome_sorted(db, query_spec_at(ps), picked_rows(srows, rf, m), out);
    lemma_slice_all(out);
}

} // verus!
