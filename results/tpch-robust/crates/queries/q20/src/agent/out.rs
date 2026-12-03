//! The answer's rows `s_name, s_address`, built in the body's order (supplier-major, then nation, as in
//! `FROM supplier, nation`) as two text columns (`build_output`): for a supplier with a qualifying supplier key
//! (`supp::SuppSet`, tested first) and a nation row named `$3` holding its nation key (`nation_rows`, found by one
//! probe of the hashed index `NatIdx`, as `n_name` may repeat), its one row (nation keys are unique). Only the
//! supplier rows of such nations are visited (`named::named_rows`, with their keys; `lemma_rows_skip`). They are exactly `out_rows` (`out_ok`). `names_sorted`
//! checks that the names do not decrease (then the body's order is already the `ORDER BY s_name` order); otherwise
//! the columns are sorted by name (`sort_output`, `sort_output_owned`). `rows_of` turns the columns into rows for
//! the row sort that `rows_answer` (in `mod.rs`) uses only when those sorts return no result (a size that does not
//! fit an index).
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::ast::{Literal, OrderKey};
use crate::spec::relation::product_rows;
use crate::spec::order::*;
use crate::spec::text::lex_cmp;
use crate::spec::scalar::compare;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::results::*;
use crate::exec::value::{EVal, view_row};
use crate::link::query::{text_at, view_rows};
use crate::link::join::{keep, lemma_keep_push, lemma_keep_append, lemma_keep_none, lemma_product_append};
use crate::link::expr::ival;
use crate::bridge::order::lemma_lex_cmp_trans;
use crate::agent::tables::*;
use crate::agent::ast::q_keys;
use crate::agent::params::nat_of;
use crate::agent::normal::*;
use crate::agent::cols::*;
use crate::agent::supp::{SuppSet, supp_ok, supp_has, supp_contains};
use crate::agent::den_body::lemma_joined_row;
use crate::agent::keys::{KeyBits, kb_ok, ints, build_hashed, kb_find};
use crate::agent::named::{Named, named_ok, PassOut, srows_ok};
use crate::agent::common::split::*;
use crate::gendb_entry::parallel::{fork_join, WorkerTask};
use crate::agent::psort::{par_sort, ident};
use crate::agent::common::like_dp::load8;
use crate::agent::nkey::{keys_ok, key_le, name_lcp, name_keys};
use crate::agent::gather::{picked, gather, gather_par, col_append, text_column_cap, sat_add};
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS};
use std::sync::Arc;

verus! {

// ------------------------------------------------------------------------------------------------ nations

/// Whether the bytes `[s, e)` of `b` are `w`.
fn range_eq(b: &[u8], s: usize, e: usize, w: &[u8]) -> (r: bool)
    requires s <= e <= b@.len(),
    ensures r == (b@.subrange(s as int, e as int) == w@),
{
    let ghost v = b@.subrange(s as int, e as int);
    if e - s != w.len() {
        return false;
    }
    let mut j: usize = 0;
    while j < w.len()
        invariant s <= e <= b@.len(), e - s == w@.len(), j <= w@.len(), v == b@.subrange(s as int, e as int),
            forall|t: int| 0 <= t < j ==> v[t] == w@[t],
        decreases w@.len() - j,
    {
        if b[s + j] != w[j] {
            proof { assert(v[j as int] != w@[j as int]); }
            return false;
        }
        j = j + 1;
    }
    proof { assert(v =~= w@); }
    true
}

/// `ma` lists exactly the nation rows named `$3`.
pub open spec fn nations_ok(ma: Seq<usize>, sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& forall|i: int| 0 <= i < ma.len() ==> (#[trigger] ma[i]) < n_n(sv) && nname(sv, ma[i] as int) == nat_of(ps)
    &&& forall|a: int| 0 <= a < n_n(sv) && nname(sv, a) == nat_of(ps) ==> exists|i: int| 0 <= i < ma.len() && #[trigger] ma[i] == a
}

/// The nation rows named `$3`.
pub fn nation_rows(c: &Cols, want: &[u8], Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (ma: Vec<usize>)
    requires cols_ok(*c, sv), want@ == nat_of(ps),
    ensures nations_ok(ma@, sv, ps),
{
    let nn = c.nn;
    let mut ma: Vec<usize> = Vec::new();
    let mut a: usize = 0;
    while a < nn
        invariant cols_ok(*c, sv), nn == c.nn, a <= nn, want@ == nat_of(ps),
            forall|i: int| 0 <= i < ma@.len() ==> (#[trigger] ma@[i]) < a && nname(sv, ma@[i] as int) == nat_of(ps),
            forall|a2: int| 0 <= a2 < a && nname(sv, a2) == nat_of(ps) ==> exists|i: int| 0 <= i < ma@.len() && #[trigger] ma@[i] == a2,
        decreases nn - a,
    {
        let (s, e) = text_range(c.nname, a, Ghost(nname_col(sv)), Ghost(n_n(sv) as int));
        let m = range_eq(c.nname.bytes, s, e, want);
        let ghost m0 = ma@;
        if m {
            ma.push(a);
        }
        proof {
            assert forall|a2: int| 0 <= a2 < a + 1 && nname(sv, a2) == nat_of(ps) implies exists|i: int| 0 <= i < ma@.len() && #[trigger] ma@[i] == a2 by {
                if a2 < a {
                    let i = choose|i: int| 0 <= i < m0.len() && #[trigger] m0[i] == a2;
                    assert(ma@[i] == m0[i]);
                } else {
                    assert(ma@[m0.len() as int] == a2);
                }
            }
        }
        a = a + 1;
    }
    ma
}

// ------------------------------------------------------------------------------------------------ the rows

/// The rows of the suppliers `0..r` (all nation rows), in the body's order.
#[verifier::opaque]
pub open spec fn rows_upto(sv: StoresView, ps: Seq<Literal>, lo: int, hi: int, r: int) -> Seq<Row> {
    keep(product_rows(supp_rows(sv).take(r), nat_rows(sv)), out_f(sv, ps, lo, hi)).map_values(|x: Row| out_proj(x))
}

/// The rows of supplier row `r` with all nation rows.
#[verifier::opaque]
pub open spec fn rows_of_supp(sv: StoresView, ps: Seq<Literal>, lo: int, hi: int, r: int) -> Seq<Row> {
    keep(nat_rows(sv).map_values(|y: Row| supp_rows(sv)[r] + y), out_f(sv, ps, lo, hi)).map_values(|z: Row| out_proj(z))
}

/// No supplier yet: no rows; all suppliers: the body's rows.
proof fn lemma_rows_upto_ends(sv: StoresView, ps: Seq<Literal>, lo: int, hi: int)
    ensures
        rows_upto(sv, ps, lo, hi, 0) == Seq::<Row>::empty(),
        rows_upto(sv, ps, lo, hi, n_s(sv) as int) == out_rows(sv, ps, lo, hi),
{
    reveal(rows_upto);
    assert(supp_rows(sv).take(0) =~= Seq::<Row>::empty());
    assert(product_rows(Seq::<Row>::empty(), nat_rows(sv)) == Seq::<Row>::empty());
    assert(rows_upto(sv, ps, lo, hi, 0) =~= Seq::<Row>::empty());
    assert(supp_rows(sv).take(n_s(sv) as int) =~= supp_rows(sv));
}

/// One supplier row more: its rows with all nations follow.
proof fn lemma_rows_upto_step(sv: StoresView, ps: Seq<Literal>, lo: int, hi: int, r: int)
    requires 0 <= r < n_s(sv),
    ensures rows_upto(sv, ps, lo, hi, r + 1) == rows_upto(sv, ps, lo, hi, r) + rows_of_supp(sv, ps, lo, hi, r),
{
    reveal(rows_upto);
    reveal(rows_of_supp);
    let s = supp_rows(sv);
    let n = nat_rows(sv);
    let x = s[r];
    let f = out_f(sv, ps, lo, hi);
    assert(s.take(r + 1) =~= s.take(r) + seq![x]);
    lemma_product_append(s.take(r), seq![x], n);
    let one = product_rows(seq![x], n);
    assert(seq![x].drop_last() =~= Seq::<Row>::empty());
    assert(product_rows(Seq::<Row>::empty(), n) == Seq::<Row>::empty());
    assert(one =~= n.map_values(|y: Row| x + y));
    lemma_keep_append(product_rows(s.take(r), n), one, f);
    let ka = keep(product_rows(s.take(r), n), f);
    let kb = keep(one, f);
    assert((ka + kb).map_values(|z: Row| out_proj(z)) =~= ka.map_values(|z: Row| out_proj(z)) + kb.map_values(|z: Row| out_proj(z)));
}

/// The output condition on supplier row `r` with nation row `a`.
proof fn lemma_out_f_at(sv: StoresView, ps: Seq<Literal>, lo: int, hi: int, r: int, a: int)
    requires stores_wf(sv), 0 <= r < n_s(sv), 0 <= a < n_n(sv),
    ensures ({
        let x = supp_rows(sv)[r] + nat_rows(sv)[a];
        &&& out_f(sv, ps, lo, hi)(x) == (in_supp(sv, ps, lo, hi, sk(sv)[r] as int) && snk(sv)[r] == nk(sv)[a] && nname(sv, a) == nat_of(ps))
        &&& out_proj(x) == seq![Val::Text(sname(sv, r)), Val::Text(saddr(sv, r))]
    }),
{
    lemma_joined_row(sv, r, a);
    let x = supp_rows(sv)[r] + nat_rows(sv)[a];
    assert(ival(x[0]) == sk(sv)[r] as int);
    assert((x[3] == x[7]) == (snk(sv)[r] == nk(sv)[a]));
    assert((x[8] == Val::Text(nat_of(ps))) == (nname(sv, a) == nat_of(ps)));
    assert(out_proj(x) =~= seq![Val::Text(sname(sv, r)), Val::Text(saddr(sv, r))]);
}

/// The rows of supplier row `r`: none when it is not in `in_supp` or no nation row named `$3` has its nation key;
/// otherwise exactly one (nation keys are unique).
proof fn lemma_rows_of_supp(sv: StoresView, ps: Seq<Literal>, lo: int, hi: int, r: int, found: Option<int>)
    requires
        stores_wf(sv), keys_unique(nk(sv)), 0 <= r < n_s(sv),
        found matches Some(a) ==> 0 <= a < n_n(sv) && in_supp(sv, ps, lo, hi, sk(sv)[r] as int) && snk(sv)[r] == nk(sv)[a]
            && nname(sv, a) == nat_of(ps),
        found is None ==> !in_supp(sv, ps, lo, hi, sk(sv)[r] as int)
            || forall|a: int| 0 <= a < n_n(sv) ==> !(snk(sv)[r] == #[trigger] nk(sv)[a] && nname(sv, a) == nat_of(ps)),
    ensures rows_of_supp(sv, ps, lo, hi, r) == match found {
        Some(a) => seq![seq![Val::Text(sname(sv, r)), Val::Text(saddr(sv, r))]],
        None => Seq::<Row>::empty(),
    },
{
    reveal(rows_of_supp);
    let x = supp_rows(sv)[r];
    let f = out_f(sv, ps, lo, hi);
    let ms = nat_rows(sv).map_values(|y: Row| x + y);
    assert forall|i: int| 0 <= i < ms.len() implies (#[trigger] ms[i]) == x + nat_rows(sv)[i] by {}
    match found {
        Some(a) => {
            let pos = seq![a];
            assert forall|i: int| 0 <= i < ms.len() && f(#[trigger] ms[i]) implies exists|t: int| 0 <= t < pos.len() && pos[t] == i by {
                lemma_out_f_at(sv, ps, lo, hi, r, i);
                assert(nk(sv)[i] == nk(sv)[a]);
                assert(i == a);
                assert(pos[0] == i);
            }
            lemma_out_f_at(sv, ps, lo, hi, r, a);
            crate::link::join::lemma_keep_positions(ms, f, pos);
            assert(pos.map_values(|p: int| ms[p]) =~= seq![ms[a]]);
            assert(seq![ms[a]].map_values(|z: Row| out_proj(z)) =~= seq![out_proj(ms[a])]);
        },
        None => {
            assert forall|i: int| 0 <= i < ms.len() implies !f(#[trigger] ms[i]) by {
                lemma_out_f_at(sv, ps, lo, hi, r, i);
            }
            lemma_keep_none(ms, f);
            assert(Seq::<Row>::empty().map_values(|z: Row| out_proj(z)) =~= Seq::<Row>::empty());
        },
    }
}

/// A text column under construction holds the texts `ts`.
#[verifier::opaque]
pub open spec fn col_holds(offs: Seq<usize>, bytes: Seq<u8>, ts: Seq<Seq<u8>>) -> bool {
    &&& offs.len() == ts.len() + 1 && offs.last() == bytes.len() && offs[0] == 0
    &&& forall|i: int| 0 <= i < ts.len() ==> #[trigger] offs[i] <= offs[i + 1] && offs[i + 1] <= bytes.len()
    &&& forall|i: int| 0 <= i < ts.len() ==> #[trigger] bytes.subrange(offs[i] as int, offs[i + 1] as int) == ts[i]
}

/// Append one text to a column.
pub fn col_push(offs: &mut Vec<usize>, bytes: &mut Vec<u8>, src: &[u8], s: usize, e: usize, Ghost(ts): Ghost<Seq<Seq<u8>>>)
    requires col_holds(old(offs)@, old(bytes)@, ts), s <= e <= src@.len(), old(bytes)@.len() + (e - s) <= usize::MAX,
    ensures
        col_holds(final(offs)@, final(bytes)@, ts.push(src@.subrange(s as int, e as int))),
        final(bytes)@.len() == old(bytes)@.len() + (e - s),
{
    let ghost (o0, b0) = (offs@, bytes@);
    proof { reveal(col_holds); }
    let value = vstd::slice::slice_subrange(src, s, e);
    bytes.extend_from_slice(value);
    proof {
        assert forall|i: int| b0.len() <= i < bytes@.len() implies #[trigger] bytes@[i] == value@[i - b0.len()] by {
            assert(vstd::pervasive::cloned(value@[i - b0.len()], bytes@[i]));
        }
        assert(bytes@ =~= b0 + value@);
    }
    offs.push(bytes.len());
    proof {
        reveal(col_holds);
        let t2 = ts.push(src@.subrange(s as int, e as int));
        assert forall|i: int| 0 <= i < t2.len() implies #[trigger] offs@[i] <= offs@[i + 1] && offs@[i + 1] <= bytes@.len() by {
            if i < ts.len() {
                assert(offs@[i] == o0[i] && offs@[i + 1] == o0[i + 1]);
            }
        }
        assert forall|i: int| 0 <= i < t2.len() implies #[trigger] bytes@.subrange(offs@[i] as int, offs@[i + 1] as int) == t2[i] by {
            if i < ts.len() {
                assert(offs@[i] == o0[i] && offs@[i + 1] == o0[i + 1]);
                assert(bytes@.subrange(o0[i] as int, o0[i + 1] as int) =~= b0.subrange(o0[i] as int, o0[i + 1] as int));
            } else {
                assert(offs@[i] == b0.len());
                assert(bytes@.subrange(b0.len() as int, bytes@.len() as int) =~= value@);
            }
        }
    }
}

/// An empty column holds no text.
pub proof fn lemma_col_empty(offs: Seq<usize>, bytes: Seq<u8>)
    requires offs == seq![0usize], bytes == Seq::<u8>::empty(),
    ensures col_holds(offs, bytes, Seq::empty()),
{
    reveal(col_holds);
}

/// A finished column: well formed for its row count, value `i` is text `i`.
proof fn lemma_col_done(offs: Vec<usize>, bytes: Vec<u8>, ts: Seq<Seq<u8>>)
    requires col_holds(offs@, bytes@, ts),
    ensures
        column_wf(ResultColumn::Text { offsets: offs, bytes }, ts.len()),
        forall|i: int| 0 <= i < ts.len() ==> #[trigger] column_value(ResultColumn::Text { offsets: offs, bytes }, i) == Val::Text(ts[i]),
{
    reveal(col_holds);
    assert forall|i: int| 0 <= i < ts.len() implies #[trigger] offs@[i] <= offs@[i + 1] && offs@[i + 1] <= bytes@.len() by {
        assert(ts[i] == ts[i]);
    }
}

/// The columns' rows are `rows`: names and addresses of two-value text rows.
pub open spec fn out_ok(rc: ResultColumns, rows: Seq<Row>) -> bool {
    &&& columns_wf(rc) && columns_view(rc) == rows
    &&& rc.columns@.len() == 2 && rc.columns@[0] is Text && rc.columns@[1] is Text
    &&& forall|i: int| 0 <= i < rows.len() ==> (#[trigger] rows[i]).len() == 2 && rows[i][0] is Text && rows[i][1] is Text
}

/// Offsets of a well-formed text column do not decrease.
pub proof fn lemma_offs_mono(t: crate::link::query::TextView, n: int, a: int, b: int)
    requires crate::link::query::text_wf(t, n), 0 <= a <= b <= n, n > 0,
    ensures 0 <= t.offsets[a] <= t.offsets[b] <= t.bytes.len(),
    decreases b - a,
{
    if a < b {
        lemma_offs_mono(t, n, a, b - 1);
        assert(t.offsets[b - 1] <= t.offsets[b]);
    } else if a < n {
        assert(0 <= t.offsets[a] <= t.offsets[a + 1]);
    } else {
        assert(0 <= t.offsets[n - 1] <= t.offsets[n] <= t.bytes.len());
    }
}

/// The nation rows named `$3` keyed by their nation keys: `keys[i]` is the key of row `ma[i]`, and `kb`, when
/// built, the hashed set of `keys`, so a supplier's nation is found in about one probe whatever the number of
/// nation rows named `$3` (`n_name` is not declared unique).
pub struct NatIdx {
    pub keys: Vec<i64>,
    pub kb: Option<KeyBits>,
}

pub open spec fn natidx_ok(x: NatIdx, ma: Seq<usize>, sv: StoresView) -> bool {
    &&& x.keys@.len() == ma.len()
    &&& forall|i: int| 0 <= i < ma.len() ==> (#[trigger] ma[i]) < n_n(sv) && x.keys@[i] == nk(sv)[ma[i] as int]
    &&& x.kb matches Some(kb) ==> kb_ok(kb, ints(x.keys@)) && !kb.dense
}

/// The index of the nation rows `ma` (the hashed set only when `hashed`: the per-supplier probe is needed only
/// when the named supplier rows are not at hand).
pub fn nation_index(c: &Cols, ma: &Vec<usize>, hashed: bool, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (x: NatIdx)
    requires cols_ok(*c, sv), nations_ok(ma@, sv, ps),
    ensures natidx_ok(x, ma@, sv),
{
    let mut keys: Vec<i64> = Vec::with_capacity(ma.len());
    let mut i: usize = 0;
    while i < ma.len()
        invariant
            cols_ok(*c, sv), nations_ok(ma@, sv, ps), i <= ma@.len(), keys@.len() == i,
            forall|j: int| 0 <= j < i ==> (#[trigger] ma@[j]) < n_n(sv) && keys@[j] == nk(sv)[ma@[j] as int],
        decreases ma@.len() - i,
    {
        let a = ma[i];
        proof { assert(ma@[i as int] < n_n(sv)); }
        keys.push(c.nkey[a]);
        i = i + 1;
    }
    let kb = if hashed { build_hashed(&keys) } else { None };
    NatIdx { keys, kb }
}

/// Supplier row `r`'s nation key is the key of a nation row named `$3`.
pub open spec fn snat(sv: StoresView, ps: Seq<Literal>, r: int) -> bool { nat_key(sv, ps, snk(sv)[r] as int) }

/// `fr` lists, ascending, exactly the supplier rows whose nation is named `$3`.
pub open spec fn frows_ok(fr: Seq<usize>, sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& forall|i: int| 0 <= i < fr.len() ==> (#[trigger] fr[i]) < n_s(sv) && snat(sv, ps, fr[i] as int)
    &&& forall|i: int, j: int| 0 <= i < j < fr.len() ==> #[trigger] fr[i] < #[trigger] fr[j]
    &&& forall|r: int| 0 <= r < n_s(sv) && #[trigger] snat(sv, ps, r) ==> exists|i: int| 0 <= i < fr.len() && fr[i] == r
}

/// The index's keys are exactly the nation keys named `$3`.
pub proof fn lemma_natidx_keys(x: NatIdx, ma: Seq<usize>, sv: StoresView, ps: Seq<Literal>, k: int)
    requires natidx_ok(x, ma, sv), nations_ok(ma, sv, ps),
    ensures ints(x.keys@).contains(k) == nat_key(sv, ps, k),
{
    let ks = ints(x.keys@);
    if ks.contains(k) {
        let i = choose|i: int| 0 <= i < ks.len() && ks[i] == k;
        assert(x.keys@[i] == nk(sv)[ma[i] as int]);
        assert(nname(sv, ma[i] as int) == nat_of(ps));
        assert(nk(sv)[ma[i] as int] as int == k);
    }
    if nat_key(sv, ps, k) {
        let a = choose|a: int| 0 <= a < n_n(sv) && #[trigger] nk(sv)[a] as int == k && nname(sv, a) == nat_of(ps);
        let i = choose|i: int| 0 <= i < ma.len() && #[trigger] ma[i] == a;
        assert(x.keys@[i] == nk(sv)[ma[i] as int]);
        assert(ks[i] == k);
    }
}

/// No supplier row of `[a, b)` has a nation named `$3`: no rows come from them.
proof fn lemma_rows_skip(sv: StoresView, ps: Seq<Literal>, lo: int, hi: int, a: int, b: int)
    requires stores_wf(sv), keys_unique(nk(sv)), 0 <= a <= b <= n_s(sv), forall|q: int| a <= q < b ==> !#[trigger] snat(sv, ps, q),
    ensures rows_upto(sv, ps, lo, hi, b) == rows_upto(sv, ps, lo, hi, a),
    decreases b - a,
{
    if b > a {
        lemma_rows_skip(sv, ps, lo, hi, a, b - 1);
        lemma_rows_upto_step(sv, ps, lo, hi, b - 1);
        assert(!snat(sv, ps, b - 1));
        assert forall|x: int| 0 <= x < n_n(sv) implies !(snk(sv)[b - 1] == #[trigger] nk(sv)[x] && nname(sv, x) == nat_of(ps)) by {
            if snk(sv)[b - 1] == nk(sv)[x] && nname(sv, x) == nat_of(ps) {
                assert(nat_key(sv, ps, snk(sv)[b - 1] as int));
            }
        }
        lemma_rows_of_supp(sv, ps, lo, hi, b - 1, None);
        assert(rows_upto(sv, ps, lo, hi, b - 1) + Seq::<Row>::empty() =~= rows_upto(sv, ps, lo, hi, b - 1));
    }
}

/// The columns stay within the text bounds of a later supplier row.
proof fn lemma_out_inv_skip(c: Cols, sv: StoresView, ps: Seq<Literal>, lo: int, hi: int, a: int, b: int, no: Seq<usize>, nb: Seq<u8>,
    ao: Seq<usize>, ab: Seq<u8>, rows: int, names: Seq<Seq<u8>>, addrs: Seq<Seq<u8>>)
    requires
        cols_ok(c, sv), stores_wf(sv), keys_unique(nk(sv)), 0 <= a <= b <= n_s(sv),
        forall|q: int| a <= q < b ==> !#[trigger] snat(sv, ps, q),
        out_inv(c, sv, ps, lo, hi, a, no, nb, ao, ab, rows, names, addrs),
    ensures out_inv(c, sv, ps, lo, hi, b, no, nb, ao, ab, rows, names, addrs),
{
    lemma_rows_skip(sv, ps, lo, hi, a, b);
    if n_s(sv) > 0 {
        lemma_offs_mono(sname_col(sv), n_s(sv) as int, a, b);
        lemma_offs_mono(saddr_col(sv), n_s(sv) as int, a, b);
    }
}

/// Rows `a..b` of which none is both of a nation named `$3` and qualifying give no rows.
proof fn lemma_rows_skip_q(sv: StoresView, ps: Seq<Literal>, lo: int, hi: int, a: int, b: int)
    requires
        stores_wf(sv), keys_unique(nk(sv)), 0 <= a <= b <= n_s(sv),
        forall|q: int| a <= q < b ==> !#[trigger] snat(sv, ps, q) || !in_supp(sv, ps, lo, hi, sk(sv)[q] as int),
    ensures rows_upto(sv, ps, lo, hi, b) == rows_upto(sv, ps, lo, hi, a),
    decreases b - a,
{
    if b > a {
        lemma_rows_skip_q(sv, ps, lo, hi, a, b - 1);
        lemma_rows_upto_step(sv, ps, lo, hi, b - 1);
        if !snat(sv, ps, b - 1) {
            assert forall|x: int| 0 <= x < n_n(sv) implies !(snk(sv)[b - 1] == #[trigger] nk(sv)[x] && nname(sv, x) == nat_of(ps)) by {
                if snk(sv)[b - 1] == nk(sv)[x] && nname(sv, x) == nat_of(ps) {
                    assert(nat_key(sv, ps, snk(sv)[b - 1] as int));
                }
            }
        }
        lemma_rows_of_supp(sv, ps, lo, hi, b - 1, None);
        assert(rows_upto(sv, ps, lo, hi, b - 1) + Seq::<Row>::empty() =~= rows_upto(sv, ps, lo, hi, b - 1));
    }
}

/// `lemma_out_inv_skip` for rows that are not both named and qualifying.
proof fn lemma_out_inv_skip_q(c: Cols, sv: StoresView, ps: Seq<Literal>, lo: int, hi: int, a: int, b: int, no: Seq<usize>, nb: Seq<u8>,
    ao: Seq<usize>, ab: Seq<u8>, rows: int, names: Seq<Seq<u8>>, addrs: Seq<Seq<u8>>)
    requires
        cols_ok(c, sv), stores_wf(sv), keys_unique(nk(sv)), 0 <= a <= b <= n_s(sv),
        forall|q: int| a <= q < b ==> !#[trigger] snat(sv, ps, q) || !in_supp(sv, ps, lo, hi, sk(sv)[q] as int),
        out_inv(c, sv, ps, lo, hi, a, no, nb, ao, ab, rows, names, addrs),
    ensures out_inv(c, sv, ps, lo, hi, b, no, nb, ao, ab, rows, names, addrs),
{
    lemma_rows_skip_q(sv, ps, lo, hi, a, b);
    if n_s(sv) > 0 {
        lemma_offs_mono(sname_col(sv), n_s(sv) as int, a, b);
        lemma_offs_mono(saddr_col(sv), n_s(sv) as int, a, b);
    }
}

/// One piece's rows: from `plo` to `phi` the selected rows add one output row each, with their names and addresses.
proof fn lemma_piece_rows(sv: StoresView, ps: Seq<Literal>, lo: int, hi: int, plo: int, phi: int, rows0: int, n0: Seq<Seq<u8>>,
    a0: Seq<Seq<u8>>, sl: Seq<usize>, s: Seq<int>, ss: SuppSet)
    requires
        stores_wf(sv), keys_unique(nk(sv)), 0 <= plo <= phi <= n_s(sv), supp_ok(ss, sv, ps, lo, hi), s == ints(ss.keys@),
        sel_ok(sl, sv, ps, plo, phi, s), n0.len() == rows0, a0.len() == rows0,
        rows_upto(sv, ps, lo, hi, plo).len() == rows0,
        forall|i: int| 0 <= i < rows0 ==> #[trigger] rows_upto(sv, ps, lo, hi, plo)[i] == seq![Val::Text(n0[i]), Val::Text(a0[i])],
    ensures
        rows_upto(sv, ps, lo, hi, phi).len() == rows0 + sl.len(),
        forall|i: int| 0 <= i < rows0 + sl.len() ==> #[trigger] rows_upto(sv, ps, lo, hi, phi)[i]
            == seq![Val::Text((n0 + sel_names(sv, sl))[i]), Val::Text((a0 + sel_addrs(sv, sl))[i])],
{
    let m = sl.len() as int;
    assert forall|x: int| plo <= x < phi && #[trigger] snat(sv, ps, x) implies
        (s.contains(sk(sv)[x] as int) == in_supp(sv, ps, lo, hi, sk(sv)[x] as int)) by {
        assert(fsup(sv, ps, sk(sv)[x] as int));
    }
    lemma_rows_sel(sv, ps, lo, hi, plo, phi, sl, s, m);
    assert(sl.take(m) =~= sl);
    let names = n0 + sel_names(sv, sl);
    let addrs = a0 + sel_addrs(sv, sl);
    let before = rows_upto(sv, ps, lo, hi, plo);
    let after = rows_upto(sv, ps, lo, hi, phi);
    assert(after == before + sel_rows(sv, sl));
    assert forall|i: int| 0 <= i < rows0 + m implies #[trigger] after[i] == seq![Val::Text(names[i]), Val::Text(addrs[i])] by {
        if i < rows0 {
            assert(after[i] == before[i]);
        } else {
            assert(after[i] == sel_rows(sv, sl)[i - rows0]);
        }
    }
}

/// One piece appended: from `plo`, the output invariant holds at `phi` with the piece's rows and texts.
proof fn lemma_piece_inv(c: Cols, sv: StoresView, ps: Seq<Literal>, lo: int, hi: int, plo: int, phi: int,
    no0: Seq<usize>, nb0: Seq<u8>, ao0: Seq<usize>, ab0: Seq<u8>, rows0: int, n0: Seq<Seq<u8>>, a0: Seq<Seq<u8>>,
    sl: Seq<usize>, s: Seq<int>, ss: SuppSet, pnb: int, pab: int, no: Seq<usize>, nb: Seq<u8>, ao: Seq<usize>, ab: Seq<u8>)
    requires
        cols_ok(c, sv), stores_wf(sv), keys_unique(nk(sv)), 0 <= plo <= phi <= n_s(sv), supp_ok(ss, sv, ps, lo, hi), s == ints(ss.keys@),
        out_inv(c, sv, ps, lo, hi, plo, no0, nb0, ao0, ab0, rows0, n0, a0),
        sel_ok(sl, sv, ps, plo, phi, s), sl.len() <= phi - plo,
        n_s(sv) > 0 ==> pnb <= sname_col(sv).offsets[phi] - sname_col(sv).offsets[plo] && pab <= saddr_col(sv).offsets[phi] - saddr_col(sv).offsets[plo],
        col_holds(no, nb, n0 + sel_names(sv, sl)), col_holds(ao, ab, a0 + sel_addrs(sv, sl)),
        nb.len() == nb0.len() + pnb, ab.len() == ab0.len() + pab,
    ensures
        out_inv(c, sv, ps, lo, hi, phi, no, nb, ao, ab, rows0 + sl.len(), n0 + sel_names(sv, sl), a0 + sel_addrs(sv, sl)),
{
    lemma_piece_rows(sv, ps, lo, hi, plo, phi, rows0, n0, a0, sl, s, ss);
    assert((n0 + sel_names(sv, sl)).len() == rows0 + sl.len());
    assert((a0 + sel_addrs(sv, sl)).len() == rows0 + sl.len());
}

/// The output row of supplier row `q`.
pub open spec fn prow(sv: StoresView, q: int) -> Row { seq![Val::Text(sname(sv, q)), Val::Text(saddr(sv, q))] }
/// The output rows of the supplier rows `sel`.
pub open spec fn sel_rows(sv: StoresView, sel: Seq<usize>) -> Seq<Row> { sel.map_values(|q: usize| prow(sv, q as int)) }

/// Ascending rows of `[a, b)`: at most `b - a` of them.
proof fn lemma_sel_len(sel: Seq<usize>, a: int, b: int, m: int)
    requires
        m == sel.len(), forall|i: int| 0 <= i < sel.len() ==> a <= #[trigger] sel[i] < b,
        forall|i: int, j: int| 0 <= i < j < sel.len() ==> #[trigger] sel[i] < #[trigger] sel[j],
    ensures m <= if b > a { b - a } else { 0 },
{
    if m > 0 {
        assert forall|i: int| 0 <= i < m implies #[trigger] sel[i] >= a + i by {
            lemma_sel_lower(sel, a, b, i);
        }
        assert(sel[m - 1] >= a + m - 1);
    }
}

proof fn lemma_sel_lower(sel: Seq<usize>, a: int, b: int, i: int)
    requires
        0 <= i < sel.len(), forall|k: int| 0 <= k < sel.len() ==> a <= #[trigger] sel[k] < b,
        forall|k: int, j: int| 0 <= k < j < sel.len() ==> #[trigger] sel[k] < #[trigger] sel[j],
    ensures sel[i] >= a + i,
    decreases i,
{
    if i > 0 {
        lemma_sel_lower(sel, a, b, i - 1);
        assert(sel[i - 1] < sel[i]);
    }
}

/// Supplier rows `a..b` give, in order, one row for each selected row (`sel`: ascending, exactly the rows of a nation
/// named `$3` whose key is in `s`, which decides `in_supp` there) and none for the others.
proof fn lemma_rows_sel(sv: StoresView, ps: Seq<Literal>, lo: int, hi: int, a: int, b: int, sel: Seq<usize>, s: Seq<int>, k: int)
    requires
        stores_wf(sv), keys_unique(nk(sv)), 0 <= a <= b <= n_s(sv), 0 <= k <= sel.len(),
        sel_ok(sel, sv, ps, a, b, s),
        forall|x: int| a <= x < b && #[trigger] snat(sv, ps, x) ==> (s.contains(sk(sv)[x] as int) == in_supp(sv, ps, lo, hi, sk(sv)[x] as int)),
    ensures
        rows_upto(sv, ps, lo, hi, if k == sel.len() { b } else if k == 0 { a } else { sel[k - 1] + 1 })
            == rows_upto(sv, ps, lo, hi, a) + sel_rows(sv, sel.take(k)),
    decreases k,
{
    let e = if k == 0 { a } else { sel[k - 1] + 1 };
    lemma_rows_sel_at(sv, ps, lo, hi, a, b, sel, s, k);
    if k == sel.len() {
        assert forall|q: int| e <= q < b implies !#[trigger] snat(sv, ps, q) || !in_supp(sv, ps, lo, hi, sk(sv)[q] as int) by {
            if snat(sv, ps, q) && in_supp(sv, ps, lo, hi, sk(sv)[q] as int) {
                let i = choose|i: int| 0 <= i < sel.len() && sel[i] == q;
                if k > 0 && i < k - 1 { assert(sel[i] < sel[k - 1]); }
            }
        }
        if k > 0 { assert(sel[k - 1] < b); }
        lemma_rows_skip_q(sv, ps, lo, hi, e, b);
    }
}

/// `lemma_rows_sel` up to just after the `k`-th selected row.
proof fn lemma_rows_sel_at(sv: StoresView, ps: Seq<Literal>, lo: int, hi: int, a: int, b: int, sel: Seq<usize>, s: Seq<int>, k: int)
    requires
        stores_wf(sv), keys_unique(nk(sv)), 0 <= a <= b <= n_s(sv), 0 <= k <= sel.len(),
        sel_ok(sel, sv, ps, a, b, s),
        forall|x: int| a <= x < b && #[trigger] snat(sv, ps, x) ==> (s.contains(sk(sv)[x] as int) == in_supp(sv, ps, lo, hi, sk(sv)[x] as int)),
    ensures
        rows_upto(sv, ps, lo, hi, if k == 0 { a } else { sel[k - 1] + 1 }) == rows_upto(sv, ps, lo, hi, a) + sel_rows(sv, sel.take(k)),
    decreases k,
{
    if k == 0 {
        assert(sel.take(0) =~= Seq::<usize>::empty());
        assert(rows_upto(sv, ps, lo, hi, a) + sel_rows(sv, sel.take(0)) =~= rows_upto(sv, ps, lo, hi, a));
    } else {
        lemma_rows_sel_at(sv, ps, lo, hi, a, b, sel, s, k - 1);
        let e0 = if k - 1 == 0 { a } else { sel[k - 2] + 1 };
        let x = sel[k - 1] as int;
        if k >= 2 { assert(sel[k - 2] < sel[k - 1]); }
        assert(a <= x < b);
        assert forall|q: int| e0 <= q < x implies !#[trigger] snat(sv, ps, q) || !in_supp(sv, ps, lo, hi, sk(sv)[q] as int) by {
            if snat(sv, ps, q) && in_supp(sv, ps, lo, hi, sk(sv)[q] as int) {
                assert(s.contains(sk(sv)[q] as int));
                let i = choose|i: int| 0 <= i < sel.len() && sel[i] == q;
                if i < k - 1 {
                    if i < k - 2 { assert(sel[i] < sel[k - 2]); }
                } else if i > k - 1 {
                    assert(sel[k - 1] < sel[i]);
                }
            }
        }
        lemma_rows_skip_q(sv, ps, lo, hi, e0, x);
        lemma_rows_upto_step(sv, ps, lo, hi, x);
        assert(snat(sv, ps, x));
        assert(s.contains(sk(sv)[x] as int));
        assert(in_supp(sv, ps, lo, hi, sk(sv)[x] as int));
        let na = choose|na: int| 0 <= na < n_n(sv) && #[trigger] nk(sv)[na] as int == snk(sv)[x] as int && nname(sv, na) == nat_of(ps);
        lemma_rows_of_supp(sv, ps, lo, hi, x, Some(na));
        assert(sel.take(k) =~= sel.take(k - 1).push(sel[k - 1]));
        assert(sel_rows(sv, sel.take(k)) =~= sel_rows(sv, sel.take(k - 1)).push(prow(sv, x)));
        assert(rows_of_supp(sv, ps, lo, hi, x) =~= seq![prow(sv, x)]);
        assert(rows_upto(sv, ps, lo, hi, a) + sel_rows(sv, sel.take(k))
            =~= (rows_upto(sv, ps, lo, hi, a) + sel_rows(sv, sel.take(k - 1))) + seq![prow(sv, x)]);
    }
}

/// The rows `sel` of the supplier rows `[lo, hi)`, ascending: exactly those of a nation named `$3` whose key is in
/// `s`.
pub open spec fn sel_ok(sel: Seq<usize>, sv: StoresView, ps: Seq<Literal>, lo: int, hi: int, s: Seq<int>) -> bool {
    &&& forall|i: int| 0 <= i < sel.len() ==> lo <= #[trigger] sel[i] < hi && snat(sv, ps, sel[i] as int)
        && s.contains(sk(sv)[sel[i] as int] as int)
    &&& forall|x: int| lo <= x < hi && #[trigger] snat(sv, ps, x) && s.contains(sk(sv)[x] as int)
        ==> exists|i: int| 0 <= i < sel.len() && sel[i] == x
    &&& forall|i: int, j: int| 0 <= i < j < sel.len() ==> #[trigger] sel[i] < #[trigger] sel[j]
}

/// One more selected row (the current piece row `fr[k]`, above every row selected before).
proof fn lemma_sel_push(s0: Seq<usize>, q: usize, fr: Seq<usize>, k: int, s: Seq<int>, sv: StoresView)
    requires
        0 <= k < fr.len(), fr[k] == q,
        forall|k2: int| 0 <= k2 < k && s.contains(sk(sv)[fr[k2] as int] as int)
            ==> exists|i: int| 0 <= i < s0.len() && #[trigger] s0[i] == fr[k2],
        forall|i: int, j: int| 0 <= i < j < s0.len() ==> #[trigger] s0[i] < #[trigger] s0[j],
        forall|i: int| 0 <= i < s0.len() ==> #[trigger] s0[i] < q,
        k + 1 < fr.len() ==> q < fr[k + 1],
    ensures
        forall|k2: int| 0 <= k2 < k + 1 && s.contains(sk(sv)[fr[k2] as int] as int)
            ==> exists|i: int| 0 <= i < s0.push(q).len() && #[trigger] s0.push(q)[i] == fr[k2],
        forall|i: int, j: int| 0 <= i < j < s0.push(q).len() ==> #[trigger] s0.push(q)[i] < #[trigger] s0.push(q)[j],
        k + 1 < fr.len() ==> forall|i: int| 0 <= i < s0.push(q).len() ==> #[trigger] s0.push(q)[i] < fr[k + 1],
{
    let s1 = s0.push(q);
    assert forall|i: int, j: int| 0 <= i < j < s1.len() implies #[trigger] s1[i] < #[trigger] s1[j] by {
        if j < s0.len() { assert(s1[i] == s0[i] && s1[j] == s0[j]); } else { assert(s1[i] == s0[i]); }
    }
    assert forall|k2: int| 0 <= k2 < k + 1 && s.contains(sk(sv)[fr[k2] as int] as int)
        implies exists|i: int| 0 <= i < s1.len() && #[trigger] s1[i] == fr[k2] by {
        if k2 < k {
            let i = choose|i: int| 0 <= i < s0.len() && #[trigger] s0[i] == fr[k2];
            assert(s1[i] == fr[k2]);
        } else {
            assert(s1[s0.len() as int] == fr[k2]);
        }
    }
    if k + 1 < fr.len() {
        assert forall|i: int| 0 <= i < s1.len() implies #[trigger] s1[i] < fr[k + 1] by {
            if i < s0.len() { assert(s1[i] == s0[i]); }
        }
    }
}

/// One task of the output: the rows of named piece `t` whose supplier key is in the qualifying set.
pub struct SelTask {
    pub outs: Arc<Vec<PassOut>>,
    pub t: usize,
    pub lo: usize,
    pub hi: usize,
    pub ss: Arc<SuppSet>,
    pub sname: Text,
    pub saddr: Text,
    pub ns: usize,
    pub sv: Ghost<StoresView>,
    pub ps: Ghost<Seq<Literal>>,
}

/// A piece of the output: its selected supplier rows and their names and addresses, in row order.
pub struct SelOut {
    pub sel: Vec<usize>,
    pub no: Vec<usize>,
    pub nb: Vec<u8>,
    pub ao: Vec<usize>,
    pub ab: Vec<u8>,
}

/// The names of the supplier rows `sel`.
pub open spec fn sel_names(sv: StoresView, sel: Seq<usize>) -> Seq<Seq<u8>> { sel.map_values(|q: usize| sname(sv, q as int)) }
/// The addresses of the supplier rows `sel`.
pub open spec fn sel_addrs(sv: StoresView, sel: Seq<usize>) -> Seq<Seq<u8>> { sel.map_values(|q: usize| saddr(sv, q as int)) }

/// `o` holds the selected rows of `[lo, hi)` and their texts, within the text bytes of those rows.
pub open spec fn selout_ok(o: SelOut, sv: StoresView, ps: Seq<Literal>, lo: int, hi: int, s: Seq<int>) -> bool {
    &&& sel_ok(o.sel@, sv, ps, lo, hi, s)
    &&& col_holds(o.no@, o.nb@, sel_names(sv, o.sel@)) && col_holds(o.ao@, o.ab@, sel_addrs(sv, o.sel@))
    &&& 0 <= lo <= hi <= n_s(sv)
    &&& n_s(sv) > 0 ==> o.nb@.len() <= sname_col(sv).offsets[hi] - sname_col(sv).offsets[lo]
        && o.ab@.len() <= saddr_col(sv).offsets[hi] - saddr_col(sv).offsets[lo]
}

impl WorkerTask for SelTask {
    type Output = SelOut;

    open spec fn pre(&self) -> bool {
        &&& self.t < (*self.outs)@.len()
        &&& srows_ok((*self.outs)@[self.t as int].1.0@, (*self.outs)@[self.t as int].1.1@, self.sv@, self.ps@, self.lo as int, self.hi as int)
        &&& (*self.ss).kb matches Some(kb) ==> kb_ok(kb, ints((*self.ss).keys@))
        &&& self.ns as int == n_s(self.sv@) && self.lo <= self.hi <= self.ns
        &&& text_ok(self.sname, sname_col(self.sv@), n_s(self.sv@) as int) && text_ok(self.saddr, saddr_col(self.sv@), n_s(self.sv@) as int)
    }

    open spec fn post(&self, out: SelOut) -> bool {
        selout_ok(out, self.sv@, self.ps@, self.lo as int, self.hi as int, ints((*self.ss).keys@))
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: SelOut) {
        let SelTask { outs, t, lo, hi, ss, sname: tn, saddr: ta, ns, sv, ps } = self;
        let ghost sv = sv@;
        let ghost ps = ps@;
        let ghost (tnv, tav) = (sname_col(sv), saddr_col(sv));
        let ssr: &SuppSet = &*ss;
        let ghost s = ints(ssr.keys@);
        let fr = &outs[t].1.0;
        let fk = &outs[t].1.1;
        let n = fr.len();
        let mut sel: Vec<usize> = Vec::new();
        let (mut no, mut nb) = text_column();
        let (mut ao, mut ab) = text_column();
        let ghost mut xr: int = lo as int;
        proof {
            lemma_col_empty(no@, nb@);
            lemma_col_empty(ao@, ab@);
            assert(sel_names(sv, sel@) =~= Seq::<Seq<u8>>::empty());
            assert(sel_addrs(sv, sel@) =~= Seq::<Seq<u8>>::empty());
        }
        let mut k: usize = 0;
        while k < n
            invariant
                srows_ok(fr@, fk@, sv, ps, lo as int, hi as int), n == fr@.len(), k <= n, s == ints(ssr.keys@),
                ssr.kb matches Some(kb) ==> kb_ok(kb, ints(ssr.keys@)),
                ns as int == n_s(sv), lo <= hi <= ns, text_ok(tn, tnv, n_s(sv) as int), text_ok(ta, tav, n_s(sv) as int),
                tnv == sname_col(sv), tav == saddr_col(sv),
                col_holds(no@, nb@, sel_names(sv, sel@)), col_holds(ao@, ab@, sel_addrs(sv, sel@)),
                lo <= xr <= hi, k < n ==> xr <= fr@[k as int],
                ns > 0 ==> nb@.len() <= tnv.offsets[xr] - tnv.offsets[lo as int] && ab@.len() <= tav.offsets[xr] - tav.offsets[lo as int],
                forall|i: int| 0 <= i < sel@.len() ==> lo <= #[trigger] sel@[i] < hi && snat(sv, ps, sel@[i] as int)
                    && s.contains(sk(sv)[sel@[i] as int] as int),
                forall|k2: int| 0 <= k2 < k && s.contains(sk(sv)[fr@[k2] as int] as int)
                    ==> exists|i: int| 0 <= i < sel@.len() && #[trigger] sel@[i] == fr@[k2],
                forall|i: int, j: int| 0 <= i < j < sel@.len() ==> #[trigger] sel@[i] < #[trigger] sel@[j],
                k < n ==> forall|i: int| 0 <= i < sel@.len() ==> #[trigger] sel@[i] < fr@[k as int],
            decreases n - k,
        {
            let q = fr[k];
            let v = fk[k];
            proof {
                assert(v == sk(sv)[q as int]);
                if k + 1 < n { assert(fr@[k as int] < fr@[k + 1]); }
            }
            let ghost s0 = sel@;
            let hit = supp_contains(ssr, v);
            if hit {
                proof {
                    lemma_offs_mono(tnv, ns as int, xr, q as int);
                    lemma_offs_mono(tav, ns as int, xr, q as int);
                    lemma_offs_mono(tnv, ns as int, q as int, q as int + 1);
                    lemma_offs_mono(tav, ns as int, q as int, q as int + 1);
                    lemma_offs_mono(tnv, ns as int, lo as int, xr);
                    lemma_offs_mono(tav, ns as int, lo as int, xr);
                    lemma_offs_mono(tnv, ns as int, q as int + 1, ns as int);
                    lemma_offs_mono(tav, ns as int, q as int + 1, ns as int);
                }
                let (s1, e1) = text_range(tn, q, Ghost(tnv), Ghost(n_s(sv) as int));
                let (s2, e2) = text_range(ta, q, Ghost(tav), Ghost(n_s(sv) as int));
                let ghost (n0, a0) = (sel_names(sv, s0), sel_addrs(sv, s0));
                col_push(&mut no, &mut nb, tn.bytes, s1, e1, Ghost(n0));
                col_push(&mut ao, &mut ab, ta.bytes, s2, e2, Ghost(a0));
                sel.push(q);
                proof {
                    assert(sel_names(sv, sel@) =~= n0.push(sname(sv, q as int)));
                    assert(sel_addrs(sv, sel@) =~= a0.push(saddr(sv, q as int)));
                    xr = q as int + 1;
                    if k + 1 < n { assert(fr@[k as int] < fr@[k + 1]); }
                }
            }
            proof {
                if hit {
                    assert(sel@ == s0.push(q));
                    lemma_sel_push(s0, q, fr@, k as int, s, sv);
                } else {
                    assert(sel@ == s0);
                    assert forall|k2: int| 0 <= k2 < k + 1 && s.contains(sk(sv)[fr@[k2] as int] as int)
                        implies exists|i: int| 0 <= i < sel@.len() && #[trigger] sel@[i] == fr@[k2] by {
                        if k2 == k { assert(!s.contains(sk(sv)[fr@[k2] as int] as int)); }
                    }
                }
            }
            k = k + 1;
        }
        proof {
            assert forall|x: int| lo <= x < hi && #[trigger] snat(sv, ps, x) && s.contains(sk(sv)[x] as int)
                implies exists|i: int| 0 <= i < sel@.len() && sel@[i] == x by {
                let k2 = choose|k2: int| 0 <= k2 < fr@.len() && fr@[k2] == x;
                assert(s.contains(sk(sv)[fr@[k2] as int] as int));
            }
            if ns > 0 {
                lemma_offs_mono(tnv, ns as int, xr, hi as int);
                lemma_offs_mono(tav, ns as int, xr, hi as int);
            }
        }
        SelOut { sel, no, nb, ao, ab }
    }
}

/// The rows of the named pieces whose key qualifies, one task per piece.
fn select_named(c: &Cols, nm: &Named, ss: &Arc<SuppSet>, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (r: Vec<SelOut>)
    requires
        cols_ok(*c, sv), named_ok(*nm, sv, ps), nm.ns == c.ns, (**ss).kb matches Some(kb) ==> kb_ok(kb, ints((**ss).keys@)),
    ensures
        r@.len() == nm.nt,
        forall|t: int| 0 <= t < nm.nt ==> #[trigger] selout_ok(r@[t], sv, ps, split(nm.ns as int, nm.nt as int, t),
            split(nm.ns as int, nm.nt as int, t + 1), ints((**ss).keys@)),
{
    let nt = nm.nt;
    let ns = nm.ns;
    let ghost outs = (*nm.outs)@;
    let mut tasks: Vec<SelTask> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            named_ok(*nm, sv, ps), outs == (*nm.outs)@, nt == nm.nt, ns == nm.ns, t <= nt, tasks@.len() == t,
            (**ss).kb matches Some(kb) ==> kb_ok(kb, ints((**ss).keys@)), cols_ok(*c, sv), ns == c.ns,
            forall|i: int| 0 <= i < t ==> (#[trigger] tasks@[i]).pre() && (*tasks@[i].ss).keys@ == (**ss).keys@
                && tasks@[i].lo as int == split(ns as int, nt as int, i) && tasks@[i].hi as int == split(ns as int, nt as int, i + 1)
                && tasks@[i].sv@ == sv && tasks@[i].ps@ == ps,
        decreases nt - t,
    {
        let lo = split_exec(ns, nt, t);
        let hi = split_exec(ns, nt, t + 1);
        proof {
            lemma_split(ns as int, nt as int, t as int, t as int + 1);
            assert(srows_ok(outs[t as int].1.0@, outs[t as int].1.1@, sv, ps, lo as int, hi as int));
        }
        proof { lemma_split(ns as int, nt as int, t as int + 1, nt as int); }
        tasks.push(SelTask { outs: nm.outs.clone(), t, lo, hi, ss: ss.clone(), sname: c.sname, saddr: c.saddr, ns, sv: Ghost(sv), ps: Ghost(ps) });
        t = t + 1;
    }
    let ghost tv = tasks@;
    let r = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => {
            // fork_join always returns Ok
            proof { assert(false); }
            Vec::new()
        },
    };
    proof {
        assert forall|t2: int| 0 <= t2 < nt implies #[trigger] selout_ok(r@[t2], sv, ps, split(ns as int, nt as int, t2),
            split(ns as int, nt as int, t2 + 1), ints((**ss).keys@)) by {
            assert(tv[t2].post(r@[t2]));
        }
    }
    r
}

/// A nation row named `$3` with key `v`, if any: one probe of the index (a linear search of `ma` only when the
/// index could not be built).
fn find_nation(c: &Cols, ma: &Vec<usize>, nix: &NatIdx, v: i64, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (r: Option<usize>)
    requires cols_ok(*c, sv), nations_ok(ma@, sv, ps), natidx_ok(*nix, ma@, sv),
    ensures
        r matches Some(a) ==> a < n_n(sv) && nk(sv)[a as int] == v && nname(sv, a as int) == nat_of(ps),
        r is None ==> forall|a: int| 0 <= a < n_n(sv) ==> !(v == #[trigger] nk(sv)[a] && nname(sv, a) == nat_of(ps)),
{
    match &nix.kb {
        Some(kb) => {
            let ghost ks = ints(nix.keys@);
            match kb_find(kb, v, Ghost(ks)) {
                Some(i) => {
                    let a = ma[i];
                    proof {
                        assert(ks[i as int] == nix.keys@[i as int] as int);
                        assert(nix.keys@[i as int] == nk(sv)[ma@[i as int] as int]);
                    }
                    Some(a)
                },
                None => {
                    proof {
                        assert forall|a: int| 0 <= a < n_n(sv) implies !(v == #[trigger] nk(sv)[a] && nname(sv, a) == nat_of(ps)) by {
                            if v == nk(sv)[a] && nname(sv, a) == nat_of(ps) {
                                let i = choose|i: int| 0 <= i < ma@.len() && #[trigger] ma@[i] == a;
                                assert(nix.keys@[i] == nk(sv)[ma@[i] as int]);
                                assert(ks[i] == v as int);
                                assert(ks.contains(v as int));
                            }
                        }
                    }
                    None
                },
            }
        },
        None => find_nation_scan(c, ma, v, Ghost(sv), Ghost(ps)),
    }
}

/// A nation row named `$3` with key `v`, if any, by a search of `ma`.
fn find_nation_scan(c: &Cols, ma: &Vec<usize>, v: i64, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (r: Option<usize>)
    requires cols_ok(*c, sv), nations_ok(ma@, sv, ps),
    ensures
        r matches Some(a) ==> a < n_n(sv) && nk(sv)[a as int] == v && nname(sv, a as int) == nat_of(ps),
        r is None ==> forall|a: int| 0 <= a < n_n(sv) ==> !(v == #[trigger] nk(sv)[a] && nname(sv, a) == nat_of(ps)),
{
    let k = ma.len();
    let mut i: usize = 0;
    while i < k
        invariant cols_ok(*c, sv), nations_ok(ma@, sv, ps), k == ma@.len(), i <= k,
            forall|i2: int| 0 <= i2 < i ==> nk(sv)[#[trigger] ma@[i2] as int] != v,
        decreases k - i,
    {
        let a = ma[i];
        if c.nkey[a] == v {
            return Some(a);
        }
        i = i + 1;
    }
    proof {
        assert forall|a: int| 0 <= a < n_n(sv) implies !(v == #[trigger] nk(sv)[a] && nname(sv, a) == nat_of(ps)) by {
            if nname(sv, a) == nat_of(ps) {
                let i2 = choose|i2: int| 0 <= i2 < ma@.len() && #[trigger] ma@[i2] == a;
                assert(nk(sv)[ma@[i2] as int] != v);
            }
        }
    }
    None
}

/// The columns built so far hold the rows of the suppliers `0..r`, within the stored text sizes.
pub open spec fn out_inv(c: Cols, sv: StoresView, ps: Seq<Literal>, lo: int, hi: int, r: int, no: Seq<usize>, nb: Seq<u8>,
    ao: Seq<usize>, ab: Seq<u8>, rows: int, names: Seq<Seq<u8>>, addrs: Seq<Seq<u8>>) -> bool {
    &&& 0 <= r <= n_s(sv)
    &&& col_holds(no, nb, names) && col_holds(ao, ab, addrs) && names.len() == rows && addrs.len() == rows && rows <= r
    &&& rows_upto(sv, ps, lo, hi, r).len() == rows
    &&& forall|i: int| 0 <= i < rows ==> #[trigger] rows_upto(sv, ps, lo, hi, r)[i] == seq![Val::Text(names[i]), Val::Text(addrs[i])]
    &&& n_s(sv) > 0 ==> nb.len() <= sname_col(sv).offsets[r] - sname_col(sv).offsets[0]
        && ab.len() <= saddr_col(sv).offsets[r] - saddr_col(sv).offsets[0]
}

/// The output rows of supplier row `r`: one row when a nation row named `$3` has its key and its key qualifies.
fn emit_supplier(c: &Cols, ss: &SuppSet, ma: &Vec<usize>, nix: &NatIdx, r: usize, key: i64, named: bool, no: &mut Vec<usize>, nb: &mut Vec<u8>,
    ao: &mut Vec<usize>, ab: &mut Vec<u8>, rows: &mut usize, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>,
    Ghost(lo): Ghost<int>, Ghost(hi): Ghost<int>, Ghost(names): Ghost<Seq<Seq<u8>>>, Ghost(addrs): Ghost<Seq<Seq<u8>>>)
    -> (out: Ghost<(Seq<Seq<u8>>, Seq<Seq<u8>>)>)
    requires
        cols_ok(*c, sv), stores_wf(sv), keys_unique(nk(sv)), supp_ok(*ss, sv, ps, lo, hi), r < c.ns, nations_ok(ma@, sv, ps), natidx_ok(*nix, ma@, sv),
        key == sk(sv)[r as int], named ==> snat(sv, ps, r as int),
        out_inv(*c, sv, ps, lo, hi, r as int, old(no)@, old(nb)@, old(ao)@, old(ab)@, *old(rows) as int, names, addrs),
    ensures
        out_inv(*c, sv, ps, lo, hi, r + 1, final(no)@, final(nb)@, final(ao)@, final(ab)@, *final(rows) as int, out@.0, out@.1),
{
    let ghost (tn, ta) = (sname_col(sv), saddr_col(sv));
    let ghost base = rows_upto(sv, ps, lo, hi, r as int);
    let ns = c.ns;
    proof {
        lemma_rows_upto_step(sv, ps, lo, hi, r as int);
        lemma_offs_mono(tn, ns as int, 0, r as int);
        lemma_offs_mono(tn, ns as int, r as int, r as int + 1);
        lemma_offs_mono(ta, ns as int, 0, r as int);
        lemma_offs_mono(ta, ns as int, r as int, r as int + 1);
    }
    // the supplier key first (the qualifying keys are few), then its nation (known for a named row)
    let inset = supp_contains(ss, key);
    let ghost mut fg: Option<int> = None;
    let emit = if inset {
        if named {
            proof {
                let a = choose|a: int| 0 <= a < n_n(sv) && #[trigger] nk(sv)[a] as int == snk(sv)[r as int] as int && nname(sv, a) == nat_of(ps);
                assert(fsup(sv, ps, sk(sv)[r as int] as int));
                fg = Some(a);
            }
            true
        } else {
            match find_nation(c, ma, nix, c.snk[r], Ghost(sv), Ghost(ps)) {
                Some(a) => {
                    proof {
                        // the supplier's nation is named $3: its key is in `fsup`, where the set decides `in_supp`
                        assert(nat_key(sv, ps, snk(sv)[r as int] as int));
                        assert(fsup(sv, ps, sk(sv)[r as int] as int));
                        fg = Some(a as int);
                    }
                    true
                },
                None => false,
            }
        }
    } else {
        proof {
            if !fsup(sv, ps, sk(sv)[r as int] as int) {
                assert forall|a: int| 0 <= a < n_n(sv) implies !(snk(sv)[r as int] == #[trigger] nk(sv)[a] && nname(sv, a) == nat_of(ps)) by {
                    if snk(sv)[r as int] == nk(sv)[a] && nname(sv, a) == nat_of(ps) {
                        assert(nat_key(sv, ps, snk(sv)[r as int] as int));
                        assert(fsup(sv, ps, sk(sv)[r as int] as int));
                    }
                }
            }
        }
        false
    };
    proof {
        lemma_rows_of_supp(sv, ps, lo, hi, r as int, fg);
    }
    if emit {
        let (s1, e1) = text_range(c.sname, r, Ghost(tn), Ghost(n_s(sv) as int));
        let (s2, e2) = text_range(c.saddr, r, Ghost(ta), Ghost(n_s(sv) as int));
        proof {
            assert(c.sname.bytes@.len() == c.sname.blen && c.saddr.bytes@.len() == c.saddr.blen);
        }
        col_push(no, nb, c.sname.bytes, s1, e1, Ghost(names));
        col_push(ao, ab, c.saddr.bytes, s2, e2, Ghost(addrs));
        let ghost names2 = names.push(sname(sv, r as int));
        let ghost addrs2 = addrs.push(saddr(sv, r as int));
        *rows = *rows + 1;
        proof {
            let after = rows_upto(sv, ps, lo, hi, r as int + 1);
            assert(after =~= base.push(seq![Val::Text(sname(sv, r as int)), Val::Text(saddr(sv, r as int))]));
            assert forall|i: int| 0 <= i < *rows implies #[trigger] after[i] == seq![Val::Text(names2[i]), Val::Text(addrs2[i])] by {
                if i < *rows - 1 {
                    assert(after[i] == base[i]);
                }
            }
        }
        Ghost((names2, addrs2))
    } else {
        proof {
            assert(rows_upto(sv, ps, lo, hi, r as int + 1) =~= base);
        }
        Ghost((names, addrs))
    }
}

/// Two well-formed columns of `n` rows make well-formed result columns.
proof fn lemma_output_wf(rc: ResultColumns, c0: ResultColumn, c1: ResultColumn)
    requires rc.columns@ == seq![c0, c1], column_wf(c0, rc.rows as nat), column_wf(c1, rc.rows as nat),
    ensures columns_wf(rc),
{
    hide(column_wf);
    assert forall|k: int| 0 <= k < rc.columns@.len() implies column_wf(#[trigger] rc.columns@[k], rc.rows as nat) by {
        if k == 0 { assert(rc.columns@[k] == c0); } else { assert(rc.columns@[k] == c1); }
    }
}

/// The finished columns are the body's rows.
proof fn lemma_output_done(rc: ResultColumns, c0: ResultColumn, c1: ResultColumn, out: Seq<Row>, names: Seq<Seq<u8>>, addrs: Seq<Seq<u8>>)
    requires
        rc.columns@ == seq![c0, c1], rc.rows as int == names.len(), names.len() == addrs.len(), c0 is Text, c1 is Text,
        column_wf(c0, names.len()), column_wf(c1, addrs.len()),
        forall|i: int| 0 <= i < names.len() ==> #[trigger] column_value(c0, i) == Val::Text(names[i]),
        forall|i: int| 0 <= i < addrs.len() ==> #[trigger] column_value(c1, i) == Val::Text(addrs[i]),
        out.len() == names.len(),
        forall|i: int| 0 <= i < out.len() ==> #[trigger] out[i] == seq![Val::Text(names[i]), Val::Text(addrs[i])],
    ensures out_ok(rc, out),
{
    hide(column_wf);
    lemma_output_wf(rc, c0, c1);
    assert(rc.columns@[0] == c0 && rc.columns@[1] == c1 && rc.columns@.len() == 2);
    assert forall|i: int, k: int| 0 <= i < out.len() && 0 <= k < rc.columns@.len() implies #[trigger] out[i][k] == column_value(rc.columns@[k], i) by {
        assert(out[i] == seq![Val::Text(names[i]), Val::Text(addrs[i])]);
        if k == 0 { assert(column_value(c0, i) == Val::Text(names[i])); } else { assert(column_value(c1, i) == Val::Text(addrs[i])); }
    }
    assert forall|i: int| 0 <= i < out.len() implies (#[trigger] out[i]).len() == rc.columns@.len() && out[i][0] is Text && out[i][1] is Text by {
        assert(out[i] == seq![Val::Text(names[i]), Val::Text(addrs[i])]);
    }
    lemma_columns_view_eq(rc, out);
}

/// The answer's columns: the body's rows in its order.
pub fn build_output(c: &Cols, ss: &Arc<SuppSet>, ma: &Vec<usize>, nix: &NatIdx, fro: &Option<Named>, dispatch: &mut Dispatch,
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>, Ghost(lo): Ghost<int>, Ghost(hi): Ghost<int>) -> (rc: ResultColumns)
    requires
        cols_ok(*c, sv), stores_wf(sv), keys_unique(nk(sv)), supp_ok(**ss, sv, ps, lo, hi), nations_ok(ma@, sv, ps),
        natidx_ok(*nix, ma@, sv), fro matches Some(nm) ==> named_ok(*nm, sv, ps),
    ensures out_ok(rc, out_rows(sv, ps, lo, hi)),
{
    let ssr: &SuppSet = &**ss;
    let ns = c.ns;
    let (mut no, mut nb) = text_column();
    let (mut ao, mut ab) = text_column();
    let mut rows: usize = 0;
    let ghost mut names: Seq<Seq<u8>> = Seq::empty();
    let ghost mut addrs: Seq<Seq<u8>> = Seq::empty();
    let mut r: usize = 0;
    proof {
        lemma_rows_upto_ends(sv, ps, lo, hi);
        lemma_col_empty(no@, nb@);
        lemma_col_empty(ao@, ab@);
        if ns > 0 { lemma_offs_mono(sname_col(sv), ns as int, 0, 0); lemma_offs_mono(saddr_col(sv), ns as int, 0, 0); }
    }
    match fro {
        Some(nm) => {
            // only the rows of suppliers in a nation named `$3` can give rows: per named piece, a parallel task picks
            // those whose key qualifies; their rows are then emitted in order
            let sels = select_named(c, nm, ss, dispatch, Ghost(sv), Ghost(ps));
            let nt = nm.nt;
            // the sizes of the answer's columns, so that they never grow
            let mut tr: usize = 0;
            let mut tb0: usize = 0;
            let mut tb1: usize = 0;
            let mut k: usize = 0;
            while k < sels.len()
                invariant k <= sels@.len(),
                decreases sels@.len() - k,
            {
                tr = sat_add(tr, sels[k].sel.len());
                tb0 = sat_add(tb0, sels[k].nb.len());
                tb1 = sat_add(tb1, sels[k].ab.len());
                k = k + 1;
            }
            let (no2, nb2) = text_column_cap(tr, tb0);
            let (ao2, ab2) = text_column_cap(tr, tb1);
            no = no2;
            nb = nb2;
            ao = ao2;
            ab = ab2;
            proof { lemma_split(ns as int, nt as int, 0, 0); }
            let mut t: usize = 0;
            while t < nt
                invariant
                    cols_ok(*c, sv), stores_wf(sv), keys_unique(nk(sv)), supp_ok(*ssr, sv, ps, lo, hi), ns == c.ns,
                    nations_ok(ma@, sv, ps), natidx_ok(*nix, ma@, sv), named_ok(*nm, sv, ps), nt == nm.nt, ns == nm.ns,
                    sels@.len() == nt, t <= nt, r as int == split(ns as int, nt as int, t as int),
                    ssr.kb matches Some(kb) ==> kb_ok(kb, ints(ssr.keys@)), (**ss).keys@ == ssr.keys@,
                    forall|t2: int| 0 <= t2 < nt ==> #[trigger] selout_ok(sels@[t2], sv, ps, split(ns as int, nt as int, t2),
                        split(ns as int, nt as int, t2 + 1), ints(ssr.keys@)),
                    out_inv(*c, sv, ps, lo, hi, r as int, no@, nb@, ao@, ab@, rows as int, names, addrs),
                decreases nt - t,
            {
                proof { lemma_split(ns as int, nt as int, t as int, t as int + 1); }
                let phi = split_exec(ns, nt, t + 1);
                let so = &sels[t];
                let m = so.sel.len();
                let ghost plo = r as int;
                let ghost sl = so.sel@;
                proof {
                    assert(selout_ok(sels@[t as int], sv, ps, plo, phi as int, ints(ssr.keys@)));
                    lemma_sel_len(sl, plo, phi as int, m as int);
                    if ns > 0 {
                        lemma_offs_mono(sname_col(sv), ns as int, 0, plo);
                        lemma_offs_mono(saddr_col(sv), ns as int, 0, plo);
                        lemma_offs_mono(sname_col(sv), ns as int, phi as int, ns as int);
                        lemma_offs_mono(saddr_col(sv), ns as int, phi as int, ns as int);
                    }
                    reveal(col_holds);
                }
                let ghost (n0, a0, rows0, no0, nb0, ao0, ab0) = (names, addrs, rows as int, no@, nb@, ao@, ab@);
                col_append(&mut no, &mut nb, &so.no, &so.nb, Ghost(names), Ghost(sel_names(sv, sl)));
                col_append(&mut ao, &mut ab, &so.ao, &so.ab, Ghost(addrs), Ghost(sel_addrs(sv, sl)));
                rows = rows + m;
                proof {
                    lemma_piece_inv(*c, sv, ps, lo, hi, plo, phi as int, no0, nb0, ao0, ab0, rows0, n0, a0, sl, ints(ssr.keys@), *ssr,
                        so.nb@.len() as int, so.ab@.len() as int, no@, nb@, ao@, ab@);
                    names = n0 + sel_names(sv, sl);
                    addrs = a0 + sel_addrs(sv, sl);
                }
                r = phi;
                t = t + 1;
            }
            proof { lemma_split(ns as int, nt as int, nt as int, nt as int); }
        },
        None => {
            while r < ns
                invariant
                    cols_ok(*c, sv), stores_wf(sv), keys_unique(nk(sv)), supp_ok(*ssr, sv, ps, lo, hi), ns == c.ns, r <= ns,
                    nations_ok(ma@, sv, ps), natidx_ok(*nix, ma@, sv),
                    out_inv(*c, sv, ps, lo, hi, r as int, no@, nb@, ao@, ab@, rows as int, names, addrs),
                decreases ns - r,
            {
                let g = emit_supplier(c, ssr, ma, nix, r, c.skey[r], false, &mut no, &mut nb, &mut ao, &mut ab, &mut rows, Ghost(sv), Ghost(ps),
                    Ghost(lo), Ghost(hi), Ghost(names), Ghost(addrs));
                proof {
                    names = g@.0;
                    addrs = g@.1;
                }
                r = r + 1;
            }
        },
    }
    proof {
        lemma_col_done(no, nb, names);
        lemma_col_done(ao, ab, addrs);
    }
    let c0 = ResultColumn::Text { offsets: no, bytes: nb };
    let c1 = ResultColumn::Text { offsets: ao, bytes: ab };
    let mut cols: Vec<ResultColumn> = Vec::new();
    cols.push(c0);
    cols.push(c1);
    let rc = ResultColumns { rows, columns: cols };
    proof {
        let out = out_rows(sv, ps, lo, hi);
        assert(out == rows_upto(sv, ps, lo, hi, n_s(sv) as int));
        assert(rc.columns@ =~= seq![c0, c1]);
        lemma_output_done(rc, c0, c1, out, names, addrs);
    }
    rc
}

// ------------------------------------------------------------------------------------------------ the order

/// `lex_cmp(b[s1..e1], b[s2..e2]) <= 0`.
/// Equal bytes `j .. j + k` of both texts do not change their order.
pub proof fn lemma_lex_skip(x: Seq<u8>, y: Seq<u8>, j: int, k: int)
    requires 0 <= j, 0 <= k, j + k <= x.len(), j + k <= y.len(), forall|d: int| 0 <= d < k ==> #[trigger] x[j + d] == y[j + d],
    ensures lex_cmp(x.subrange(j, x.len() as int), y.subrange(j, y.len() as int))
        == lex_cmp(x.subrange(j + k, x.len() as int), y.subrange(j + k, y.len() as int)),
    decreases k,
{
    if k > 0 {
        let xj = x.subrange(j, x.len() as int);
        let yj = y.subrange(j, y.len() as int);
        assert(x[j + 0] == y[j + 0]);
        assert(xj[0] == x[j] && yj[0] == y[j]);
        assert(xj.drop_first() =~= x.subrange(j + 1, x.len() as int));
        assert(yj.drop_first() =~= y.subrange(j + 1, y.len() as int));
        assert forall|d: int| 0 <= d < k - 1 implies #[trigger] x[(j + 1) + d] == y[(j + 1) + d] by {
            assert(x[j + (d + 1)] == y[j + (d + 1)]);
        }
        lemma_lex_skip(x, y, j + 1, k - 1);
    }
}

fn range_lex_le(b: &Vec<u8>, s1: usize, e1: usize, s2: usize, e2: usize) -> (r: bool)
    requires s1 <= e1 <= b@.len(), s2 <= e2 <= b@.len(),
    ensures r == (lex_cmp(b@.subrange(s1 as int, e1 as int), b@.subrange(s2 as int, e2 as int)) <= 0),
{
    let ghost x = b@.subrange(s1 as int, e1 as int);
    let ghost y = b@.subrange(s2 as int, e2 as int);
    let mut j: usize = 0;
    proof {
        assert(x.subrange(0, x.len() as int) =~= x);
        assert(y.subrange(0, y.len() as int) =~= y);
    }
    // 8 equal bytes at a time (one word each), then byte by byte
    let bs = b.as_slice();
    let mut go = true;
    while go && e1 - s1 - j >= 8 && e2 - s2 - j >= 8
        invariant
            s1 <= e1 <= b@.len(), s2 <= e2 <= b@.len(), j <= e1 - s1, j <= e2 - s2, bs@ == b@,
            x == b@.subrange(s1 as int, e1 as int), y == b@.subrange(s2 as int, e2 as int),
            lex_cmp(x, y) == lex_cmp(x.subrange(j as int, x.len() as int), y.subrange(j as int, y.len() as int)),
        decreases e1 - s1 - j, (if go { 1int } else { 0int }),
    {
        let w1 = load8(bs, s1 + j);
        let w2 = load8(bs, s2 + j);
        if w1 == w2 {
            proof {
                assert forall|d: int| 0 <= d < 8 implies #[trigger] x[j + d] == y[j + d] by {
                    assert(x[j + d] == b@[s1 + j + d] && y[j + d] == b@[s2 + j + d]);
                    if d == 0 { assert(b@[s1 + j + 0] == b@[s1 + j as int] && b@[s2 + j + 0] == b@[s2 + j as int]); }
                }
                lemma_lex_skip(x, y, j as int, 8);
            }
            j = j + 8;
        } else {
            go = false;
        }
    }
    loop
        invariant
            s1 <= e1 <= b@.len(), s2 <= e2 <= b@.len(), j <= e1 - s1, j <= e2 - s2,
            x == b@.subrange(s1 as int, e1 as int), y == b@.subrange(s2 as int, e2 as int),
            lex_cmp(x, y) == lex_cmp(x.subrange(j as int, x.len() as int), y.subrange(j as int, y.len() as int)),
        decreases e1 - s1 - j,
    {
        let ghost xj = x.subrange(j as int, x.len() as int);
        let ghost yj = y.subrange(j as int, y.len() as int);
        if s1 + j == e1 {
            proof { assert(xj.len() == 0); }
            return true;
        }
        if s2 + j == e2 {
            proof { assert(yj.len() == 0 && xj.len() > 0); }
            return false;
        }
        let u = b[s1 + j];
        let w = b[s2 + j];
        proof { assert(xj[0] == u && yj[0] == w); }
        if u < w {
            return true;
        }
        if u > w {
            return false;
        }
        proof {
            assert(xj.drop_first() =~= x.subrange(j + 1, x.len() as int));
            assert(yj.drop_first() =~= y.subrange(j + 1, y.len() as int));
        }
        j = j + 1;
    }
}

/// The ORDER BY comparison of two rows whose first values are texts is their byte order.
proof fn lemma_keys_cmp_text(r1: Row, r2: Row, a: Seq<u8>, b: Seq<u8>)
    requires r1.len() > 0, r2.len() > 0, r1[0] == Val::Text(a), r2[0] == Val::Text(b),
    ensures keys_cmp(q_keys(), r1, r2) == lex_cmp(a, b),
{
    let ks = q_keys();
    assert(ks.drop_first() =~= Seq::<OrderKey>::empty());
    assert(keys_cmp(ks.drop_first(), r1, r2) == 0);
    assert(compare(Val::Text(a), Val::Text(b)) == Some(lex_cmp(a, b)));
    assert(key_cmp(ks[0], r1, r2) == lex_cmp(a, b));
}

/// The names of the column of the rows `out` (position 0 of every row).
pub open spec fn name_of(out: Seq<Row>, i: int) -> Seq<u8> { out[i][0]->Text_0 }

/// Whether the rows' names do not decrease (then they are in `ORDER BY s_name` order).
pub fn names_sorted(rc: &ResultColumns, Ghost(out): Ghost<Seq<Row>>) -> (r: bool)
    requires out_ok(*rc, out),
    ensures r ==> sorted_by(q_keys(), out),
{
    let n = rc.rows;
    match &rc.columns[0] {
        ResultColumn::Text { offsets, bytes } => {
            proof {
                assert(column_wf(rc.columns@[0], n as nat));
                assert forall|i: int| 0 <= i < n implies #[trigger] name_of(out, i) == bytes@.subrange(offsets@[i] as int, offsets@[i + 1] as int) by {
                    lemma_columns_view(*rc, i, 0);
                }
            }
            if n == 0 {
                return true;
            }
            let mut i: usize = 1;
            while i < n
                invariant
                    out_ok(*rc, out), n == rc.rows, 1 <= i <= n, offsets@.len() == n + 1,
                    rc.columns@[0] == (ResultColumn::Text { offsets: *offsets, bytes: *bytes }),
                    forall|k: int| 0 <= k < n ==> #[trigger] offsets@[k] <= offsets@[k + 1] && offsets@[k + 1] <= bytes@.len(),
                    forall|k: int| 0 <= k < n ==> #[trigger] name_of(out, k) == bytes@.subrange(offsets@[k] as int, offsets@[k + 1] as int),
                    forall|u: int, w: int| 0 <= u < w < i ==> lex_cmp(#[trigger] name_of(out, u), #[trigger] name_of(out, w)) <= 0,
                decreases n - i,
            {
                proof {
                    assert(offsets@[i - 1] <= offsets@[i as int] && offsets@[i as int] <= bytes@.len());
                    assert(offsets@[i as int] <= offsets@[i + 1] && offsets@[i + 1] <= bytes@.len());
                }
                if !range_lex_le(bytes, offsets[i - 1], offsets[i], offsets[i], offsets[i + 1]) {
                    return false;
                }
                proof {
                    let prev = name_of(out, i - 1);
                    let cur = name_of(out, i as int);
                    assert(lex_cmp(prev, cur) <= 0);
                    assert forall|u: int, w: int| 0 <= u < w < i + 1 implies lex_cmp(#[trigger] name_of(out, u), #[trigger] name_of(out, w)) <= 0 by {
                        if w == i && u < i - 1 {
                            lemma_lex_cmp_trans(name_of(out, u), prev, cur);
                        }
                    }
                }
                i = i + 1;
            }
            proof {
                assert forall|u: int, w: int| 0 <= u < w < out.len() implies keys_cmp(q_keys(), #[trigger] out[u], #[trigger] out[w]) <= 0 by {
                    assert(out[u][0] == Val::Text(name_of(out, u)));
                    assert(out[w][0] == Val::Text(name_of(out, w)));
                    lemma_keys_cmp_text(out[u], out[w], name_of(out, u), name_of(out, w));
                }
            }
            true
        },
        _ => {
            proof { assert(false); }
            false
        },
    }
}

/// Byte range `k` of an offset column is ordered and inside `l` bytes. A function of its own, so the facts about
/// ranges trigger on it and never chain from offset `k` to offset `k + 1`.
pub open spec fn rng(o: Seq<usize>, l: int, k: int) -> bool { o[k] <= o[k + 1] && o[k + 1] <= l }

/// Every byte range of a well-formed text column.
proof fn lemma_text_ranges(rows: nat, offs: Vec<usize>, bytes: Vec<u8>)
    requires column_wf(ResultColumn::Text { offsets: offs, bytes }, rows),
    ensures offs@.len() == rows + 1, forall|k: int| 0 <= k < rows ==> #[trigger] rng(offs@, bytes@.len() as int, k),
{
    assert(offs@.len() == rows + 1);
    reveal(column_wf);
    assert(forall|i: int| 0 <= i < rows ==> #[trigger] offs@[i] <= offs@[i + 1] && offs@[i + 1] <= bytes@.len());
    assert forall|k: int| 0 <= k < rows implies #[trigger] rng(offs@, bytes@.len() as int, k) by {}
}

/// The rows of the columns as their byte ranges.
proof fn lemma_rows_ranges(rc: ResultColumns, out: Seq<Row>, o0: Vec<usize>, b0: Vec<u8>, o1: Vec<usize>, b1: Vec<u8>)
    requires
        out_ok(rc, out),
        rc.columns@[0] == (ResultColumn::Text { offsets: o0, bytes: b0 }),
        rc.columns@[1] == (ResultColumn::Text { offsets: o1, bytes: b1 }),
    ensures
        out.len() == rc.rows, o0@.len() == rc.rows + 1, o1@.len() == rc.rows + 1,
        forall|k: int| 0 <= k < rc.rows ==> #[trigger] rng(o0@, b0@.len() as int, k) && rng(o1@, b1@.len() as int, k),
        forall|k: int| 0 <= k < rc.rows ==> #[trigger] out[k] == seq![Val::Text(b0@.subrange(o0@[k] as int, o0@[k + 1] as int)),
            Val::Text(b1@.subrange(o1@[k] as int, o1@[k + 1] as int))],
{
    assert(column_wf(rc.columns@[0], rc.rows as nat) && column_wf(rc.columns@[1], rc.rows as nat));
    lemma_text_ranges(rc.rows as nat, o0, b0);
    lemma_text_ranges(rc.rows as nat, o1, b1);
    assert forall|k: int| 0 <= k < rc.rows implies #[trigger] out[k] == seq![Val::Text(b0@.subrange(o0@[k] as int, o0@[k + 1] as int)),
        Val::Text(b1@.subrange(o1@[k] as int, o1@[k + 1] as int))] by {
        lemma_columns_view(rc, k, 0);
        lemma_columns_view(rc, k, 1);
        assert(out[k] =~= seq![Val::Text(b0@.subrange(o0@[k] as int, o0@[k + 1] as int)),
            Val::Text(b1@.subrange(o1@[k] as int, o1@[k + 1] as int))]);
    }
    assert forall|k: int| 0 <= k < rc.rows implies #[trigger] rng(o0@, b0@.len() as int, k) && rng(o1@, b1@.len() as int, k) by {
        assert(rng(o0@, b0@.len() as int, k));
        assert(rng(o1@, b1@.len() as int, k));
    }
}

/// The rows of the columns, one `Vec` per row (for the sort of the general case).
pub fn rows_of(rc: &ResultColumns, Ghost(out): Ghost<Seq<Row>>) -> (rows: Vec<Vec<EVal>>)
    requires out_ok(*rc, out),
    ensures view_rows(rows@) == out,
{
    let n = rc.rows;
    let mut rows: Vec<Vec<EVal>> = Vec::new();
    match (&rc.columns[0], &rc.columns[1]) {
        (ResultColumn::Text { offsets: o0, bytes: b0 }, ResultColumn::Text { offsets: o1, bytes: b1 }) => {
            proof { lemma_rows_ranges(*rc, out, *o0, *b0, *o1, *b1); }
            let mut i: usize = 0;
            while i < n
                invariant
                    n == rc.rows, i <= n, rows@.len() == i, out.len() == n, o0@.len() == n + 1, o1@.len() == n + 1,
                    forall|k: int| 0 <= k < n ==> #[trigger] rng(o0@, b0@.len() as int, k) && rng(o1@, b1@.len() as int, k),
                    forall|k: int| 0 <= k < n ==> #[trigger] out[k] == seq![Val::Text(b0@.subrange(o0@[k] as int, o0@[k + 1] as int)),
                        Val::Text(b1@.subrange(o1@[k] as int, o1@[k + 1] as int))],
                    forall|k: int| 0 <= k < i ==> view_row(#[trigger] rows@[k]@) == out[k],
                decreases n - i,
            {
                proof { assert(rng(o0@, b0@.len() as int, i as int) && rng(o1@, b1@.len() as int, i as int)); }
                let name = crate::agent::partpass::copy_bytes(b0.as_slice(), o0[i], o0[i + 1]);
                let addr = crate::agent::partpass::copy_bytes(b1.as_slice(), o1[i], o1[i + 1]);
                let mut row: Vec<EVal> = Vec::new();
                row.push(EVal::Text(name));
                row.push(EVal::Text(addr));
                proof {
                    assert(view_row(row@) =~= out[i as int]);
                }
                rows.push(row);
                i = i + 1;
            }
            proof {
                assert(view_rows(rows@) =~= out) by {
                    assert forall|k: int| 0 <= k < out.len() implies view_rows(rows@)[k] == out[k] by {}
                }
            }
        },
        _ => {
            proof { assert(false); }
        },
    }
    rows
}

// ------------------------------------------------------------------------------------------------ sorting the rows

/// The name of row `u` of a text column (offsets `o`, bytes `b`).
pub open spec fn nm(b: Seq<u8>, o: Seq<usize>, u: int) -> Seq<u8> { b.subrange(o[u] as int, o[u + 1] as int) }

/// Row `u`'s name is not after row `v`'s.
pub open spec fn nle(b: Seq<u8>, o: Seq<usize>, u: int, v: int) -> bool { lex_cmp(nm(b, o, u), nm(b, o, v)) <= 0 }

/// The offsets of `n` rows are well formed.
pub open spec fn offs_ok(b: Seq<u8>, o: Seq<usize>, n: int) -> bool {
    o.len() == n + 1 && forall|k: int| 0 <= k < n ==> #[trigger] rng(o, b.len() as int, k)
}

/// The row indices `s` are below `n` and in name order.
pub open spec fn isorted(b: Seq<u8>, o: Seq<usize>, n: int, s: Seq<usize>) -> bool {
    &&& forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] < n
    &&& forall|i: int, j: int| 0 <= i < j < s.len() ==> nle(b, o, #[trigger] s[i] as int, #[trigger] s[j] as int)
}

/// `nle` is transitive.
proof fn lemma_nle_trans(b: Seq<u8>, o: Seq<usize>, u: int, v: int, w: int)
    requires nle(b, o, u, v), nle(b, o, v, w),
    ensures nle(b, o, u, w),
{
    lemma_lex_cmp_trans(nm(b, o, u), nm(b, o, v), nm(b, o, w));
}

/// `nle` is total.
proof fn lemma_nle_total(b: Seq<u8>, o: Seq<usize>, u: int, v: int)
    ensures nle(b, o, u, v) || nle(b, o, v, u),
{
    crate::bridge::order::lemma_lex_cmp_antisym(nm(b, o, u), nm(b, o, v));
}

pub fn name_le(b: &Vec<u8>, o: &Vec<usize>, n: usize, u: usize, v: usize) -> (r: bool)
    requires offs_ok(b@, o@, n as int), u < n, v < n,
    ensures r == nle(b@, o@, u as int, v as int),
{
    proof {
        assert(rng(o@, b@.len() as int, u as int));
        assert(rng(o@, b@.len() as int, v as int));
    }
    range_lex_le(b, o[u], o[u + 1], o[v], o[v + 1])
}

/// The merge of two name-ordered index lists.
pub fn merge(b: &Vec<u8>, o: &Vec<usize>, n: usize, ky: &Vec<u64>, Ghost(l): Ghost<int>, x: &Vec<usize>, y: &Vec<usize>) -> (r: Vec<usize>)
    requires
        offs_ok(b@, o@, n as int), keys_ok(b@, o@, n as int, l, ky@), isorted(b@, o@, n as int, x@), isorted(b@, o@, n as int, y@),
        x@.len() + y@.len() <= usize::MAX,
    ensures isorted(b@, o@, n as int, r@), r@.to_multiset() == x@.to_multiset().add(y@.to_multiset()),
{
    let xl = x.len();
    let yl = y.len();
    let mut r: Vec<usize> = Vec::with_capacity(xl + yl);
    let mut i: usize = 0;
    let mut j: usize = 0;
    proof {
        assert(x@.subrange(0, 0) =~= Seq::<usize>::empty());
        assert(y@.subrange(0, 0) =~= Seq::<usize>::empty());
        let e = Seq::<usize>::empty();
        e.to_multiset_ensures();
        vstd::multiset::lemma_multiset_empty_len(e.to_multiset());
        assert(r@ =~= e);
        assert(e.to_multiset().add(e.to_multiset()) =~= e.to_multiset());
    }
    while i < xl || j < yl
        invariant
            offs_ok(b@, o@, n as int), keys_ok(b@, o@, n as int, l, ky@), isorted(b@, o@, n as int, x@), isorted(b@, o@, n as int, y@),
            xl == x@.len(), yl == y@.len(), i <= xl, j <= yl, r@.len() == i + j, xl + yl <= usize::MAX,
            isorted(b@, o@, n as int, r@),
            r@.to_multiset() == x@.subrange(0, i as int).to_multiset().add(y@.subrange(0, j as int).to_multiset()),
            forall|k: int| 0 <= k < r@.len() && i < xl ==> nle(b@, o@, #[trigger] r@[k] as int, x@[i as int] as int),
            forall|k: int| 0 <= k < r@.len() && j < yl ==> nle(b@, o@, #[trigger] r@[k] as int, y@[j as int] as int),
        decreases xl + yl - i - j,
    {
        let take_x = if i < xl && j < yl {
            let (u, v) = (x[i], y[j]);
            key_le(b, o, n, Ghost(l), Ghost(ky@), u, v, ky[u], ky[v])
        } else {
            i < xl
        };
        let v = if take_x { x[i] } else { y[j] };
        let ghost r0 = r@;
        let ghost (i0, j0) = (i as int, j as int);
        r.push(v);
        proof {
            r0.to_multiset_ensures();
            assert(r@ =~= r0.push(v));
            assert(v < n);
            assert forall|a: int, c: int| 0 <= a < c < r@.len() implies nle(b@, o@, #[trigger] r@[a] as int, #[trigger] r@[c] as int) by {
                if c == r0.len() {
                    assert(r@[a] == r0[a]);
                }
            }
        }
        if take_x {
            i = i + 1;
            proof {
                assert(x@.subrange(0, i as int) =~= x@.subrange(0, i0).push(v));
                x@.subrange(0, i0).to_multiset_ensures();
                assert(r@.to_multiset() =~= x@.subrange(0, i as int).to_multiset().add(y@.subrange(0, j as int).to_multiset()));
                assert forall|k: int| 0 <= k < r@.len() && i < xl implies nle(b@, o@, #[trigger] r@[k] as int, x@[i as int] as int) by {
                    assert(nle(b@, o@, v as int, x@[i as int] as int));
                    if k < r0.len() {
                        assert(r@[k] == r0[k]);
                        lemma_nle_trans(b@, o@, r0[k] as int, v as int, x@[i as int] as int);
                    }
                }
            }
        } else {
            j = j + 1;
            proof {
                if i0 < xl {
                    lemma_nle_total(b@, o@, x@[i0] as int, y@[j0] as int);
                }
                assert(y@.subrange(0, j as int) =~= y@.subrange(0, j0).push(v));
                y@.subrange(0, j0).to_multiset_ensures();
                assert(r@.to_multiset() =~= x@.subrange(0, i as int).to_multiset().add(y@.subrange(0, j as int).to_multiset()));
                assert forall|k: int| 0 <= k < r@.len() && j < yl implies nle(b@, o@, #[trigger] r@[k] as int, y@[j as int] as int) by {
                    assert(nle(b@, o@, v as int, y@[j as int] as int));
                    if k < r0.len() {
                        assert(r@[k] == r0[k]);
                        lemma_nle_trans(b@, o@, r0[k] as int, v as int, y@[j as int] as int);
                    }
                }
            }
        }
    }
    proof {
        assert(x@.subrange(0, xl as int) =~= x@);
        assert(y@.subrange(0, yl as int) =~= y@);
    }
    r
}

/// The indices `s[lo..hi]` in name order (merge sort).
pub fn msort(b: &Vec<u8>, o: &Vec<usize>, n: usize, ky: &Vec<u64>, Ghost(l): Ghost<int>, s: &Vec<usize>, lo: usize, hi: usize) -> (r: Vec<usize>)
    requires offs_ok(b@, o@, n as int), keys_ok(b@, o@, n as int, l, ky@), lo <= hi <= s@.len(), forall|i: int| lo <= i < hi ==> #[trigger] s@[i] < n,
    ensures isorted(b@, o@, n as int, r@), r@.to_multiset() == s@.subrange(lo as int, hi as int).to_multiset(),
    decreases hi - lo,
{
    if hi - lo <= 1 {
        let mut r: Vec<usize> = Vec::new();
        if hi > lo {
            r.push(s[lo]);
        }
        proof { assert(r@ =~= s@.subrange(lo as int, hi as int)); }
        return r;
    }
    let mid = lo + (hi - lo) / 2;
    let a = msort(b, o, n, ky, Ghost(l), s, lo, mid);
    let c = msort(b, o, n, ky, Ghost(l), s, mid, hi);
    proof {
        let (sa, sc) = (s@.subrange(lo as int, mid as int), s@.subrange(mid as int, hi as int));
        assert(s@.subrange(lo as int, hi as int) =~= sa + sc);
        vstd::seq_lib::lemma_multiset_commutative(sa, sc);
        a@.to_multiset_ensures();
        c@.to_multiset_ensures();
        sa.to_multiset_ensures();
        sc.to_multiset_ensures();
        assert(a@.len() == mid - lo);
        assert(c@.len() == hi - mid);
    }
    merge(b, o, n, ky, Ghost(l), &a, &c)
}

/// The rows of `rc` in name order: a permutation `p` of its rows, sorted by the keys (`None` only when a size
/// would not fit).
/// Rows below which the answer is sorted on the calling thread.
pub const PAR_SORT_MIN: usize = 4096;

/// The row order of the answer and its two columns in that order: the row indices in name order (for a large
/// answer with more than one worker, sorted and gathered in parallel on copies of the columns that the tasks share);
/// `None` only when a size would not fit.
fn sorted_cols(b0: &Vec<u8>, o0: &Vec<usize>, b1: &Vec<u8>, o1: &Vec<usize>, n: usize, workers: usize, dispatch: &mut Dispatch)
    -> (r: Option<(Ghost<Seq<usize>>, Vec<usize>, Vec<u8>, Vec<usize>, Vec<u8>)>)
    requires offs_ok(b0@, o0@, n as int), offs_ok(b1@, o1@, n as int), 1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(x) ==> isorted(b0@, o0@, n as int, x.0@) && x.0@.to_multiset() == ident(0, n as int).to_multiset()
            && col_holds(x.1@, x.2@, picked(b0@, o0@, x.0@, 0, x.0@.len() as int))
            && col_holds(x.3@, x.4@, picked(b1@, o1@, x.0@, 0, x.0@.len() as int)),
{
    let mut idx: Vec<usize> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant i <= n, idx@.len() == i, forall|k: int| 0 <= k < i ==> #[trigger] idx@[k] == k,
        decreases n - i,
    {
        idx.push(i);
        i = i + 1;
    }
    proof {
        assert(idx@ =~= ident(0, n as int));
        assert(idx@.subrange(0, n as int) =~= idx@);
        assert forall|i: int| 0 <= i < n implies #[trigger] idx@[i] < n by {}
    }
    if n == 0 {
        let p = gather(b0, o0, b1, o1, n, &idx, 0, 0);
        if !p.4 {
            return None;
        }
        return Some((Ghost(idx@), p.0, p.1, p.2, p.3));
    }
    if n < PAR_SORT_MIN || workers == 1 {
        // the keys of the names after their common prefix
        let l = name_lcp(b0, o0, n);
        let ky = name_keys(b0, o0, n, l);
        let srt = msort(b0, o0, n, &ky, Ghost(l as int), &idx, 0, n);
        let p = gather(b0, o0, b1, o1, n, &srt, 0, srt.len());
        if !p.4 {
            return None;
        }
        return Some((Ghost(srt@), p.0, p.1, p.2, p.3));
    }
    let bn: Arc<Vec<u8>> = Arc::new(vstd::slice::slice_to_vec(b0.as_slice()));
    let on: Arc<Vec<usize>> = Arc::new(vstd::slice::slice_to_vec(o0.as_slice()));
    let bn1: Arc<Vec<u8>> = Arc::new(vstd::slice::slice_to_vec(b1.as_slice()));
    let on1: Arc<Vec<usize>> = Arc::new(vstd::slice::slice_to_vec(o1.as_slice()));
    proof { assert((*bn)@ == b0@ && (*on)@ == o0@ && (*bn1)@ == b1@ && (*on1)@ == o1@); }
    sorted_cols_par(&bn, &on, &bn1, &on1, n, workers, dispatch)
}

/// `sorted_cols` with more than one worker, over shared columns (moved in, not copied, by the caller).
fn sorted_cols_par(bn: &Arc<Vec<u8>>, on: &Arc<Vec<usize>>, bn1: &Arc<Vec<u8>>, on1: &Arc<Vec<usize>>, n: usize, workers: usize,
    dispatch: &mut Dispatch) -> (r: Option<(Ghost<Seq<usize>>, Vec<usize>, Vec<u8>, Vec<usize>, Vec<u8>)>)
    requires offs_ok((**bn)@, (**on)@, n as int), offs_ok((**bn1)@, (**on1)@, n as int), 1 <= workers <= MAX_WORKERS, n >= 1,
    ensures
        r matches Some(x) ==> isorted((**bn)@, (**on)@, n as int, x.0@) && x.0@.to_multiset() == ident(0, n as int).to_multiset()
            && col_holds(x.1@, x.2@, picked((**bn)@, (**on)@, x.0@, 0, x.0@.len() as int))
            && col_holds(x.3@, x.4@, picked((**bn1)@, (**on1)@, x.0@, 0, x.0@.len() as int)),
{
    let ghost (b0v, o0v, b1v, o1v) = ((**bn)@, (**on)@, (**bn1)@, (**on1)@);
    let mut idx: Vec<usize> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant i <= n, idx@.len() == i, forall|k: int| 0 <= k < i ==> #[trigger] idx@[k] == k,
        decreases n - i,
    {
        idx.push(i);
        i = i + 1;
    }
    proof {
        assert(idx@ =~= ident(0, n as int));
        assert(idx@.subrange(0, n as int) =~= idx@);
        assert forall|i: int| 0 <= i < n implies #[trigger] idx@[i] < n by {}
    }
    let l = name_lcp(&*bn, &*on, n);
    let ky = name_keys(&*bn, &*on, n, l);
    let ghost kv = ky@;
    let ka: Arc<Vec<u64>> = Arc::new(ky);
    proof { assert((*ka)@ == kv); }
    let srt = match par_sort(bn, on, n, &ka, Ghost(l as int), workers, dispatch) {
        Ok(x) => x,
        Err(_) => msort(&*bn, &*on, n, &*ka, Ghost(l as int), &idx, 0, n),
    };
    let ghost sv = srt@;
    let sa: Arc<Vec<usize>> = Arc::new(srt);
    proof {
        assert((*sa)@ == sv);
        assert forall|k: int| 0 <= k < sv.len() implies #[trigger] sv[k] < n by {}
    }
    match gather_par(bn, on, bn1, on1, n, &sa, workers, dispatch) {
        Some(c) => Some((Ghost(sv), c.0, c.1, c.2, c.3)),
        None => {
            let p = gather(&*bn, &*on, &*bn1, &*on1, n, &*sa, 0, sa.len());
            if !p.4 {
                return None;
            }
            Some((Ghost(sv), p.0, p.1, p.2, p.3))
        },
    }
}

pub fn sort_output(rc: &ResultColumns, workers: usize, dispatch: &mut Dispatch, Ghost(out): Ghost<Seq<Row>>) -> (r: Option<(ResultColumns, Ghost<Seq<Row>>)>)
    requires out_ok(*rc, out), 1 <= workers <= MAX_WORKERS,
    ensures r matches Some(x) ==> out_ok(x.0, x.1@) && x.1@.to_multiset() == out.to_multiset() && sorted_by(q_keys(), x.1@),
{
    let n = rc.rows;
    match (&rc.columns[0], &rc.columns[1]) {
        (ResultColumn::Text { offsets: o0, bytes: b0 }, ResultColumn::Text { offsets: o1, bytes: b1 }) => {
            proof { lemma_rows_ranges(*rc, out, *o0, *b0, *o1, *b1); }
            let (gs, no, nb, ao, ab) = match sorted_cols(b0, o0, b1, o1, n, workers, dispatch) {
                Some(x) => x,
                None => { return None; },
            };
            let ghost srt = gs@;
            let ghost idx = ident(0, n as int);
            let ghost names = picked(b0@, o0@, srt, 0, srt.len() as int);
            let ghost addrs = picked(b1@, o1@, srt, 0, srt.len() as int);
            proof {
                srt.to_multiset_ensures();
                idx.to_multiset_ensures();
                assert(srt.len() == n);
            }
            let ghost f = |u: usize| out[u as int];
            let ghost p = srt.map_values(f);
            proof {
                lemma_col_done(no, nb, names);
                lemma_col_done(ao, ab, addrs);
            }
            let c0 = ResultColumn::Text { offsets: no, bytes: nb };
            let c1 = ResultColumn::Text { offsets: ao, bytes: ab };
            let mut cols: Vec<ResultColumn> = Vec::new();
            cols.push(c0);
            cols.push(c1);
            let rc2 = ResultColumns { rows: n, columns: cols };
            proof {
                assert(rc2.columns@ =~= seq![c0, c1]);
                assert forall|k: int| 0 <= k < p.len() implies #[trigger] p[k] == seq![Val::Text(names[k]), Val::Text(addrs[k])] by {
                    assert(srt[k] < n);
                    assert(p[k] == out[srt[k] as int]);
                }
                lemma_output_done(rc2, c0, c1, p, names, addrs);
                // a permutation of the rows
                assert(idx.map_values(f) =~= out);
                crate::link::query::lemma_map_multiset(srt, idx, f);
                // in name order
                assert forall|a: int, c: int| 0 <= a < c < p.len() implies keys_cmp(q_keys(), #[trigger] p[a], #[trigger] p[c]) <= 0 by {
                    assert(nle(b0@, o0@, srt[a] as int, srt[c] as int));
                    lemma_keys_cmp_text(p[a], p[c], nm(b0@, o0@, srt[a] as int), nm(b0@, o0@, srt[c] as int));
                }
            }
            Some((rc2, Ghost(p)))
        },
        _ => {
            proof { assert(false); }
            None
        },
    }
}


/// Columns rebuilt with the views of the original columns hold the same rows.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_cols_again(rc0: ResultColumns, d0: ResultColumn, d1: ResultColumn, out: Seq<Row>, b0v: Seq<u8>, o0v: Seq<usize>,
    b1v: Seq<u8>, o1v: Seq<usize>)
    requires
        rc0.columns@ == seq![d0, d1],
        d0 matches ResultColumn::Text { offsets, bytes } && offsets@ == o0v && bytes@ == b0v,
        d1 matches ResultColumn::Text { offsets, bytes } && offsets@ == o1v && bytes@ == b1v,
        out.len() == rc0.rows, o0v.len() == rc0.rows + 1, o1v.len() == rc0.rows + 1,
        forall|k: int| 0 <= k < rc0.rows ==> #[trigger] rng(o0v, b0v.len() as int, k) && rng(o1v, b1v.len() as int, k),
        forall|k: int| 0 <= k < rc0.rows ==> #[trigger] out[k] == seq![Val::Text(b0v.subrange(o0v[k] as int, o0v[k + 1] as int)),
            Val::Text(b1v.subrange(o1v[k] as int, o1v[k + 1] as int))],
    ensures out_ok(rc0, out),
{
    let n = rc0.rows;
    let names = Seq::new(n as nat, |k: int| b0v.subrange(o0v[k] as int, o0v[k + 1] as int));
    let addrs = Seq::new(n as nat, |k: int| b1v.subrange(o1v[k] as int, o1v[k + 1] as int));
    assert forall|k: int| 0 <= k < n implies #[trigger] o0v[k] <= o0v[k + 1] && o0v[k + 1] <= b0v.len() by {
        assert(rng(o0v, b0v.len() as int, k));
    }
    assert forall|k: int| 0 <= k < n implies #[trigger] o1v[k] <= o1v[k + 1] && o1v[k + 1] <= b1v.len() by {
        assert(rng(o0v, b0v.len() as int, k));
        assert(rng(o1v, b1v.len() as int, k));
    }
    assert(column_wf(d0, names.len()));
    assert(column_wf(d1, addrs.len()));
    assert forall|i: int| 0 <= i < names.len() implies #[trigger] column_value(d0, i) == Val::Text(names[i]) by {}
    assert forall|i: int| 0 <= i < addrs.len() implies #[trigger] column_value(d1, i) == Val::Text(addrs[i]) by {}
    assert forall|i: int| 0 <= i < out.len() implies #[trigger] out[i] == seq![Val::Text(names[i]), Val::Text(addrs[i])] by {}
    lemma_output_done(rc0, d0, d1, out, names, addrs);
}

/// `sort_output` with more than one worker, taking the columns: they are shared with the tasks as they are, not
/// copied. `Err` gives the columns back (a size that does not fit an index), unchanged.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub fn sort_output_owned(rc: ResultColumns, workers: usize, dispatch: &mut Dispatch, Ghost(out): Ghost<Seq<Row>>)
    -> (r: Result<(ResultColumns, Ghost<Seq<Row>>), ResultColumns>)
    requires out_ok(rc, out), 1 <= workers <= MAX_WORKERS, rc.rows >= 1,
    ensures
        r matches Ok(x) ==> out_ok(x.0, x.1@) && x.1@.to_multiset() == out.to_multiset() && sorted_by(q_keys(), x.1@),
        r matches Err(rc0) ==> out_ok(rc0, out),
{
    let ghost rcg = rc;
    let n = rc.rows;
    let ResultColumns { rows: _r, columns } = rc;
    let mut columns = columns;
    let ghost cv = columns@;
    let c1 = columns.pop();
    let c0 = columns.pop();
    proof {
        assert(cv.len() == 2);
        assert(c1 == Some(cv[1]));
        assert(c0 == Some(cv[0]));
    }
    match (c0, c1) {
        (Some(ResultColumn::Text { offsets: o0, bytes: b0 }), Some(ResultColumn::Text { offsets: o1, bytes: b1 })) => {
            proof { lemma_rows_ranges(rcg, out, o0, b0, o1, b1); }
            let ghost (b0v, o0v, b1v, o1v) = (b0@, o0@, b1@, o1@);
            let bn: Arc<Vec<u8>> = Arc::new(b0);
            let on: Arc<Vec<usize>> = Arc::new(o0);
            let bn1: Arc<Vec<u8>> = Arc::new(b1);
            let on1: Arc<Vec<usize>> = Arc::new(o1);
            proof { assert((*bn)@ == b0v && (*on)@ == o0v && (*bn1)@ == b1v && (*on1)@ == o1v); }
            let (gs, no, nb, ao, ab) = match sorted_cols_par(&bn, &on, &bn1, &on1, n, workers, dispatch) {
                Some(x) => x,
                None => {
                    // the columns again, as they were
                    let ob0 = vstd::slice::slice_to_vec(bn.as_slice());
                    let oo0 = vstd::slice::slice_to_vec(on.as_slice());
                    let ob1 = vstd::slice::slice_to_vec(bn1.as_slice());
                    let oo1 = vstd::slice::slice_to_vec(on1.as_slice());
                    let d0 = ResultColumn::Text { offsets: oo0, bytes: ob0 };
                    let d1 = ResultColumn::Text { offsets: oo1, bytes: ob1 };
                    let mut cols: Vec<ResultColumn> = Vec::new();
                    cols.push(d0);
                    cols.push(d1);
                    let rc0 = ResultColumns { rows: n, columns: cols };
                    proof {
                        assert(rc0.columns@ =~= seq![d0, d1]);
                        lemma_cols_again(rc0, d0, d1, out, b0v, o0v, b1v, o1v);
                    }
                    return Err(rc0);
                },
            };
            let ghost srt = gs@;
            let ghost idx = ident(0, n as int);
            let ghost names = picked(b0v, o0v, srt, 0, srt.len() as int);
            let ghost addrs = picked(b1v, o1v, srt, 0, srt.len() as int);
            proof {
                srt.to_multiset_ensures();
                idx.to_multiset_ensures();
                assert(srt.len() == n);
            }
            let ghost f = |u: usize| out[u as int];
            let ghost p = srt.map_values(f);
            proof {
                lemma_col_done(no, nb, names);
                lemma_col_done(ao, ab, addrs);
            }
            let c0 = ResultColumn::Text { offsets: no, bytes: nb };
            let c1 = ResultColumn::Text { offsets: ao, bytes: ab };
            let mut cols: Vec<ResultColumn> = Vec::new();
            cols.push(c0);
            cols.push(c1);
            let rc2 = ResultColumns { rows: n, columns: cols };
            proof {
                assert(rc2.columns@ =~= seq![c0, c1]);
                assert forall|k: int| 0 <= k < p.len() implies #[trigger] p[k] == seq![Val::Text(names[k]), Val::Text(addrs[k])] by {
                    assert(srt[k] < n);
                    assert(p[k] == out[srt[k] as int]);
                }
                lemma_output_done(rc2, c0, c1, p, names, addrs);
                assert(idx.map_values(f) =~= out);
                crate::link::query::lemma_map_multiset(srt, idx, f);
                assert forall|a: int, c: int| 0 <= a < c < p.len() implies keys_cmp(q_keys(), #[trigger] p[a], #[trigger] p[c]) <= 0 by {
                    assert(nle(b0v, o0v, srt[a] as int, srt[c] as int));
                    lemma_keys_cmp_text(p[a], p[c], nm(b0v, o0v, srt[a] as int), nm(b0v, o0v, srt[c] as int));
                }
            }
            Ok((rc2, Ghost(p)))
        },
        _ => {
            proof { assert(false); }
            Err(ResultColumns { rows: n, columns: Vec::new() })
        },
    }
}

} // verus!
