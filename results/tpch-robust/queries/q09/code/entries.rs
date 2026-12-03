//! The output groups as a list of entries (`elist_ok`: exactly the non-empty (group, year) pairs, each with its
//! amount sum, every group's absolute amount within `i128`), as the scans give them (`scan2::gtable_entries`,
//! `sparse::stab_entries`) or the general path, and the output (`output_cols`, else `output_rows`): the entries
//! sorted by name, then year descending (`answer::entry_lt`, a strict
//! total order on the entries: groups have distinct names), as the statement's rows (`answer::answer_ok`).
//! `sort_entries` keeps an order that holds already, else merge-sorts and checks the order; only if that check
//! fails it sorts by insertion (quadratic in the entries).
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::ast::Literal;
use crate::spec::text::lex_cmp;
use crate::gendb_entry::stores::StoresView;
use crate::exec::value::EVal;
use crate::exec::text::lex_cmp_exec;
use crate::link::query::view_rows;
use crate::link::expr::i128_max;
use crate::bridge::order::{lemma_lex_cmp_antisym, lemma_lex_cmp_trans};
use crate::bridge::equality::lemma_lex_cmp_zero;
use crate::agent::tables::*;
use crate::agent::lines::*;
use crate::agent::answer::*;
use crate::agent::columns::*;
use crate::agent::nations::*;
use crate::agent::partmatch::copy_range;
use crate::gendb_entry::results::*;
use crate::agent::sorting::*;

verus! {

/// One output group: nation group `a`, year `y`, amount sum `sum`.
#[derive(Clone, Copy)]
pub struct Entry {
    pub a: usize,
    pub y: i64,
    pub sum: i128,
}

pub open spec fn ekey(e: Entry) -> (int, int) { (e.a as int, e.y as int) }

/// The entries are exactly the non-empty (group, year) pairs of the rows `0..n`, with their sums; every group's
/// absolute amount fits `i128`.
pub open spec fn elist_ok(es: Seq<Entry>, sv: StoresView, ps: Seq<Literal>, n: int) -> bool {
    &&& forall|i: int| 0 <= i < es.len() ==> 0 <= (#[trigger] es[i]).a < n_n(sv) && nrep(sv, es[i].a as int) == es[i].a
        && tsum(sv, ps, es[i].a as int, es[i].y as int, 0, 0, n) > 0
        && es[i].sum as int == tsum(sv, ps, es[i].a as int, es[i].y as int, 1, 0, n)
    &&& forall|i: int, j: int| 0 <= i < es.len() && 0 <= j < es.len() && i != j ==> ekey(#[trigger] es[i]) != ekey(#[trigger] es[j])
    &&& forall|a: int, y: int| 0 <= a < n_n(sv) && nrep(sv, a) == a && #[trigger] tsum(sv, ps, a, y, 0, 0, n) > 0
        ==> exists|i: int| 0 <= i < es.len() && ekey(es[i]) == (a, y)
    &&& forall|a: int, y: int| #[trigger] tsum(sv, ps, a, y, 2, 0, n) <= i128_max()
}

/// A non-empty (group, year) pair has a qualifying row; its group is a group's first row.
pub proof fn lemma_tsum_witness(sv: StoresView, ps: Seq<Literal>, a: int, y: int, lo: int, hi: int) -> (l: int)
    requires tsum(sv, ps, a, y, 0, lo, hi) > 0,
    ensures lo <= l < hi, line_qual(sv, ps, l), grp(sv, l) == a, yr(sv, l) == y,
        0 <= a < n_n(sv), nrep(sv, a) == a,
    decreases hi - lo,
{
    if tsum(sv, ps, a, y, 0, lo, hi - 1) > 0 {
        lemma_tsum_witness(sv, ps, a, y, lo, hi - 1)
    } else {
        let l = hi - 1;
        assert(tterm(sv, ps, a, y, 0, l) > 0);
        lemma_line_key_grp(sv, ps, l);
        l
    }
}


// ------------------------------------------------------------------------------------------------ the order

/// `entry_lt` is irreflexive, transitive and total on distinct group/year pairs whose groups are first rows.
pub proof fn lemma_entry_order(sv: StoresView, e: (int, int), f: (int, int), g: (int, int))
    requires 0 <= e.0 && nrep(sv, e.0) == e.0, 0 <= f.0 && nrep(sv, f.0) == f.0, 0 <= g.0 && nrep(sv, g.0) == g.0,
    ensures
        !entry_lt(sv, e, e),
        e != f ==> entry_lt(sv, e, f) || entry_lt(sv, f, e),
        entry_lt(sv, e, f) && entry_lt(sv, f, g) ==> entry_lt(sv, e, g),
        entry_lt(sv, e, f) ==> !entry_lt(sv, f, e),
{
    let (ne, nf, ng) = (nname(sv, e.0), nname(sv, f.0), nname(sv, g.0));
    lemma_lex_cmp_zero(ne, ne);
    lemma_lex_cmp_zero(ne, nf);
    lemma_lex_cmp_zero(nf, ng);
    lemma_lex_cmp_zero(ne, ng);
    lemma_lex_cmp_antisym(ne, nf);
    lemma_lex_cmp_antisym(nf, ng);
    lemma_lex_cmp_antisym(ne, ng);
    lemma_nrep_eq(sv, e.0, f.0);
    lemma_nrep_eq(sv, f.0, g.0);
    lemma_nrep_eq(sv, e.0, g.0);
    if entry_lt(sv, e, f) && entry_lt(sv, f, g) {
        if lex_cmp(ne, nf) < 0 && lex_cmp(nf, ng) < 0 {
            lemma_lex_cmp_trans(ne, nf, ng);
        }
    }
}

/// `entry_lt` of two entries, executably.
pub fn entry_lt_exec(names: &Vec<Vec<u8>>, e: Entry, f: Entry, Ghost(sv): Ghost<StoresView>) -> (r: bool)
    requires e.a < names@.len(), f.a < names@.len(),
        forall|a: int| 0 <= a < names@.len() ==> (#[trigger] names@[a])@ == nname(sv, a),
    ensures r == entry_lt(sv, ekey(e), ekey(f)),
{
    let cmp = lex_cmp_exec(&names[e.a], &names[f.a]);
    cmp < 0 || (e.a == f.a && e.y > f.y)
}

/// `entry_lt` of two entries, on the stored names.
pub fn entry_lt_cols(c: &Cols, e: Entry, f: Entry, Ghost(sv): Ghost<StoresView>) -> (r: bool)
    requires cols_ok(*c, sv), e.a < c.nn, f.a < c.nn,
    ensures r == entry_lt(sv, ekey(e), ekey(f)),
{
    if e.a == f.a {
        proof { lemma_lex_cmp_zero(nname(sv, e.a as int), nname(sv, e.a as int)); }
        return e.y > f.y;
    }
    let (s1, e1) = nation_name(c, e.a, Ghost(sv));
    let (s2, e2) = nation_name(c, f.a, Ghost(sv));
    lex_cmp_range(c.nbytes, s1, e1, s2, e2) < 0
}

/// Appends bytes `s..e` of `src` as the next value of a text column.
pub fn push_range(offs: &mut Vec<usize>, bytes: &mut Vec<u8>, src: &[u8], s: usize, e: usize)
    requires
        old(offs)@.len() >= 1, old(offs)@.last() == old(bytes)@.len(), s <= e <= src@.len(),
        old(bytes)@.len() + (e - s) <= usize::MAX,
    ensures
        final(bytes)@ == old(bytes)@ + src@.subrange(s as int, e as int),
        final(offs)@ == old(offs)@.push(final(bytes)@.len() as usize),
{
    let mut j: usize = s;
    while j < e
        invariant
            s <= j <= e, e <= src@.len(), old(bytes)@.len() + (e - s) <= usize::MAX,
            bytes@ == old(bytes)@ + src@.subrange(s as int, j as int),
        decreases e - j,
    {
        bytes.push(src[j]);
        j = j + 1;
        proof { assert(bytes@ =~= old(bytes)@ + src@.subrange(s as int, j as int)); }
    }
    offs.push(bytes.len());
}

/// The names of the nation rows.
pub fn nation_names(c: &Cols, Ghost(sv): Ghost<StoresView>) -> (names: Vec<Vec<u8>>)
    requires cols_ok(*c, sv),
    ensures names@.len() == c.nn, forall|a: int| 0 <= a < c.nn ==> (#[trigger] names@[a])@ == nname(sv, a),
{
    let mut names: Vec<Vec<u8>> = Vec::new();
    let mut a: usize = 0;
    while a < c.nn
        invariant a <= c.nn, cols_ok(*c, sv), names@.len() == a, forall|x: int| 0 <= x < a ==> (#[trigger] names@[x])@ == nname(sv, x),
        decreases c.nn - a,
    {
        let s = c.noffs[a];
        let e = c.noffs[a + 1];
        assert(0 <= s <= e <= c.nbytes@.len());
        names.push(copy_range(c.nbytes, s as usize, e as usize));
        a = a + 1;
    }
    names
}

/// Adjacent entries in order: every pair in order.
proof fn lemma_sorted_chain(es: Seq<Entry>, sv: StoresView, ps: Seq<Literal>, n: int, p: int, q: int)
    requires
        elist_ok(es, sv, ps, n), 0 <= p < q < es.len(),
        forall|x: int| 0 < x < es.len() ==> entry_lt(sv, ekey(#[trigger] es[x - 1]), ekey(es[x])),
    ensures entry_lt(sv, ekey(es[p]), ekey(es[q])),
    decreases q - p,
{
    assert(entry_lt(sv, ekey(es[q - 1]), ekey(es[q])));
    if q - 1 > p {
        lemma_sorted_chain(es, sv, ps, n, p, q - 1);
        lemma_entry_order(sv, ekey(es[p]), ekey(es[q - 1]), ekey(es[q]));
    }
}

/// Entries in order at adjacent positions of `ord` are in order at any two positions.
proof fn lemma_ord_chain(es: Seq<Entry>, ord: Seq<usize>, sv: StoresView, ps: Seq<Literal>, n: int, p: int, q: int)
    requires
        elist_ok(es, sv, ps, n), 0 <= p < q < ord.len(),
        forall|x: int| 0 <= x < ord.len() ==> (#[trigger] ord[x]) < es.len(),
        forall|x: int| 0 < x < ord.len() ==> entry_lt(sv, ekey(es[#[trigger] ord[x - 1] as int]), ekey(es[ord[x] as int])),
    ensures entry_lt(sv, ekey(es[ord[p] as int]), ekey(es[ord[q] as int])),
    decreases q - p,
{
    assert(entry_lt(sv, ekey(es[ord[q - 1] as int]), ekey(es[ord[q] as int])));
    if q - 1 > p {
        lemma_ord_chain(es, ord, sv, ps, n, p, q - 1);
        let (ep, em, eq) = (es[ord[p] as int], es[ord[q - 1] as int], es[ord[q] as int]);
        assert(nrep(sv, ep.a as int) == ep.a && nrep(sv, em.a as int) == em.a && nrep(sv, eq.a as int) == eq.a);
        lemma_entry_order(sv, ekey(ep), ekey(em), ekey(eq));
    }
}

/// The indices of the entries sorted by `entry_lt`: the identity when they are in order already, else a merge sort
/// whose order is checked on the entries.
fn sort_entries(es: &Vec<Entry>, c: &Cols, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>, Ghost(n): Ghost<int>)
    -> (order: Vec<usize>)
    requires
        elist_ok(es@, sv, ps, n), cols_ok(*c, sv),
    ensures
        order@.len() == es@.len(),
        forall|p: int| 0 <= p < order@.len() ==> (#[trigger] order@[p]) < es@.len(),
        forall|x: int| 0 <= x < es@.len() ==> #[trigger] order@.contains(x as usize),
        forall|p: int, q: int| 0 <= p < q < order@.len() ==> entry_lt(sv, ekey(es@[#[trigger] order@[p] as int]), ekey(es@[#[trigger] order@[q] as int])),
{
    // entries already in order (the dense scan emits its groups by name, years descending): the identity order
    let n_es = es.len();
    let mut sorted = true;
    let mut i: usize = 1;
    while i < n_es && sorted
        invariant
            1 <= i, n_es == es@.len(), elist_ok(es@, sv, ps, n), cols_ok(*c, sv),
            sorted ==> forall|p: int| 0 < p < i && p < n_es ==> entry_lt(sv, ekey(#[trigger] es@[p - 1]), ekey(es@[p])),
        decreases n_es - i + (if sorted { 1int } else { 0int }),
    {
        if !entry_lt_cols(c, es[i - 1], es[i], Ghost(sv)) {
            sorted = false;
        } else {
            i = i + 1;
        }
    }
    if sorted {
        let mut order: Vec<usize> = Vec::new();
        let mut q: usize = 0;
        while q < n_es
            invariant q <= n_es, n_es == es@.len(), order@.len() == q, forall|x: int| 0 <= x < q ==> #[trigger] order@[x] == x as usize,
            decreases n_es - q,
        {
            order.push(q);
            q = q + 1;
        }
        proof {
            assert forall|x: int| 0 <= x < es@.len() implies #[trigger] order@.contains(x as usize) by { assert(order@[x] == x as usize); }
            assert forall|p: int, q2: int| 0 <= p < q2 < order@.len() implies
                entry_lt(sv, ekey(es@[#[trigger] order@[p] as int]), ekey(es@[#[trigger] order@[q2] as int])) by {
                lemma_sorted_chain(es@, sv, ps, n, p, q2);
            }
        }
        return order;
    }
    // a merge sort, its order checked on the entries
    let k = ByEntry { k: name_keys(c.noffs, c.nbytes, c.nn), es };
    let ord = msort(&k, n_es);
    if is_perm(&ord, n_es) {
        let mut ok = true;
        let mut i: usize = 1;
        while i < n_es && ok
            invariant
                1 <= i, n_es == es@.len(), elist_ok(es@, sv, ps, n), cols_ok(*c, sv), perm_of(ord@, n_es as int),
                ok ==> forall|x: int| 0 < x < i && x < n_es ==> entry_lt(sv, ekey(es@[#[trigger] ord@[x - 1] as int]), ekey(es@[ord@[x] as int])),
            decreases n_es - i + (if ok { 1int } else { 0int }),
        {
            if !entry_lt_cols(c, es[ord[i - 1]], es[ord[i]], Ghost(sv)) {
                ok = false;
            } else {
                i = i + 1;
            }
        }
        if ok {
            proof {
                assert forall|x: int| 0 <= x < es@.len() implies #[trigger] ord@.contains(x as usize) by {
                    assert(holds(ord@, n_es as int, x));
                    let j = choose|j: int| 0 <= j < n_es && #[trigger] ord@[j] == x;
                }
                assert forall|p: int, q: int| 0 <= p < q < ord@.len() implies
                    entry_lt(sv, ekey(es@[#[trigger] ord@[p] as int]), ekey(es@[#[trigger] ord@[q] as int])) by {
                    lemma_ord_chain(es@, ord@, sv, ps, n, p, q);
                }
            }
            return ord;
        }
    }
    // insertion sort (only when the merge sort's order does not check out, which a correct sort never gives)
    let mut order: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < es.len()
        invariant
            i <= es@.len(), elist_ok(es@, sv, ps, n), cols_ok(*c, sv),
            order@.len() == i,
            forall|p: int| 0 <= p < order@.len() ==> (#[trigger] order@[p]) < i,
            forall|x: int| 0 <= x < i ==> #[trigger] order@.contains(x as usize),
            forall|p: int, q: int| 0 <= p < q < order@.len() ==> entry_lt(sv, ekey(es@[#[trigger] order@[p] as int]), ekey(es@[#[trigger] order@[q] as int])),
        decreases es@.len() - i,
    {
        let ei = es[i];
        let mut p: usize = 0;
        while p < order.len() && entry_lt_cols(c, es[order[p]], ei, Ghost(sv))
            invariant
                p <= order@.len(), i < es@.len(), ei == es@[i as int], elist_ok(es@, sv, ps, n), cols_ok(*c, sv),
                forall|q: int| 0 <= q < order@.len() ==> (#[trigger] order@[q]) < i,
                forall|q: int| 0 <= q < p ==> entry_lt(sv, ekey(es@[#[trigger] order@[q] as int]), ekey(ei)),
            decreases order@.len() - p,
        {
            p = p + 1;
        }
        let ghost before = order@;
        proof {
            let ki = ekey(ei);
            assert(0 <= ei.a && nrep(sv, ei.a as int) == ei.a);
            if p < before.len() {
                let kp = ekey(es@[before[p as int] as int]);
                assert(!entry_lt(sv, kp, ki));
                assert(before[p as int] != i);
                assert(kp != ki);
                lemma_entry_order(sv, ki, kp, kp);
                assert(entry_lt(sv, ki, kp));
                assert forall|q: int| p <= q < before.len() implies entry_lt(sv, ki, ekey(es@[#[trigger] before[q] as int])) by {
                    if q > p {
                        let kq = ekey(es@[before[q] as int]);
                        lemma_entry_order(sv, ki, kp, kq);
                    }
                }
            }
        }
        order.insert(p, i);
        proof {
            let ki = ekey(ei);
            assert(order@ == before.insert(p as int, i));
            assert forall|q: int| 0 <= q < order@.len() implies (#[trigger] order@[q]) < i + 1 by {
                if q < p { assert(order@[q] == before[q]); } else if q > p { assert(order@[q] == before[q - 1]); }
            }
            assert forall|x: int| 0 <= x < i + 1 implies #[trigger] order@.contains(x as usize) by {
                if x == i {
                    assert(order@[p as int] == i);
                } else {
                    assert(before.contains(x as usize));
                    let q = choose|q: int| 0 <= q < before.len() && before[q] == x as usize;
                    if q < p { assert(order@[q] == before[q]); } else { assert(order@[q + 1] == before[q]); }
                }
            }
            assert forall|q1: int, q2: int| 0 <= q1 < q2 < order@.len() implies
                entry_lt(sv, ekey(es@[#[trigger] order@[q1] as int]), ekey(es@[#[trigger] order@[q2] as int])) by {
                if q2 < p {
                    assert(order@[q1] == before[q1] && order@[q2] == before[q2]);
                } else if q2 == p {
                    assert(order@[q1] == before[q1] && order@[q2] == i);
                } else if q1 == p {
                    assert(order@[q1] == i && order@[q2] == before[q2 - 1]);
                } else if q1 < p {
                    assert(order@[q1] == before[q1] && order@[q2] == before[q2 - 1]);
                } else {
                    assert(order@[q1] == before[q1 - 1] && order@[q2] == before[q2 - 1]);
                }
            }
        }
        i = i + 1;
    }
    order
}

// ------------------------------------------------------------------------------------------------ the rows

/// The output rows of the entries, sorted by name then year descending, and their (group, year) list.
pub fn output_rows(c: &Cols, es: &Vec<Entry>, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (r: (Vec<Vec<EVal>>, Ghost<Seq<(int, int)>>))
    requires cols_ok(*c, sv), elist_ok(es@, sv, ps, n_l(sv)),
    ensures answer_ok(sv, ps, r.1@, n_l(sv)), view_rows(r.0@) == answer_rows(sv, ps, r.1@),
{
    let ghost n = n_l(sv);
    let names = nation_names(c, Ghost(sv));
    let order = sort_entries(es, c, Ghost(sv), Ghost(ps), Ghost(n));
    let ghost ent = order@.map_values(|x: usize| ekey(es@[x as int]));
    let mut rows: Vec<Vec<EVal>> = Vec::new();
    let mut p: usize = 0;
    while p < order.len()
        invariant
            p <= order@.len(), order@.len() == es@.len(), elist_ok(es@, sv, ps, n), names@.len() == n_n(sv),
            forall|a: int| 0 <= a < names@.len() ==> (#[trigger] names@[a])@ == nname(sv, a),
            forall|q: int| 0 <= q < order@.len() ==> (#[trigger] order@[q]) < es@.len(),
            ent == order@.map_values(|x: usize| ekey(es@[x as int])), n == n_l(sv),
            view_rows(rows@) == answer_rows(sv, ps, ent.subrange(0, p as int)),
        decreases order@.len() - p,
    {
        let e = es[order[p]];
        let name = copy_range(&names[e.a], 0, names[e.a].len());
        let mut row: Vec<EVal> = Vec::new();
        row.push(EVal::Text(name));
        row.push(EVal::Num { coeff: e.y as i128, scale: 0 });
        row.push(EVal::Num { coeff: e.sum, scale: 4 });
        let ghost rows0 = rows@;
        rows.push(row);
        proof {
            assert(names@[e.a as int]@.subrange(0, names@[e.a as int]@.len() as int) =~= names@[e.a as int]@);
            let k = ent[p as int];
            assert(k == ekey(e));
            assert(crate::exec::value::view_row(row@) =~= entry_row(sv, ps, k));
            assert(ent.subrange(0, p + 1) =~= ent.subrange(0, p as int).push(k));
            assert(view_rows(rows@) =~= view_rows(rows0).push(crate::exec::value::view_row(row@)));
            assert(answer_rows(sv, ps, ent.subrange(0, p + 1)) =~= answer_rows(sv, ps, ent.subrange(0, p as int)).push(entry_row(sv, ps, k)));
        }
        p = p + 1;
    }
    proof {
        assert(ent.subrange(0, order@.len() as int) =~= ent);
        // the answer's conditions
        assert forall|i: int| 0 <= i < ent.len() implies 0 <= (#[trigger] ent[i]).0 < n_n(sv) && nrep(sv, ent[i].0) == ent[i].0
            && tsum(sv, ps, ent[i].0, ent[i].1, 0, 0, n) > 0 by {
            assert(ent[i] == ekey(es@[order@[i] as int]));
        }
        assert forall|a: int, y: int| 0 <= a < n_n(sv) && nrep(sv, a) == a && #[trigger] tsum(sv, ps, a, y, 0, 0, n) > 0
            implies ent.contains((a, y)) by {
            let i = choose|i: int| 0 <= i < es@.len() && ekey(es@[i]) == (a, y);
            assert(order@.contains(i as usize));
            let q = choose|q: int| 0 <= q < order@.len() && order@[q] == i as usize;
            assert(ent[q] == (a, y));
        }
        assert forall|i: int, j: int| 0 <= i < j < ent.len() implies entry_lt(sv, #[trigger] ent[i], #[trigger] ent[j]) by {
            assert(ent[i] == ekey(es@[order@[i] as int]) && ent[j] == ekey(es@[order@[j] as int]));
        }
    }
    (rows, Ghost(ent))
}

/// Row `i` of the columns under construction is `row`: name, year, amount.
pub open spec fn col_row(offs: Seq<usize>, bytes: Seq<u8>, ys: Seq<i128>, sums: Seq<i128>, i: int, row: Row) -> bool {
    &&& row.len() == 3
    &&& row[0] == Val::Text(bytes.subrange(offs[i] as int, offs[i + 1] as int))
    &&& row[1] == Val::Num { coeff: ys[i] as int, scale: 0 }
    &&& row[2] == Val::Num { coeff: sums[i] as int, scale: 4 }
}

/// The output as columns (name, year, amount; no allocation per row), in the order of `output_rows` (`None` when
/// the names would not fit the byte column).
pub fn output_cols(c: &Cols, es: &Vec<Entry>, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (r: Option<(ResultColumns, Ghost<Seq<(int, int)>>)>)
    requires cols_ok(*c, sv), elist_ok(es@, sv, ps, n_l(sv)),
    ensures r matches Some((rc, ent)) ==> answer_ok(sv, ps, ent@, n_l(sv)) && columns_wf(rc)
        && columns_view(rc) == answer_rows(sv, ps, ent@),
{
    let ghost n = n_l(sv);
    let order = sort_entries(es, c, Ghost(sv), Ghost(ps), Ghost(n));
    let ghost ent = order@.map_values(|x: usize| ekey(es@[x as int]));
    let (mut offs, mut bytes) = text_column();
    let mut ys: Vec<i128> = Vec::with_capacity(es.len());
    let mut sums: Vec<i128> = Vec::with_capacity(es.len());
    let mut p: usize = 0;
    while p < order.len()
        invariant
            p <= order@.len(), order@.len() == es@.len(), elist_ok(es@, sv, ps, n), cols_ok(*c, sv),
            forall|q: int| 0 <= q < order@.len() ==> (#[trigger] order@[q]) < es@.len(),
            ent == order@.map_values(|x: usize| ekey(es@[x as int])), n == n_l(sv),
            offs@.len() == p + 1, offs@[p as int] == bytes@.len(), ys@.len() == p, sums@.len() == p,
            forall|i: int| 0 <= i < p ==> #[trigger] offs@[i] <= offs@[i + 1] && offs@[i + 1] <= bytes@.len(),
            forall|i: int| 0 <= i < p ==> #[trigger] col_row(offs@, bytes@, ys@, sums@, i, entry_row(sv, ps, ent[i])),
        decreases order@.len() - p,
    {
        let e = es[order[p]];
        let (ns, ne) = nation_name(c, e.a, Ghost(sv));
        let bl = bytes.len();
        let nl = ne - ns;
        if bl >= usize::MAX / 2 || nl >= usize::MAX / 2 {
            return None;
        }
        let ghost o0 = offs@;
        let ghost b0 = bytes@;
        let ghost y0 = ys@;
        let ghost s0 = sums@;
        push_range(&mut offs, &mut bytes, c.nbytes, ns, ne);
        ys.push(e.y as i128);
        sums.push(e.sum);
        proof {
            let k = ent[p as int];
            assert(k == ekey(e));
            assert(bytes@.subrange(o0[p as int] as int, offs@[p + 1] as int) =~= nname(sv, e.a as int));
            assert forall|i: int| 0 <= i < p + 1 implies #[trigger] offs@[i] <= offs@[i + 1] && offs@[i + 1] <= bytes@.len() by {
                if i < p { assert(offs@[i] == o0[i] && offs@[i + 1] == o0[i + 1]); }
            }
            assert forall|i: int| 0 <= i < p + 1 implies #[trigger] col_row(offs@, bytes@, ys@, sums@, i, entry_row(sv, ps, ent[i])) by {
                if i < p {
                    assert(col_row(o0, b0, y0, s0, i, entry_row(sv, ps, ent[i])));
                    assert(offs@[i] == o0[i] && offs@[i + 1] == o0[i + 1] && ys@[i] == y0[i] && sums@[i] == s0[i]);
                    assert(bytes@.subrange(offs@[i] as int, offs@[i + 1] as int) =~= b0.subrange(o0[i] as int, o0[i + 1] as int));
                } else {
                    assert(entry_row(sv, ps, k)[0] == Val::Text(nname(sv, e.a as int)));
                }
            }
        }
        p = p + 1;
    }
    let rows = p;
    let mut cols: Vec<ResultColumn> = Vec::new();
    cols.push(ResultColumn::Text { offsets: offs, bytes });
    cols.push(ResultColumn::Num { coeffs: ys, scale: 0 });
    cols.push(ResultColumn::Num { coeffs: sums, scale: 4 });
    let rc = ResultColumns { rows, columns: cols };
    proof {
        assert(ent.len() == rows);
        assert(columns_wf(rc)) by {
            assert forall|k: int| 0 <= k < rc.columns@.len() implies column_wf(#[trigger] rc.columns@[k], rc.rows as nat) by {}
        }
        let out = answer_rows(sv, ps, ent);
        assert forall|i: int, k: int| 0 <= i < out.len() && 0 <= k < rc.columns@.len() implies
            #[trigger] out[i][k] == column_value(rc.columns@[k], i) by {
            assert(col_row(offs@, bytes@, ys@, sums@, i, entry_row(sv, ps, ent[i])));
        }
        lemma_columns_view_eq(rc, out);
        // the answer's conditions
        assert forall|i: int| 0 <= i < ent.len() implies 0 <= (#[trigger] ent[i]).0 < n_n(sv) && nrep(sv, ent[i].0) == ent[i].0
            && tsum(sv, ps, ent[i].0, ent[i].1, 0, 0, n) > 0 by {
            assert(ent[i] == ekey(es@[order@[i] as int]));
        }
        assert forall|a: int, y: int| 0 <= a < n_n(sv) && nrep(sv, a) == a && #[trigger] tsum(sv, ps, a, y, 0, 0, n) > 0
            implies ent.contains((a, y)) by {
            let i = choose|i: int| 0 <= i < es@.len() && ekey(es@[i]) == (a, y);
            assert(order@.contains(i as usize));
            let q = choose|q: int| 0 <= q < order@.len() && order@[q] == i as usize;
            assert(ent[q] == (a, y));
        }
        assert forall|i: int, j: int| 0 <= i < j < ent.len() implies entry_lt(sv, #[trigger] ent[i], #[trigger] ent[j]) by {
            assert(ent[i] == ekey(es@[order@[i] as int]) && ent[j] == ekey(es@[order@[j] as int]));
        }
    }
    Some((rc, Ghost(ent)))
}

} // verus!
