//! From the general path's group counts to the statement's groups (`sem_result`).
//!
//! With complete dictionaries (`no_miss`: every part row of a listed size has its brand and type among the keys),
//! the group id of a qualifying part row stands for its group key (`lemma_gid_row`, `grow` is injective). The
//! distinct non-excluded supplier ids of the partsupp rows that join a qualifying part of group id `g`
//! correspond one to one (`sid_of`) to the distinct supplier keys of group `grow(g)` (`lemma_group_count`); every
//! group of the statement is some `grow(g)` (`lemma_every_group`); and the output rows of the present group ids are
//! the statement's output rows (`lemma_fast_rows`).
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::limits::int8_max;
use crate::spec::ast::Literal;
use crate::gendb_entry::stores::StoresView;
use crate::agent::model::*;
use crate::agent::sem_sub::excluded;
use crate::agent::sem_row::*;
use crate::agent::sem_result::*;
use crate::agent::parts::*;
use crate::agent::join::*;
use crate::agent::output::*;
use crate::agent::common::bitset::*;
use crate::agent::common::ranks::{distinct_texts, distinct_ints};
use crate::agent::gids::codes_inc;

verus! {

/// No part row of a listed size misses a dictionary.
pub open spec fn no_miss(kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, sv: StoresView, ps: Seq<Literal>) -> bool {
    forall|a: int| 0 <= a < part_n(sv) ==> !#[trigger] missed(kb, kt, sv, ps, a)
}

/// The facts shared by the lemmas below.
pub open spec fn fast_ok(sv: StoresView, ps: Seq<Literal>, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>) -> bool {
    &&& stores_wf(sv) && keys_ok(sv) && ps.len() == 10
    &&& distinct_texts(kb) && distinct_texts(kt) && sizes_ok(szl, ps)
    &&& kb.len() >= 1 && kt.len() >= 1
    &&& no_miss(kb, kt, sv, ps)
}

/// Supplier ids: each id belongs to one supplier key, and its bit says whether that key is excluded.
pub open spec fn ids_ok(si: SuppIds, eb: Seq<u64>, sv: StoresView) -> bool {
    &&& forall|k1: i64, k2: i64, d: int| #[trigger] sid_of(si, k1, d) && #[trigger] sid_of(si, k2, d)
        && is_supplier(sv, k1 as int) && is_supplier(sv, k2 as int) ==> k1 == k2
    &&& forall|k: i64, d: int| #[trigger] sid_of(si, k, d) && is_supplier(sv, k as int)
        ==> 0 <= d && in_bits(eb, d) && (bit_at(eb, d) <==> excluded(sv, k as int))
}

/// A qualifying part row's group id is in range and stands for its key.
pub proof fn lemma_gid_row(sv: StoresView, ps: Seq<Literal>, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, a: int)
    requires fast_ok(sv, ps, kb, kt, szl), 0 <= a < part_n(sv), part_ok(sv, ps, a),
    ensures
        0 <= gid_of(kb, kt, szl, sv, a) < kb.len() * kt.len() * szl.len(),
        grow(kb, kt, szl, gid_of(kb, kt, szl, sv, a)) == krow(sv, a),
{
    assert(!missed(kb, kt, sv, ps, a));
    let (br, ty, sz) = (p_brand(sv, a), p_type(sv, a), p_sizes(sv)[a]);
    assert(kb.contains(br) && kt.contains(ty));
    assert(exists|j: int| 0 <= j < szl.len() && szl[j] == sz as int);
    let bi = key_index(kb, br);
    let ti = key_index(kt, ty);
    let si = size_index(szl, sz);
    assert(0 <= bi < kb.len() && kb[bi] == br);
    assert(0 <= ti < kt.len() && kt[ti] == ty);
    assert(0 <= si < szl.len() && szl[si] == sz);
    lemma_compose(bi, ti, si, kb.len() as int, kt.len() as int, szl.len() as int);
    let g = gid_of(kb, kt, szl, sv, a);
    assert(grow(kb, kt, szl, g) =~= krow(sv, a));
}

/// `grow` is injective on the group ids.
pub proof fn lemma_grow_injective(kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, g1: int, g2: int)
    requires distinct_texts(kb), distinct_texts(kt), distinct_ints(szl), kb.len() >= 1, kt.len() >= 1, szl.len() >= 1,
        0 <= g1 < kb.len() * kt.len() * szl.len(), 0 <= g2 < kb.len() * kt.len() * szl.len(),
        grow(kb, kt, szl, g1) == grow(kb, kt, szl, g2),
    ensures g1 == g2,
{
    let (nb, nt, ns) = (kb.len() as int, kt.len() as int, szl.len() as int);
    lemma_decode(g1, nb, nt, ns);
    lemma_decode(g2, nb, nt, ns);
    let (r1, r2) = (grow(kb, kt, szl, g1), grow(kb, kt, szl, g2));
    assert(r1[0] == r2[0] && r1[1] == r2[1] && r1[2] == r2[2]);
    let (b1, t1, s1) = (bi_of(g1, nt, ns), ti_of(g1, nt, ns), si_of(g1, ns));
    let (b2, t2, s2) = (bi_of(g2, nt, ns), ti_of(g2, nt, ns), si_of(g2, ns));
    assert(kb[b1] == kb[b2] && kt[t1] == kt[t2] && szl[s1] == szl[s2]);
    assert(b1 == b2 && t1 == t2 && s1 == s2);
}

/// Every group of the statement is `grow(g)` for a group id `g`.
pub proof fn lemma_every_group(sv: StoresView, ps: Seq<Literal>, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, k: Row)
    requires fast_ok(sv, ps, kb, kt, szl), is_group(sv, ps, k),
    ensures exists|g: int| 0 <= g < kb.len() * kt.len() * szl.len() && #[trigger] grow(kb, kt, szl, g) == k,
{
    let (c, a) = choose|c: int, a: int| 0 <= c < ps_n(sv) && 0 <= a < part_n(sv) && #[trigger] qual(sv, ps, c, a) && krow(sv, a) == k;
    lemma_gid_row(sv, ps, kb, kt, szl, a);
    let g = gid_of(kb, kt, szl, sv, a);
    assert(grow(kb, kt, szl, g) == k);
}


/// The distinct non-excluded ids of the rows that join group id `g` correspond to the distinct supplier keys of
/// group `grow(g)`; so their numbers agree, and the group exists exactly when the number is positive.
pub proof fn lemma_group_count(sv: StoresView, ps: Seq<Literal>, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>,
    gt: Seq<u64>, si: SuppIds, eb: Seq<u64>, g: int, vals: Set<int>)
    requires
        fast_ok(sv, ps, kb, kt, szl), ids_ok(si, eb, sv), sid_total(si, sv), sid_fn(si),
        codes_inc(gt), 0 <= g < gt.len(), forall|h: int| 0 <= h < gt.len() ==> (#[trigger] gt[h] as int) < kb.len() * kt.len() * szl.len(),
        forall|d: int| #[trigger] vals.contains(d) <==> exists|c: int| 0 <= c < ps_n(sv)
            && #[trigger] jq(kb, kt, szl, gt, sv, ps, c, g) && sid_of(si, ps_skeys(sv)[c], d),
        vals.finite(),
    ensures
        vals.filter(|d: int| !bit_at(eb, d)).len() == gcount(sv, ps, grow(kb, kt, szl, gt[g] as int)),
        is_group(sv, ps, grow(kb, kt, szl, gt[g] as int)) <==> vals.filter(|d: int| !bit_at(eb, d)).len() > 0,
{
    let sk = ps_skeys(sv);
    let k = grow(kb, kt, szl, gt[g] as int);
    let t = vals.filter(|d: int| !bit_at(eb, d));
    let gv = gvals(sv, ps, k);
    // The supplier key of an id of `t`: that of a row with that id.
    let f = |d: int| Val::Int(sk[row_of(si, sv, ps, kb, kt, szl, gt, g, d)] as int);
    assert forall|d: int| #[trigger] t.contains(d) implies exists|c: int| 0 <= c < ps_n(sv)
        && #[trigger] jq(kb, kt, szl, gt, sv, ps, c, g) && sid_of(si, sk[c], d) && f(d) == Val::Int(sk[c] as int) by {
        let c = row_of(si, sv, ps, kb, kt, szl, gt, g, d);
        assert(vals.contains(d));
    }
    assert forall|v: Val| #[trigger] gv.contains(v) <==> t.map(f).contains(v) by {
        lemma_vals_contains(sv, ps, k, v);
        if gv.contains(v) {
            let (c, a) = choose|c: int, a: int| 0 <= c < ps_n(sv) && 0 <= a < part_n(sv) && #[trigger] qual(sv, ps, c, a)
                && krow(sv, a) == k && v == Val::Int(sk[c] as int);
            lemma_gid_row(sv, ps, kb, kt, szl, a);
            lemma_grow_injective(kb, kt, szl, gid_of(kb, kt, szl, sv, a), gt[g] as int);
            assert(jq(kb, kt, szl, gt, sv, ps, c, g));
            assert(is_supplier(sv, sk[c] as int));
            let d = sid_choose(si, sk[c], sv);
            assert(vals.contains(d));
            assert(!bit_at(eb, d));
            assert(t.contains(d));
            let c2 = choose|c2: int| 0 <= c2 < ps_n(sv) && #[trigger] jq(kb, kt, szl, gt, sv, ps, c2, g) && sid_of(si, sk[c2], d)
                && f(d) == Val::Int(sk[c2] as int);
            assert(is_supplier(sv, sk[c2] as int));
            assert(sk[c2] == sk[c]);
            assert(f(d) == v);
        }
        if t.map(f).contains(v) {
            let d = choose|d: int| t.contains(d) && f(d) == v;
            let c = choose|c: int| 0 <= c < ps_n(sv) && #[trigger] jq(kb, kt, szl, gt, sv, ps, c, g) && sid_of(si, sk[c], d)
                && f(d) == Val::Int(sk[c] as int);
            let a = choose|a: int| 0 <= a < part_n(sv) && #[trigger] p_keys(sv)[a] == ps_pkeys(sv)[c] && part_ok(sv, ps, a)
                && 0 <= g < gt.len() && gt[g] as int == gid_of(kb, kt, szl, sv, a);
            assert(is_supplier(sv, sk[c] as int));
            assert(!excluded(sv, sk[c] as int));
            assert(qual(sv, ps, c, a));
            lemma_gid_row(sv, ps, kb, kt, szl, a);
            assert(in_vals(sv, ps, k, v));
        }
    }
    assert(gv =~= t.map(f));
    assert forall|d1: int, d2: int| t.contains(d1) && t.contains(d2) && f(d1) == f(d2) implies d1 == d2 by {
        let c1 = choose|c: int| 0 <= c < ps_n(sv) && #[trigger] jq(kb, kt, szl, gt, sv, ps, c, g) && sid_of(si, sk[c], d1)
            && f(d1) == Val::Int(sk[c] as int);
        let c2 = choose|c: int| 0 <= c < ps_n(sv) && #[trigger] jq(kb, kt, szl, gt, sv, ps, c, g) && sid_of(si, sk[c], d2)
            && f(d2) == Val::Int(sk[c] as int);
        assert(sk[c1] == sk[c2]);
        lemma_sid_fn(si, sk[c1], d1, d2, sv);
    }
    vstd::set_lib::lemma_map_size(t, t.map(f), f);
    if is_group(sv, ps, k) {
        let (c, a) = choose|c: int, a: int| 0 <= c < ps_n(sv) && 0 <= a < part_n(sv) && #[trigger] qual(sv, ps, c, a) && krow(sv, a) == k;
        lemma_vals_contains(sv, ps, k, Val::Int(sk[c] as int));
        assert(gv.contains(Val::Int(sk[c] as int)));
        if gv.len() == 0 { assert(gv =~= Set::empty()); }
    }
    if t.len() > 0 {
        if !exists|v: Val| gv.contains(v) { assert(gv =~= Set::empty()); }
        let v = choose|v: Val| gv.contains(v);
        lemma_vals_contains(sv, ps, k, v);
    }
}

/// A partsupp row of group id `g` with supplier id `d`.
pub open spec fn row_of(si: SuppIds, sv: StoresView, ps: Seq<Literal>, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>,
    gt: Seq<u64>, g: int, d: int) -> int {
    choose|c: int| 0 <= c < ps_n(sv) && #[trigger] jq(kb, kt, szl, gt, sv, ps, c, g) && sid_of(si, ps_skeys(sv)[c], d)
}

/// An id of a supplier key.
pub proof fn sid_choose(si: SuppIds, k: i64, sv: StoresView) -> (d: int)
    requires sid_total(si, sv), is_supplier(sv, k as int),
    ensures sid_of(si, k, d),
{
    choose|d: int| sid_of(si, k, d)
}

/// Every supplier key has an id.
pub open spec fn sid_total(si: SuppIds, sv: StoresView) -> bool {
    forall|k: i64| #[trigger] is_supplier(sv, k as int) ==> exists|d: int| sid_of(si, k, d)
}

/// A supplier key has one id.
pub proof fn lemma_sid_fn(si: SuppIds, k: i64, d1: int, d2: int, sv: StoresView)
    requires sid_fn(si), sid_of(si, k, d1), sid_of(si, k, d2),
    ensures d1 == d2,
{
}

/// Ids are functions of the keys.
pub open spec fn sid_fn(si: SuppIds) -> bool {
    forall|k: i64, d1: int, d2: int| #[trigger] sid_of(si, k, d1) && #[trigger] sid_of(si, k, d2) ==> d1 == d2
}

/// Every qualifying part row's full code is that of some group id.
pub open spec fn gt_covers(sv: StoresView, ps: Seq<Literal>, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, gt: Seq<u64>) -> bool {
    forall|a: int| 0 <= a < part_n(sv) && #[trigger] part_ok(sv, ps, a)
        ==> exists|g: int| 0 <= g < gt.len() && gt[g] as int == gid_of(kb, kt, szl, sv, a)
}

/// The counts of all group ids: present ids are the statement's groups, the output rows are its output rows, and
/// every count fits.
pub proof fn lemma_fast_rows(sv: StoresView, ps: Seq<Literal>, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>,
    gt: Seq<u64>, cnt: Seq<u64>, out: Seq<Row>)
    requires
        fast_ok(sv, ps, kb, kt, szl), tables_ok(kb, kt, szl, gt, cnt), gt_covers(sv, ps, kb, kt, szl, gt),
        forall|g: int| 0 <= g < cnt.len() ==> #[trigger] cnt[g] == gcount(sv, ps, grow(kb, kt, szl, gt[g] as int))
            && (is_group(sv, ps, grow(kb, kt, szl, gt[g] as int)) <==> cnt[g] > 0),
        forall|row: Row| #[trigger] out.contains(row) <==> exists|g: int| #[trigger] present(cnt, g)
            && row == orow(kb, kt, szl, gt, cnt, g),
    ensures
        counts_fit(sv, ps),
        forall|r: Row| #[trigger] out.contains(r) <==> exists|k: Row| #[trigger] is_group(sv, ps, k) && r == out_row(sv, ps, k),
{
    assert forall|k: Row| #[trigger] is_group(sv, ps, k) implies exists|g: int| 0 <= g < cnt.len()
        && #[trigger] grow(kb, kt, szl, gt[g] as int) == k by {
        let (c, a) = choose|c: int, a: int| 0 <= c < ps_n(sv) && 0 <= a < part_n(sv) && #[trigger] qual(sv, ps, c, a) && krow(sv, a) == k;
        lemma_gid_row(sv, ps, kb, kt, szl, a);
        let g = choose|g: int| 0 <= g < gt.len() && gt[g] as int == gid_of(kb, kt, szl, sv, a);
        assert(grow(kb, kt, szl, gt[g] as int) == k);
    }
    assert forall|k: Row| #[trigger] is_group(sv, ps, k) implies gcount(sv, ps, k) <= int8_max() by {
        let g = choose|g: int| 0 <= g < cnt.len() && #[trigger] grow(kb, kt, szl, gt[g] as int) == k;
        assert(cnt[g] == gcount(sv, ps, k));
    }
    assert forall|r: Row| #[trigger] out.contains(r) <==> exists|k: Row| #[trigger] is_group(sv, ps, k) && r == out_row(sv, ps, k) by {
        if out.contains(r) {
            let g = choose|g: int| #[trigger] present(cnt, g) && r == orow(kb, kt, szl, gt, cnt, g);
            let k = grow(kb, kt, szl, gt[g] as int);
            assert(cnt[g] == gcount(sv, ps, k));
            assert(is_group(sv, ps, k));
            assert(r == out_row(sv, ps, k));
        }
        if exists|k: Row| #[trigger] is_group(sv, ps, k) && r == out_row(sv, ps, k) {
            let k = choose|k: Row| #[trigger] is_group(sv, ps, k) && r == out_row(sv, ps, k);
            let g = choose|g: int| 0 <= g < cnt.len() && #[trigger] grow(kb, kt, szl, gt[g] as int) == k;
            assert(cnt[g] == gcount(sv, ps, k));
            assert(present(cnt, g));
            assert(r == orow(kb, kt, szl, gt, cnt, g));
        }
    }
}

} // verus!
