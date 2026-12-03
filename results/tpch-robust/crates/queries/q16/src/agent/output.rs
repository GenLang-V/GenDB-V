//! The result rows from the group counts. Group id `g` stands for the full code `x = gt[g]` (`gids`): the brand key
//! `kb[x / (nt * ns)]`, the type key `kt[(x / ns) % nt]` and the size `szl[x % ns]` (`grow`), with the keys and
//! sizes in increasing order; its output row is that key and the count `cnt[g]` (`orow`), for every group with a
//! non-zero count (`present`).
//!
//! Order: each present group gets the sort key `(2^32 - 1 - count) << 32 | g`. Full codes increase with the group
//! id and compare as the keys do, so ascending sort keys are the ORDER BY order (`supplier_cnt DESC, p_brand,
//! p_type, p_size`, `lemma_key_order`), and the low half of a sort key is its group. The rows are written as columns
//! (`Answer::Columns`); the key texts come from the dictionaries through the order tables `bord`, `tord`.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::numeric::sign;
use crate::spec::text::lex_cmp;
use crate::spec::order::*;
use crate::gendb_entry::results::{ResultColumns, ResultColumn, columns_wf, columns_view, column_value, text_column, push_text};
use crate::agent::sem_ast::order_keys;
use crate::agent::common::multi_dict::KeyList;
use crate::agent::common::ranks::*;
use crate::agent::gids::{texts_inc, ints_inc, codes_inc};
use crate::agent::common::sort_u64::{asc, sort_u64};
use crate::agent::common::merge_runs::merge_runs_par;
use crate::agent::common::split::*;
use crate::agent::dicts::copy_i64;
use crate::gendb_entry::parallel::{Dispatch, fork_join, WorkerTask, MAX_WORKERS};
use std::sync::Arc;
use vstd::multiset::Multiset;
use crate::bridge::equality::lemma_lex_cmp_zero;
use crate::bridge::order::lemma_lex_cmp_antisym;

verus! {

/// The parts of a group id (mixed radix `nbr, nt, ns`).
pub open spec fn bi_of(g: int, nt: int, ns: int) -> int { g / (nt * ns) }
pub open spec fn ti_of(g: int, nt: int, ns: int) -> int { (g / ns) % nt }
pub open spec fn si_of(g: int, ns: int) -> int { g % ns }

/// The group key of full code `g`.
pub open spec fn grow(kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, g: int) -> Row {
    let (nt, ns) = (kt.len() as int, szl.len() as int);
    seq![Val::Text(kb[bi_of(g, nt, ns)]), Val::Text(kt[ti_of(g, nt, ns)]), Val::Int(szl[si_of(g, ns)] as int)]
}

/// The output row of group id `g`: the group key of its full code `gt[g]`, and its count.
pub open spec fn orow(kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, gt: Seq<u64>, cnt: Seq<u64>, g: int) -> Row {
    grow(kb, kt, szl, gt[g] as int) + seq![Val::Int(cnt[g] as int)]
}

/// Group `g` has a non-zero count.
pub open spec fn present(cnt: Seq<u64>, g: int) -> bool {
    0 <= g < cnt.len() && cnt[g] > 0
}

/// The tables are consistent: keys and sizes in increasing order, increasing full codes below `nb * nt * ns`, one
/// count per group id, counts below `2^32 - 1`.
pub open spec fn tables_ok(kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, gt: Seq<u64>, cnt: Seq<u64>) -> bool {
    &&& texts_inc(kb) && texts_inc(kt) && ints_inc(szl)
    &&& 1 <= kb.len() < 0x1_0000_0000 && 1 <= kt.len() < 0x2000_0000 && 1 <= szl.len() <= 8
    &&& codes_inc(gt) && cnt.len() == gt.len() && cnt.len() <= 0x8000_0000
    &&& forall|g: int| 0 <= g < gt.len() ==> (#[trigger] gt[g] as int) < kb.len() * kt.len() * szl.len()
    &&& forall|g: int| 0 <= g < cnt.len() ==> #[trigger] cnt[g] < 0xFFFF_FFFF
}

/// The ordered keys are those of the dictionaries at the positions `bord`, `tord`.
pub open spec fn views_ok(bd: KeyList, td: KeyList, bord: Seq<usize>, tord: Seq<usize>, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>) -> bool {
    &&& bord.len() == kb.len() && forall|r: int| 0 <= r < kb.len() ==> (#[trigger] bord[r]) < bd.n() && bd.key(bord[r] as int) == kb[r]
    &&& tord.len() == kt.len() && forall|r: int| 0 <= r < kt.len() ==> (#[trigger] tord[r]) < td.n() && td.key(tord[r] as int) == kt[r]
}

/// The full codes: the identity (dense) or the table `tab`.
pub open spec fn gt_tab(gt: Seq<u64>, tab: Seq<u64>, dense: bool) -> bool {
    &&& dense ==> forall|g: int| 0 <= g < gt.len() ==> #[trigger] gt[g] == g as u64
    &&& !dense ==> tab == gt
}

// ------------------------------------------------------------------------------------------------ arithmetic

/// Decoding a group id: its parts are in range and recompose it.
pub proof fn lemma_decode(g: int, nb: int, nt: int, ns: int)
    requires nb >= 1, nt >= 1, ns >= 1, 0 <= g < nb * nt * ns,
    ensures
        0 <= bi_of(g, nt, ns) < nb, 0 <= ti_of(g, nt, ns) < nt, 0 <= si_of(g, ns) < ns,
        g == (bi_of(g, nt, ns) * nt + ti_of(g, nt, ns)) * ns + si_of(g, ns),
{
    let q = g / ns;
    let s = g % ns;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(g, ns);
    vstd::arithmetic::div_mod::lemma_mod_bound(g, ns);
    let t = q % nt;
    let b = q / nt;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(q, nt);
    vstd::arithmetic::div_mod::lemma_mod_bound(q, nt);
    vstd::arithmetic::div_mod::lemma_div_denominator(g, ns, nt);
    assert(g / (ns * nt) == b);
    assert(nt * ns == ns * nt) by (nonlinear_arith);
    assert(bi_of(g, nt, ns) == b);
    assert(0 <= q) by (nonlinear_arith) requires 0 <= g, ns >= 1, q == g / ns {
        vstd::arithmetic::div_mod::lemma_div_pos_is_pos(g, ns);
    }
    assert(0 <= b) by { vstd::arithmetic::div_mod::lemma_div_pos_is_pos(q, nt); }
    assert(g == (b * nt + t) * ns + s) by (nonlinear_arith) requires g == ns * q + s, q == nt * b + t;
    assert(b < nb) by (nonlinear_arith) requires g == (b * nt + t) * ns + s, g < nb * nt * ns, 0 <= t, 0 <= s, nt >= 1, ns >= 1, b >= 0;
}

/// Composing parts in range gives a group id whose decoding returns them.
pub proof fn lemma_compose(b: int, t: int, s: int, nb: int, nt: int, ns: int)
    requires 0 <= b < nb, 0 <= t < nt, 0 <= s < ns,
    ensures ({
        let g = (b * nt + t) * ns + s;
        &&& 0 <= g < nb * nt * ns
        &&& bi_of(g, nt, ns) == b && ti_of(g, nt, ns) == t && si_of(g, ns) == s
    }),
{
    let g = (b * nt + t) * ns + s;
    let x = b * nt + t;
    assert(0 <= x < nb * nt) by (nonlinear_arith) requires 0 <= b < nb, 0 <= t < nt, x == b * nt + t;
    assert(0 <= g < (nb * nt) * ns) by (nonlinear_arith) requires 0 <= x < nb * nt, 0 <= s < ns, g == x * ns + s;
    assert((nb * nt) * ns == nb * nt * ns) by (nonlinear_arith);
    lemma_decode(g, nb, nt, ns);
    lemma_radix_unique(b, t, s, bi_of(g, nt, ns), ti_of(g, nt, ns), si_of(g, ns), nt, ns);
}

/// The mixed radix representation is unique.
pub proof fn lemma_radix_unique(b1: int, t1: int, s1: int, b2: int, t2: int, s2: int, nt: int, ns: int)
    requires 0 <= t1 < nt, 0 <= s1 < ns, 0 <= t2 < nt, 0 <= s2 < ns, 0 <= b1, 0 <= b2,
        (b1 * nt + t1) * ns + s1 == (b2 * nt + t2) * ns + s2,
    ensures b1 == b2 && t1 == t2 && s1 == s2,
{
    lemma_radix_order(b1, t1, s1, b2, t2, s2, nt, ns);
    lemma_radix_order(b2, t2, s2, b1, t1, s1, nt, ns);
}

/// The order of mixed radix numbers is the lexicographic order of their digits.
pub proof fn lemma_radix_order(b1: int, t1: int, s1: int, b2: int, t2: int, s2: int, nt: int, ns: int)
    requires 0 <= t1 < nt, 0 <= s1 < ns, 0 <= t2 < nt, 0 <= s2 < ns, 0 <= b1, 0 <= b2,
        (b1 * nt + t1) * ns + s1 <= (b2 * nt + t2) * ns + s2,
    ensures b1 < b2 || (b1 == b2 && (t1 < t2 || (t1 == t2 && s1 <= s2))),
{
    let x1 = b1 * nt + t1;
    let x2 = b2 * nt + t2;
    assert(x1 <= x2) by (nonlinear_arith) requires x1 * ns + s1 <= x2 * ns + s2, 0 <= s1 < ns, 0 <= s2 < ns;
    assert(b1 <= b2) by (nonlinear_arith) requires b1 * nt + t1 <= b2 * nt + t2, 0 <= t1 < nt, 0 <= t2 < nt;
    if b1 == b2 {
        assert(t1 <= t2);
        if t1 == t2 {
            assert(x1 == x2);
            assert(s1 <= s2) by (nonlinear_arith) requires x1 * ns + s1 <= x2 * ns + s2, x1 == x2;
        }
    }
}

/// Packing a high and a low 32-bit half into a `u64`.
pub proof fn lemma_pack(hi: u64, lo: u64)
    requires hi < 0x1_0000_0000, lo < 0x1_0000_0000,
    ensures
        ((hi << 32u64) | lo) as int == hi as int * 0x1_0000_0000 + lo as int,
        ((hi << 32u64) | lo) >> 32u64 == hi,
        ((hi << 32u64) | lo) & 0xFFFF_FFFFu64 == lo,
{
    assert(((hi << 32u64) | lo) == hi * 0x1_0000_0000u64 + lo) by (bit_vector)
        requires hi < 0x1_0000_0000u64, lo < 0x1_0000_0000u64;
    assert(((hi << 32u64) | lo) >> 32u64 == hi) by (bit_vector) requires hi < 0x1_0000_0000u64, lo < 0x1_0000_0000u64;
    assert(((hi << 32u64) | lo) & 0xFFFF_FFFFu64 == lo) by (bit_vector) requires hi < 0x1_0000_0000u64, lo < 0x1_0000_0000u64;
}

// ------------------------------------------------------------------------------------------------ order of rows

/// `keys_cmp` of the ORDER BY keys on two output rows: count descending, then brand, type and size ascending.
pub proof fn lemma_rows_cmp(r1: Row, r2: Row, b1: Seq<u8>, t1: Seq<u8>, s1: int, c1: int, b2: Seq<u8>, t2: Seq<u8>, s2: int, c2: int)
    requires
        r1 == seq![Val::Text(b1), Val::Text(t1), Val::Int(s1)] + seq![Val::Int(c1)],
        r2 == seq![Val::Text(b2), Val::Text(t2), Val::Int(s2)] + seq![Val::Int(c2)],
    ensures
        keys_cmp(order_keys(), r1, r2) == if c1 != c2 { -sign(c1 - c2) }
            else if lex_cmp(b1, b2) != 0 { lex_cmp(b1, b2) }
            else if lex_cmp(t1, t2) != 0 { lex_cmp(t1, t2) }
            else { sign(s1 - s2) },
{
    let ks = order_keys();
    assert(r1[0] == Val::Text(b1) && r1[1] == Val::Text(t1) && r1[2] == Val::Int(s1) && r1[3] == Val::Int(c1) && r1.len() == 4);
    assert(r2[0] == Val::Text(b2) && r2[1] == Val::Text(t2) && r2[2] == Val::Int(s2) && r2[3] == Val::Int(c2) && r2.len() == 4);
    assert(key_cmp(ks[0], r1, r2) == -sign(c1 - c2));
    assert(key_cmp(ks[1], r1, r2) == lex_cmp(b1, b2));
    assert(key_cmp(ks[2], r1, r2) == lex_cmp(t1, t2));
    assert(key_cmp(ks[3], r1, r2) == sign(s1 - s2));
    let k1 = ks.drop_first();
    let k2 = k1.drop_first();
    let k3 = k2.drop_first();
    assert(k3.drop_first() =~= Seq::<crate::spec::ast::OrderKey>::empty());
    assert(keys_cmp(k3.drop_first(), r1, r2) == 0);
    assert(k1[0] == ks[1] && k2[0] == ks[2] && k3[0] == ks[3]);
    assert(k3.len() == 1 && k2.len() == 2 && k1.len() == 3 && ks.len() == 4);
    assert(keys_cmp(k3, r1, r2) == sign(s1 - s2)) by {
        assert(key_cmp(k3[0], r1, r2) == sign(s1 - s2));
    }
    assert(keys_cmp(k2, r1, r2) == if lex_cmp(t1, t2) != 0 { lex_cmp(t1, t2) } else { sign(s1 - s2) }) by {
        assert(key_cmp(k2[0], r1, r2) == lex_cmp(t1, t2));
    }
    assert(keys_cmp(k1, r1, r2) == if lex_cmp(b1, b2) != 0 { lex_cmp(b1, b2) }
        else if lex_cmp(t1, t2) != 0 { lex_cmp(t1, t2) } else { sign(s1 - s2) }) by {
        assert(key_cmp(k1[0], r1, r2) == lex_cmp(b1, b2));
    }
    assert(-sign(c1 - c2) != 0 <==> c1 != c2);
}

// ------------------------------------------------------------------------------------------------ sort keys

/// The sort key of group `g`: its count, descending, then its id.
pub open spec fn skey(cnt: Seq<u64>, g: int) -> u64 {
    (((0xFFFF_FFFFu64 - cnt[g]) as u64) << 32u64) | (g as u64)
}

/// Increasing texts are distinct.
pub proof fn lemma_inc_distinct(ks: Seq<Seq<u8>>, i: int, j: int)
    requires texts_inc(ks), 0 <= i < ks.len(), 0 <= j < ks.len(), ks[i] == ks[j],
    ensures i == j,
{
    if i < j { assert(text_lt(ks[i], ks[j])); lemma_lex_cmp_zero(ks[i], ks[j]); }
    if j < i { assert(text_lt(ks[j], ks[i])); lemma_lex_cmp_zero(ks[j], ks[i]); }
}

/// The sort key of a group: its count and its id.
pub proof fn lemma_skey(cnt: Seq<u64>, g: int)
    requires 0 <= g < cnt.len(), cnt.len() <= 0x8000_0000, cnt[g] < 0xFFFF_FFFF,
    ensures
        skey(cnt, g) as int == (0xFFFF_FFFF - cnt[g]) * 0x1_0000_0000 + g,
        skey(cnt, g) >> 32u64 == 0xFFFF_FFFF - cnt[g],
        skey(cnt, g) & 0xFFFF_FFFFu64 == g as u64,
{
    lemma_pack((0xFFFF_FFFFu64 - cnt[g]) as u64, g as u64);
}

/// Ascending sort keys of two groups: their rows are in ORDER BY order.
pub proof fn lemma_key_order(kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, gt: Seq<u64>, cnt: Seq<u64>, g1: int, g2: int)
    requires tables_ok(kb, kt, szl, gt, cnt), 0 <= g1 < cnt.len(), 0 <= g2 < cnt.len(), skey(cnt, g1) <= skey(cnt, g2),
    ensures keys_cmp(order_keys(), orow(kb, kt, szl, gt, cnt, g1), orow(kb, kt, szl, gt, cnt, g2)) <= 0,
{
    let (nb, nt, ns) = (kb.len() as int, kt.len() as int, szl.len() as int);
    let (c1, c2) = (cnt[g1], cnt[g2]);
    lemma_skey(cnt, g1);
    lemma_skey(cnt, g2);
    let (x1, x2) = (gt[g1] as int, gt[g2] as int);
    lemma_decode(x1, nb, nt, ns);
    lemma_decode(x2, nb, nt, ns);
    let (b1, t1, s1) = (bi_of(x1, nt, ns), ti_of(x1, nt, ns), si_of(x1, ns));
    let (b2, t2, s2) = (bi_of(x2, nt, ns), ti_of(x2, nt, ns), si_of(x2, ns));
    lemma_rows_cmp(orow(kb, kt, szl, gt, cnt, g1), orow(kb, kt, szl, gt, cnt, g2), kb[b1], kt[t1], szl[s1] as int, c1 as int,
        kb[b2], kt[t2], szl[s2] as int, c2 as int);
    if c1 == c2 {
        assert(g1 <= g2);
        if g1 < g2 { assert(gt[g1] < gt[g2]); }
        assert(x1 <= x2);
        lemma_radix_order(b1, t1, s1, b2, t2, s2, nt, ns);
        if b1 < b2 {
            assert(text_lt(kb[b1], kb[b2]));
        } else {
            lemma_lex_cmp_zero(kb[b1], kb[b2]);
            if t1 < t2 {
                assert(text_lt(kt[t1], kt[t2]));
            } else {
                lemma_lex_cmp_zero(kt[t1], kt[t2]);
                if s1 < s2 { assert(szl[s1] < szl[s2]); }
            }
        }
    } else {
        assert(c1 > c2);
    }
}

/// Distinct groups have distinct rows.
pub proof fn lemma_orow_injective(kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, gt: Seq<u64>, cnt: Seq<u64>, g1: int, g2: int)
    requires tables_ok(kb, kt, szl, gt, cnt), 0 <= g1 < cnt.len(), 0 <= g2 < cnt.len(),
        orow(kb, kt, szl, gt, cnt, g1) == orow(kb, kt, szl, gt, cnt, g2),
    ensures g1 == g2,
{
    let (nb, nt, ns) = (kb.len() as int, kt.len() as int, szl.len() as int);
    let (x1, x2) = (gt[g1] as int, gt[g2] as int);
    lemma_decode(x1, nb, nt, ns);
    lemma_decode(x2, nb, nt, ns);
    let (r1, r2) = (orow(kb, kt, szl, gt, cnt, g1), orow(kb, kt, szl, gt, cnt, g2));
    assert(r1[0] == r2[0] && r1[1] == r2[1] && r1[2] == r2[2]);
    let (b1, t1, s1) = (bi_of(x1, nt, ns), ti_of(x1, nt, ns), si_of(x1, ns));
    let (b2, t2, s2) = (bi_of(x2, nt, ns), ti_of(x2, nt, ns), si_of(x2, ns));
    assert(kb[b1] == kb[b2] && kt[t1] == kt[t2] && szl[s1] == szl[s2]);
    lemma_inc_distinct(kb, b1, b2);
    lemma_inc_distinct(kt, t1, t2);
    if s1 < s2 { assert(szl[s1] < szl[s2]); }
    if s2 < s1 { assert(szl[s2] < szl[s1]); }
    assert(x1 == x2);
    if g1 < g2 { assert(gt[g1] < gt[g2]); }
    if g2 < g1 { assert(gt[g2] < gt[g1]); }
}

/// `pres` lists the present groups of `cnt` (group ids from `base`) in increasing order, each as
/// `gid << 32 | count` with its count below `2^32 - 1`.
pub open spec fn pres_part(pres: Seq<u64>, cnt: Seq<u64>, base: int) -> bool {
    &&& forall|i: int| 0 <= i < pres.len() ==> ({
        let g = (#[trigger] pres[i] >> 32u64) as int;
        &&& base <= g < base + cnt.len()
        &&& 0 < cnt[g - base] < 0xFFFF_FFFF
        &&& (pres[i] & 0xFFFF_FFFFu64) == cnt[g - base]
    })
    &&& forall|i: int, j: int| 0 <= i < j < pres.len() ==> (pres[i] >> 32u64) < (pres[j] >> 32u64)
    &&& forall|k: int| 0 <= k < cnt.len() && #[trigger] cnt[k] > 0 ==> exists|i: int| 0 <= i < pres.len()
        && (pres[i] >> 32u64) as int == base + k
}

/// The group id of entry `i` of a present list.
pub open spec fn pgid(pres: Seq<u64>, i: int) -> int {
    (pres[i] >> 32u64) as int
}

/// The sort keys of the entries `lo..hi` of the present list.
pub open spec fn pkeys(pres: Seq<u64>, cnt: Seq<u64>, lo: int, hi: int) -> Seq<u64> {
    Seq::new((hi - lo) as nat, |i: int| skey(cnt, pgid(pres, lo + i)))
}

/// The sort keys of the entries `lo..hi` of the present list `pres`.
pub fn keys_range(pres: &Vec<u64>, lo: usize, hi: usize, Ghost(cnt): Ghost<Seq<u64>>) -> (keys: Vec<u64>)
    requires pres_part(pres@, cnt, 0), lo <= hi <= pres@.len(), cnt.len() <= 0x8000_0000,
    ensures keys@ == pkeys(pres@, cnt, lo as int, hi as int),
{
    let mut keys: Vec<u64> = Vec::with_capacity(hi - lo);
    let mut i: usize = lo;
    while i < hi
        invariant
            lo <= i <= hi, hi <= pres@.len(), pres_part(pres@, cnt, 0), cnt.len() <= 0x8000_0000,
            keys@ =~= pkeys(pres@, cnt, lo as int, i as int),
        decreases hi - i,
    {
        let e = pres[i];
        let g = e >> 32u64;
        let c = e & 0xFFFF_FFFFu64;
        proof {
            assert(0 <= g < cnt.len() && 0 < cnt[g as int] < 0xFFFF_FFFF && c == cnt[g as int]);
        }
        let k = ((0xFFFF_FFFFu64 - c) << 32u64) | g;
        keys.push(k);
        proof {
            assert(k == skey(cnt, pgid(pres@, i as int)));
        }
        i = i + 1;
    }
    keys
}

/// The group ids of a present list are present, increasing, and every present group is among them.
proof fn lemma_pres_gids(pres: Seq<u64>, cnt: Seq<u64>)
    requires pres_part(pres, cnt, 0),
    ensures ({
        let gs = Seq::new(pres.len(), |i: int| pgid(pres, i));
        &&& gs.len() <= cnt.len()
        &&& forall|i: int| 0 <= i < gs.len() ==> #[trigger] present(cnt, gs[i])
        &&& forall|i: int, j: int| 0 <= i < j < gs.len() ==> gs[i] < gs[j]
        &&& forall|g: int| #[trigger] present(cnt, g) ==> gs.contains(g)
    }),
{
    let gs = Seq::new(pres.len(), |i: int| pgid(pres, i));
    assert forall|i: int| 0 <= i < gs.len() implies #[trigger] present(cnt, gs[i]) by {
        let g = (pres[i] >> 32u64) as int;
        assert(0 <= g < cnt.len() && cnt[g] > 0);
    }
    assert forall|i: int, j: int| 0 <= i < j < gs.len() implies gs[i] < gs[j] by {}
    assert forall|g: int| #[trigger] present(cnt, g) implies gs.contains(g) by {
        let x = choose|x: int| 0 <= x < pres.len() && (pres[x] >> 32u64) as int == 0 + g;
        assert(gs[x] == g);
    }
    let f = |x: int| gs[x];
    let dom = vstd::set_lib::set_int_range(0, gs.len() as int);
    vstd::set_lib::lemma_int_range(0, gs.len() as int);
    vstd::set_lib::lemma_int_range(0, cnt.len() as int);
    assert forall|a: int, b: int| dom.contains(a) && dom.contains(b) && f(a) == f(b) implies a == b by {
        if a < b { assert(gs[a] < gs[b]); } if b < a { assert(gs[b] < gs[a]); }
    }
    vstd::set_lib::lemma_map_size(dom, dom.map(f), f);
    assert(dom.map(f).subset_of(vstd::set_lib::set_int_range(0, cnt.len() as int))) by {
        assert forall|g: int| dom.map(f).contains(g) implies vstd::set_lib::set_int_range(0, cnt.len() as int).contains(g) by {
            let x = choose|x: int| dom.contains(x) && f(x) == g;
            assert(present(cnt, gs[x]));
        }
    }
    vstd::set_lib::lemma_len_subset(dom.map(f), vstd::set_lib::set_int_range(0, cnt.len() as int));
}

/// The sort keys of a range of the present list, sorted (one task per range).
pub struct KeyTask {
    pub lo: usize,
    pub hi: usize,
    pub pres: Arc<Vec<u64>>,
    pub cnt: Ghost<Seq<u64>>,
}

impl WorkerTask for KeyTask {
    type Output = Vec<u64>;

    open spec fn pre(&self) -> bool {
        &&& pres_part(self.pres@, self.cnt@, 0) && self.lo <= self.hi <= self.pres@.len() && self.cnt@.len() <= 0x8000_0000
    }

    open spec fn post(&self, out: Vec<u64>) -> bool {
        &&& asc(out@)
        &&& out@.to_multiset() == pkeys(self.pres@, self.cnt@, self.lo as int, self.hi as int).to_multiset()
        &&& out@.len() == self.hi - self.lo
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: Vec<u64>) {
        let KeyTask { lo, hi, pres, cnt } = self;
        let keys = keys_range(&pres, lo, hi, cnt);
        sort_u64(keys)
    }
}

/// The sorted sort keys of the whole present list: tasks over ranges, then a merge of their runs.
fn sorted_keys(pres: &Arc<Vec<u64>>, workers: usize, dispatch: &mut Dispatch, Ghost(cnt): Ghost<Seq<u64>>) -> (r: Vec<u64>)
    requires pres_part(pres@, cnt, 0), cnt.len() <= 0x8000_0000, 1 <= workers <= MAX_WORKERS,
    ensures asc(r@), r@.to_multiset() == pkeys(pres@, cnt, 0, pres@.len() as int).to_multiset(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    let n = pres.len();
    if n == 0 {
        let r: Vec<u64> = Vec::new();
        proof {
            assert(pkeys(pres@, cnt, 0, 0) =~= Seq::<u64>::empty());
            assert(r@ =~= Seq::<u64>::empty());
        }
        return r;
    }
    let rgs = split_ranges(n, workers);
    let mut tasks: Vec<KeyTask> = Vec::new();
    let mut t: usize = 0;
    while t < rgs.len()
        invariant
            covers(rgs@, n as int), n == pres@.len(), t <= rgs@.len(), tasks@.len() == t,
            pres_part(pres@, cnt, 0), cnt.len() <= 0x8000_0000,
            forall|x: int| 0 <= x < t ==> (#[trigger] tasks@[x]).lo == rgs@[x].0 && tasks@[x].hi == rgs@[x].1 && tasks@[x].pre()
                && tasks@[x].pres == *pres && tasks@[x].cnt@ == cnt,
        decreases rgs@.len() - t,
    {
        proof { lemma_in_bounds(rgs@, n as int, t as int); }
        tasks.push(KeyTask { lo: rgs[t].0, hi: rgs[t].1, pres: pres.clone(), cnt: Ghost(cnt) });
        t = t + 1;
    }
    let ghost tv = tasks@;
    let runs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { return Vec::new(); },
    };
    // The runs, merged pairwise in rounds of tasks.
    let ghost full = pkeys(pres@, cnt, 0, n as int);
    proof {
        assert forall|k: int| 0 <= k < runs@.len() implies asc((#[trigger] runs@[k])@) && runs@[k]@.len() == rgs@[k].1 - rgs@[k].0
            && runs@[k]@.to_multiset() == full.subrange(rgs@[k].0 as int, rgs@[k].1 as int).to_multiset() by {
            assert(tv[k].post(runs@[k]));
            lemma_in_bounds(rgs@, n as int, k);
            assert(full.subrange(rgs@[k].0 as int, rgs@[k].1 as int) =~= pkeys(pres@, cnt, rgs@[k].0 as int, rgs@[k].1 as int));
        }
    }
    merge_runs_par(runs, rgs, Ghost(full), Ghost(n as int), dispatch)
}

/// Append one text value to a text column under construction (`push_text` with one copy of the bytes).
fn push_text_fast(offsets: &mut Vec<usize>, bytes: &mut Vec<u8>, value: &[u8])
    requires
        old(offsets)@.len() >= 1,
        old(offsets)@.last() == old(bytes)@.len(),
        old(bytes)@.len() + value@.len() <= usize::MAX,
    ensures
        final(bytes)@ == old(bytes)@ + value@,
        final(offsets)@ == old(offsets)@.push(final(bytes)@.len() as usize),
        final(offsets)@.last() == final(bytes)@.len(),
{
    let ghost b0 = bytes@;
    bytes.extend_from_slice(value);
    proof {
        assert forall|i: int| 0 <= i < bytes@.len() implies bytes@[i] == (b0 + value@)[i] by {
            if i >= b0.len() {
                assert(vstd::pervasive::cloned::<u8>(value@[i - b0.len()], bytes@[i]));
            }
        }
        assert(bytes@ =~= b0 + value@);
    }
    let len = bytes.len();
    offsets.push(len);
}

/// A slice of the dictionary bytes: key `i`.
fn key_slice(d: &KeyList, i: usize) -> (v: &[u8])
    requires d.wf(), i < d.n(),
    ensures v@ == d.key(i as int), v@.len() <= d.kbytes@.len(),
{
    let (x, y) = d.key_range(i);
    let all = d.kbytes.as_slice();
    let (_, rest) = all.split_at(x);
    let (v, _) = rest.split_at(y - x);
    proof { assert(v@ =~= d.kbytes@.subrange(x as int, y as int)); }
    v
}

/// Row `x` of the columns under construction is the output row of group `og[x]`.
pub open spec fn row_at(kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, gt: Seq<u64>, cnt: Seq<u64>, bo: Seq<usize>,
    bb: Seq<u8>, to: Seq<usize>, tb: Seq<u8>, sz: Seq<i64>, cn: Seq<i64>, og: Seq<int>, x: int) -> bool {
    let (nt, ns) = (kt.len() as int, szl.len() as int);
    let y = gt[og[x]] as int;
    &&& bo[x] <= bo[x + 1] <= bb.len() && to[x] <= to[x + 1] <= tb.len()
    &&& bb.subrange(bo[x] as int, bo[x + 1] as int) == kb[bi_of(y, nt, ns)]
    &&& tb.subrange(to[x] as int, to[x + 1] as int) == kt[ti_of(y, nt, ns)]
    &&& sz[x] == szl[si_of(y, ns)] && cn[x] as int == cnt[og[x]] as int
}

/// The columns under construction hold the output rows of the groups `og`.
pub open spec fn emitted(kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, gt: Seq<u64>, cnt: Seq<u64>, bo: Seq<usize>,
    bb: Seq<u8>, to: Seq<usize>, tb: Seq<u8>, sz: Seq<i64>, cn: Seq<i64>, og: Seq<int>) -> bool {
    &&& bo.len() == og.len() + 1 && bo[0] == 0 && bo.last() == bb.len()
    &&& to.len() == og.len() + 1 && to[0] == 0 && to.last() == tb.len()
    &&& sz.len() == og.len() && cn.len() == og.len()
    &&& forall|x: int| 0 <= x < og.len() ==> #[trigger] row_at(kb, kt, szl, gt, cnt, bo, bb, to, tb, sz, cn, og, x)
}

/// Append the output row of group `g` (full code `x`, count `c`).
fn push_row(bo: &mut Vec<usize>, bb: &mut Vec<u8>, to: &mut Vec<usize>, tb: &mut Vec<u8>, sz: &mut Vec<i64>,
    cn: &mut Vec<i64>, bd: &KeyList, td: &KeyList, bord: &Vec<usize>, tord: &Vec<usize>, szl: &Vec<i64>, x: u64, c: u64,
    g: usize, ntns: u64, Ghost(kb): Ghost<Seq<Seq<u8>>>, Ghost(kt): Ghost<Seq<Seq<u8>>>, Ghost(gt): Ghost<Seq<u64>>,
    Ghost(cnt): Ghost<Seq<u64>>, Ghost(og): Ghost<Seq<int>>)
    requires
        bd.wf(), td.wf(), views_ok(*bd, *td, bord@, tord@, kb, kt), tables_ok(kb, kt, szl@, gt, cnt),
        ntns == kt.len() * szl@.len(), g < cnt.len(), c == cnt[g as int], x == gt[g as int],
        emitted(kb, kt, szl@, gt, cnt, old(bo)@, old(bb)@, old(to)@, old(tb)@, old(sz)@, old(cn)@, og),
        old(bb)@.len() + bd.kbytes@.len() <= usize::MAX, old(tb)@.len() + td.kbytes@.len() <= usize::MAX,
    ensures
        emitted(kb, kt, szl@, gt, cnt, final(bo)@, final(bb)@, final(to)@, final(tb)@, final(sz)@, final(cn)@,
            og.push(g as int)),
        final(bb)@.len() <= old(bb)@.len() + bd.kbytes@.len(), final(tb)@.len() <= old(tb)@.len() + td.kbytes@.len(),
{
    let nt = tord.len();
    let ns = szl.len();
    let ghost (nbi, nti, nsi, xi) = (kb.len() as int, nt as int, ns as int, x as int);
    proof {
        lemma_decode(xi, nbi, nti, nsi);
        assert(nti * nsi >= 1) by (nonlinear_arith) requires nti >= 1, nsi >= 1;
    }
    let bi = (x / ntns) as usize;
    let ti = ((x / (ns as u64)) % (nt as u64)) as usize;
    let si = (x % (ns as u64)) as usize;
    proof {
        assert(bi as int == bi_of(xi, nti, nsi));
        assert(ti as int == ti_of(xi, nti, nsi));
        assert(si as int == si_of(xi, nsi));
    }
    let bkey = key_slice(bd, bord[bi]);
    let tkey = key_slice(td, tord[ti]);
    let ghost (bo0, bb0, to0, tb0, sz0, cn0) = (bo@, bb@, to@, tb@, sz@, cn@);
    push_text_fast(bo, bb, bkey);
    push_text_fast(to, tb, tkey);
    sz.push(szl[si]);
    cn.push(c as i64);
    proof {
        let og1 = og.push(g as int);
        assert(bo@[0] == 0 && to@[0] == 0);
        assert forall|z: int| 0 <= z < og1.len() implies #[trigger] row_at(kb, kt, szl@, gt, cnt, bo@, bb@, to@, tb@, sz@, cn@, og1, z) by {
            if z < og.len() {
                assert(row_at(kb, kt, szl@, gt, cnt, bo0, bb0, to0, tb0, sz0, cn0, og, z));
                assert(bo@[z] == bo0[z] && bo@[z + 1] == bo0[z + 1]);
                assert(bb@.subrange(bo@[z] as int, bo@[z + 1] as int) =~= bb0.subrange(bo0[z] as int, bo0[z + 1] as int));
                assert(to@[z] == to0[z] && to@[z + 1] == to0[z + 1]);
                assert(tb@.subrange(to@[z] as int, to@[z + 1] as int) =~= tb0.subrange(to0[z] as int, to0[z + 1] as int));
            } else {
                assert(bb@.subrange(bo@[z] as int, bo@[z + 1] as int) =~= bkey@);
                assert(tb@.subrange(to@[z] as int, to@[z + 1] as int) =~= tkey@);
            }
        }
    }
}

/// `k` is the sort key of a present group.
pub open spec fn kp(k: u64, cnt: Seq<u64>) -> bool {
    exists|g: int| #[trigger] present(cnt, g) && k == skey(cnt, g)
}

/// Row `x` of the rows emitted from `sorted[lo..]` is the row of the present group `og[x]` with key `sorted[lo + x]`.
pub open spec fn emit_rows(sorted: Seq<u64>, lo: int, og: Seq<int>, cnt: Seq<u64>) -> bool {
    forall|x: int| 0 <= x < og.len() ==> #[trigger] present(cnt, og[x]) && sorted[lo + x] == skey(cnt, og[x])
}

/// The rows of one range of the sorted keys, as columns of their own.
pub struct Emitted {
    pub bo: Vec<usize>,
    pub bb: Vec<u8>,
    pub to: Vec<usize>,
    pub tb: Vec<u8>,
    pub sz: Vec<i64>,
    pub cn: Vec<i64>,
    pub og: Ghost<Seq<int>>,
}

/// One range `lo..hi` of the sorted keys, written as rows.
pub struct EmitTask {
    pub lo: usize,
    pub hi: usize,
    pub sorted: Arc<Vec<u64>>,
    pub bd: Arc<KeyList>,
    pub td: Arc<KeyList>,
    pub bord: Arc<Vec<usize>>,
    pub tord: Arc<Vec<usize>>,
    pub szl: Arc<Vec<i64>>,
    pub tab: Arc<Vec<u64>>,
    pub dense: bool,
    pub kb: Ghost<Seq<Seq<u8>>>,
    pub kt: Ghost<Seq<Seq<u8>>>,
    pub gt: Ghost<Seq<u64>>,
    pub cnt: Ghost<Seq<u64>>,
}

impl WorkerTask for EmitTask {
    type Output = Emitted;

    open spec fn pre(&self) -> bool {
        let (kb, kt, szl, gt, cnt) = (self.kb@, self.kt@, self.szl@, self.gt@, self.cnt@);
        &&& self.bd.wf() && self.td.wf() && views_ok(*self.bd, *self.td, self.bord@, self.tord@, kb, kt)
        &&& tables_ok(kb, kt, szl, gt, cnt) && gt_tab(gt, self.tab@, self.dense)
        &&& self.lo <= self.hi <= self.sorted@.len() && self.sorted@.len() <= cnt.len()
        &&& forall|x: int| self.lo <= x < self.hi ==> #[trigger] kp(self.sorted@[x], cnt)
        &&& cnt.len() * self.bd.kbytes@.len() <= usize::MAX && cnt.len() * self.td.kbytes@.len() <= usize::MAX
    }

    open spec fn post(&self, out: Emitted) -> bool {
        let (kb, kt, szl, gt, cnt) = (self.kb@, self.kt@, self.szl@, self.gt@, self.cnt@);
        &&& emitted(kb, kt, szl, gt, cnt, out.bo@, out.bb@, out.to@, out.tb@, out.sz@, out.cn@, out.og@)
        &&& out.og@.len() == self.hi - self.lo
        &&& emit_rows(self.sorted@, self.lo as int, out.og@, cnt)
        &&& out.bb@.len() <= (self.hi - self.lo) * self.bd.kbytes@.len()
        &&& out.tb@.len() <= (self.hi - self.lo) * self.td.kbytes@.len()
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: Emitted) {
        let EmitTask { lo, hi, sorted, bd, td, bord, tord, szl, tab, dense, kb, kt, gt, cnt } = self;
        let ghost (kb, kt, gt, cnt) = (kb@, kt@, gt@, cnt@);
        let sorted: &Vec<u64> = &*sorted;
        let bd: &KeyList = &*bd;
        let td: &KeyList = &*td;
        let bord: &Vec<usize> = &*bord;
        let tord: &Vec<usize> = &*tord;
        let szl: &Vec<i64> = &*szl;
        let tab: &Vec<u64> = &*tab;
        let nt = tord.len();
        let ns = szl.len();
        proof {
            assert(nt * ns <= 0x2000_0000 * 8) by (nonlinear_arith) requires nt < 0x2000_0000, ns <= 8;
        }
        let ntns = nt as u64 * ns as u64;
        let (mut bo, mut bb) = text_column();
        let (mut to, mut tb) = text_column();
        let mut sz: Vec<i64> = Vec::new();
        let mut cn: Vec<i64> = Vec::new();
        let ghost mut og: Seq<int> = Seq::empty();
        let mut i = lo;
        while i < hi
            invariant
                bd.wf(), td.wf(), views_ok(*bd, *td, bord@, tord@, kb, kt), tables_ok(kb, kt, szl@, gt, cnt),
                gt_tab(gt, tab@, dense), nt == kt.len(), ns == szl@.len(), ntns == nt * ns,
                lo <= i <= hi, hi <= sorted@.len(), sorted@.len() <= cnt.len(), og.len() == i - lo,
                forall|x: int| lo <= x < hi ==> #[trigger] kp(sorted@[x], cnt),
                emitted(kb, kt, szl@, gt, cnt, bo@, bb@, to@, tb@, sz@, cn@, og),
                cnt.len() * bd.kbytes@.len() <= usize::MAX, cnt.len() * td.kbytes@.len() <= usize::MAX,
                bb@.len() <= (i - lo) * bd.kbytes@.len(), tb@.len() <= (i - lo) * td.kbytes@.len(),
                emit_rows(sorted@, lo as int, og, cnt),
            decreases hi - i,
        {
            let k = sorted[i];
            proof { assert(kp(sorted@[i as int], cnt)); }
            let ghost g0 = choose|g: int| #[trigger] present(cnt, g) && k == skey(cnt, g);
            proof { lemma_skey(cnt, g0); }
            let g = (k & 0xFFFF_FFFFu64) as usize;
            let c = 0xFFFF_FFFFu64 - (k >> 32u64);
            proof {
                assert(g == g0 && c == cnt[g0]);
                let (kb_n, kt_n) = (bd.kbytes@.len() as int, td.kbytes@.len() as int);
                let (cn_, ii) = (cnt.len() as int, (i - lo) as int);
                assert(ii * kb_n + kb_n <= cn_ * kb_n) by (nonlinear_arith) requires ii + 1 <= cn_, kb_n >= 0;
                assert(ii * kt_n + kt_n <= cn_ * kt_n) by (nonlinear_arith) requires ii + 1 <= cn_, kt_n >= 0;
                assert((ii + 1) * kb_n == ii * kb_n + kb_n && (ii + 1) * kt_n == ii * kt_n + kt_n) by (nonlinear_arith);
            }
            let x = if dense { g as u64 } else { tab[g] };
            push_row(&mut bo, &mut bb, &mut to, &mut tb, &mut sz, &mut cn, bd, td, bord, tord, szl, x, c, g, ntns, Ghost(kb),
                Ghost(kt), Ghost(gt), Ghost(cnt), Ghost(og));
            proof {
                let og1 = og.push(g as int);
                assert forall|z: int| 0 <= z < og1.len() implies #[trigger] present(cnt, og1[z])
                    && sorted@[lo + z] == skey(cnt, og1[z]) by {
                    if z < og.len() { assert(og1[z] == og[z]); assert(present(cnt, og[z])); }
                }
                og = og1;
            }
            i = i + 1;
        }
        Emitted { bo, bb, to, tb, sz, cn, og: Ghost(og) }
    }
}

/// Append the text column `off2`/`bytes2` (offsets from 0) to the text column `off`/`bytes` under construction.
fn append_text(off: &mut Vec<usize>, bytes: &mut Vec<u8>, off2: &Vec<usize>, bytes2: &Vec<u8>)
    requires
        old(off)@.len() >= 1, old(off)@.last() == old(bytes)@.len(),
        off2@.len() >= 1, off2@[0] == 0,
        forall|t: int| 0 <= t < off2@.len() ==> #[trigger] off2@[t] <= bytes2@.len(),
        old(bytes)@.len() + bytes2@.len() <= usize::MAX,
    ensures
        final(bytes)@ == old(bytes)@ + bytes2@,
        final(off)@.len() == old(off)@.len() + off2@.len() - 1,
        forall|t: int| 0 <= t < old(off)@.len() ==> #[trigger] final(off)@[t] == old(off)@[t],
        forall|t: int| 0 <= t < off2@.len() ==> final(off)@[old(off)@.len() - 1 + t] == #[trigger] off2@[t] + old(bytes)@.len(),
{
    let base = bytes.len();
    let ghost b0 = bytes@;
    let ghost o0 = off@;
    let src = bytes2.as_slice();
    bytes.extend_from_slice(src);
    proof {
        assert forall|i: int| 0 <= i < bytes@.len() implies bytes@[i] == (b0 + bytes2@)[i] by {
            if i >= b0.len() {
                assert(vstd::pervasive::cloned::<u8>(src@[i - b0.len()], bytes@[i]));
            }
        }
        assert(bytes@ =~= b0 + bytes2@);
    }
    let m = off2.len();
    let mut t: usize = 1;
    while t < m
        invariant
            1 <= t <= m, m == off2@.len(), off@.len() == o0.len() + t - 1, o0.len() >= 1, base == b0.len(),
            forall|x: int| 0 <= x < o0.len() ==> #[trigger] off@[x] == o0[x],
            forall|x: int| 1 <= x < t ==> off@[o0.len() - 1 + x] == #[trigger] off2@[x] + base,
            forall|x: int| 0 <= x < off2@.len() ==> #[trigger] off2@[x] <= bytes2@.len(),
            base + bytes2@.len() <= usize::MAX,
        decreases m - t,
    {
        let v = off2[t];
        proof { assert(off2@[t as int] <= bytes2@.len()); }
        let ghost f0 = off@;
        off.push(v + base);
        proof {
            assert forall|x: int| 0 <= x < o0.len() implies #[trigger] off@[x] == o0[x] by { assert(off@[x] == f0[x]); }
            assert forall|x: int| 1 <= x < t + 1 implies off@[o0.len() - 1 + x] == #[trigger] off2@[x] + base by {
                if x < t { assert(off@[o0.len() - 1 + x] == f0[o0.len() - 1 + x]); }
            }
        }
        t = t + 1;
    }
    proof {
        assert forall|x: int| 0 <= x < off2@.len() implies off@[o0.len() - 1 + x] == #[trigger] off2@[x] + base by {
            if x == 0 { assert(off@[o0.len() - 1] == o0[o0.len() - 1]); }
        }
    }
}

/// Append `w` to `v`.
fn append_ints(v: &mut Vec<i64>, w: &Vec<i64>)
    ensures final(v)@ == old(v)@ + w@,
{
    let ghost v0 = v@;
    let m = w.len();
    let mut t: usize = 0;
    while t < m
        invariant t <= m, m == w@.len(), v@ == v0 + w@.subrange(0, t as int),
        decreases m - t,
    {
        v.push(w[t]);
        proof { assert(w@.subrange(0, t + 1) =~= w@.subrange(0, t as int).push(w@[t as int])); }
        t = t + 1;
    }
    proof { assert(w@.subrange(0, m as int) =~= w@); }
}

/// The offsets of emitted columns lie within their bytes, and the first is 0.
proof fn lemma_offs(kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, gt: Seq<u64>, cnt: Seq<u64>, bo: Seq<usize>, bb: Seq<u8>,
    to: Seq<usize>, tb: Seq<u8>, sz: Seq<i64>, cn: Seq<i64>, og: Seq<int>)
    requires emitted(kb, kt, szl, gt, cnt, bo, bb, to, tb, sz, cn, og),
    ensures
        bo.len() >= 1 && bo[0] == 0 && forall|t: int| 0 <= t < bo.len() ==> #[trigger] bo[t] <= bb.len(),
        to.len() >= 1 && to[0] == 0 && forall|t: int| 0 <= t < to.len() ==> #[trigger] to[t] <= tb.len(),
{
    assert forall|t: int| 0 <= t < bo.len() implies #[trigger] bo[t] <= bb.len() by {
        if t > 0 { assert(row_at(kb, kt, szl, gt, cnt, bo, bb, to, tb, sz, cn, og, t - 1)); }
    }
    assert forall|t: int| 0 <= t < to.len() implies #[trigger] to[t] <= tb.len() by {
        if t > 0 { assert(row_at(kb, kt, szl, gt, cnt, bo, bb, to, tb, sz, cn, og, t - 1)); }
    }
}

/// Two emitted column sets, one after the other, hold the rows of both.
proof fn lemma_concat(kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, gt: Seq<u64>, cnt: Seq<u64>,
    bo1: Seq<usize>, bb1: Seq<u8>, to1: Seq<usize>, tb1: Seq<u8>, sz1: Seq<i64>, cn1: Seq<i64>, og1: Seq<int>,
    bo2: Seq<usize>, bb2: Seq<u8>, to2: Seq<usize>, tb2: Seq<u8>, sz2: Seq<i64>, cn2: Seq<i64>, og2: Seq<int>,
    bo: Seq<usize>, bb: Seq<u8>, to: Seq<usize>, tb: Seq<u8>, sz: Seq<i64>, cn: Seq<i64>)
    requires
        emitted(kb, kt, szl, gt, cnt, bo1, bb1, to1, tb1, sz1, cn1, og1),
        emitted(kb, kt, szl, gt, cnt, bo2, bb2, to2, tb2, sz2, cn2, og2),
        bb == bb1 + bb2, tb == tb1 + tb2, sz == sz1 + sz2, cn == cn1 + cn2,
        bo.len() == bo1.len() + bo2.len() - 1,
        forall|t: int| 0 <= t < bo1.len() ==> #[trigger] bo[t] == bo1[t],
        forall|t: int| 0 <= t < bo2.len() ==> bo[bo1.len() - 1 + t] == #[trigger] bo2[t] + bb1.len(),
        to.len() == to1.len() + to2.len() - 1,
        forall|t: int| 0 <= t < to1.len() ==> #[trigger] to[t] == to1[t],
        forall|t: int| 0 <= t < to2.len() ==> to[to1.len() - 1 + t] == #[trigger] to2[t] + tb1.len(),
    ensures emitted(kb, kt, szl, gt, cnt, bo, bb, to, tb, sz, cn, og1 + og2),
{
    let og = og1 + og2;
    let (n1, n2) = (og1.len() as int, og2.len() as int);
    assert(bo[0] == bo1[0]);
    assert(to[0] == to1[0]);
    assert(bo[bo1.len() - 1 + n2] == bo2[n2] + bb1.len());
    assert(to[to1.len() - 1 + n2] == to2[n2] + tb1.len());
    assert forall|x: int| 0 <= x < og.len() implies #[trigger] row_at(kb, kt, szl, gt, cnt, bo, bb, to, tb, sz, cn, og, x) by {
        if x < n1 {
            assert(row_at(kb, kt, szl, gt, cnt, bo1, bb1, to1, tb1, sz1, cn1, og1, x));
            assert(bo[x] == bo1[x] && bo[x + 1] == bo1[x + 1]);
            assert(to[x] == to1[x] && to[x + 1] == to1[x + 1]);
            assert(bb.subrange(bo[x] as int, bo[x + 1] as int) =~= bb1.subrange(bo1[x] as int, bo1[x + 1] as int));
            assert(tb.subrange(to[x] as int, to[x + 1] as int) =~= tb1.subrange(to1[x] as int, to1[x + 1] as int));
            assert(og[x] == og1[x]);
        } else {
            let y = x - n1;
            assert(row_at(kb, kt, szl, gt, cnt, bo2, bb2, to2, tb2, sz2, cn2, og2, y));
            assert(bo[bo1.len() - 1 + y] == bo2[y] + bb1.len());
            assert(bo[bo1.len() - 1 + (y + 1)] == bo2[y + 1] + bb1.len());
            assert(to[to1.len() - 1 + y] == to2[y] + tb1.len());
            assert(to[to1.len() - 1 + (y + 1)] == to2[y + 1] + tb1.len());
            assert(bb.subrange(bo[x] as int, bo[x + 1] as int) =~= bb2.subrange(bo2[y] as int, bo2[y + 1] as int));
            assert(tb.subrange(to[x] as int, to[x + 1] as int) =~= tb2.subrange(to2[y] as int, to2[y + 1] as int));
            assert(og[x] == og2[y]);
            assert(sz[x] == sz2[y] && cn[x] == cn2[y]);
        }
    }
}

/// The final facts about the columns built from the sorted keys.
proof fn lemma_columns(r: ResultColumns, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, gt: Seq<u64>, cnt: Seq<u64>,
    sorted: Seq<u64>, keys0: Seq<u64>, gs: Seq<int>, og: Seq<int>, bo: Seq<usize>,
    bb: Seq<u8>, to: Seq<usize>, tb: Seq<u8>, sz: Seq<i64>, cn: Seq<i64>)
    requires
        tables_ok(kb, kt, szl, gt, cnt),
        r.rows == og.len(), og.len() == sorted.len(), r.columns@.len() == 4,
        r.columns@[0] matches ResultColumn::Text { offsets, bytes } && offsets@ == bo && bytes@ == bb,
        r.columns@[1] matches ResultColumn::Text { offsets, bytes } && offsets@ == to && bytes@ == tb,
        r.columns@[2] matches ResultColumn::Int(v) && v@ == sz,
        r.columns@[3] matches ResultColumn::Int(v) && v@ == cn,
        emitted(kb, kt, szl, gt, cnt, bo, bb, to, tb, sz, cn, og),
        asc(sorted), sorted.to_multiset() == keys0.to_multiset(), keys0.len() == gs.len(),
        forall|x: int| 0 <= x < gs.len() ==> #[trigger] present(cnt, gs[x]) && keys0[x] == skey(cnt, gs[x]),
        forall|g: int| #[trigger] present(cnt, g) ==> gs.contains(g),
        forall|x: int| 0 <= x < og.len() ==> #[trigger] present(cnt, og[x]) && sorted[x] == skey(cnt, og[x]),
        sorted.no_duplicates(),
    ensures ({
        let out = columns_view(r);
        &&& columns_wf(r)
        &&& out.no_duplicates()
        &&& sorted_by(order_keys(), out)
        &&& forall|row: Row| #[trigger] out.contains(row) <==> exists|g: int| #[trigger] present(cnt, g)
            && row == orow(kb, kt, szl, gt, cnt, g)
    }),
{
    let n = og.len() as int;
    let out = columns_view(r);
    assert(columns_wf(r)) by {
        assert forall|kk: int| 0 <= kk < r.columns@.len() implies crate::gendb_entry::results::column_wf(#[trigger] r.columns@[kk], r.rows as nat) by {
            if kk == 0 {
                assert forall|x: int| 0 <= x < n implies #[trigger] bo[x] <= bo[x + 1] && bo[x + 1] <= bb.len() by {
                    assert(row_at(kb, kt, szl, gt, cnt, bo, bb, to, tb, sz, cn, og, x));
                }
            } else if kk == 1 {
                assert forall|x: int| 0 <= x < n implies #[trigger] to[x] <= to[x + 1] && to[x + 1] <= tb.len() by {
                    assert(row_at(kb, kt, szl, gt, cnt, bo, bb, to, tb, sz, cn, og, x));
                }
            }
        }
    }
    assert forall|x: int| 0 <= x < n implies #[trigger] out[x] == orow(kb, kt, szl, gt, cnt, og[x]) by {
        assert(row_at(kb, kt, szl, gt, cnt, bo, bb, to, tb, sz, cn, og, x));
        crate::gendb_entry::results::lemma_columns_view(r, x, 0);
        crate::gendb_entry::results::lemma_columns_view(r, x, 1);
        crate::gendb_entry::results::lemma_columns_view(r, x, 2);
        crate::gendb_entry::results::lemma_columns_view(r, x, 3);
        assert(out[x] =~= orow(kb, kt, szl, gt, cnt, og[x]));
    }
    assert(out.len() == n);
    assert forall|x: int, y: int| 0 <= x < y < out.len() implies keys_cmp(order_keys(), #[trigger] out[x], #[trigger] out[y]) <= 0 by {
        assert(present(cnt, og[x]) && present(cnt, og[y]));
        assert(sorted[x] <= sorted[y]);
        lemma_key_order(kb, kt, szl, gt, cnt, og[x], og[y]);
    }
    assert forall|x: int, y: int| 0 <= x < out.len() && 0 <= y < out.len() && x != y implies out[x] != out[y] by {
        assert(present(cnt, og[x]) && present(cnt, og[y]));
        if out[x] == out[y] {
            lemma_orow_injective(kb, kt, szl, gt, cnt, og[x], og[y]);
            assert(sorted[x] == sorted[y]);
        }
    }
    assert forall|row: Row| #[trigger] out.contains(row) <==> exists|g: int| #[trigger] present(cnt, g)
        && row == orow(kb, kt, szl, gt, cnt, g) by {
        if out.contains(row) {
            let x = choose|x: int| 0 <= x < out.len() && out[x] == row;
            assert(present(cnt, og[x]));
        }
        if exists|g: int| #[trigger] present(cnt, g) && row == orow(kb, kt, szl, gt, cnt, g) {
            let g = choose|g: int| #[trigger] present(cnt, g) && row == orow(kb, kt, szl, gt, cnt, g);
            assert(gs.contains(g));
            let jg = choose|jg: int| 0 <= jg < gs.len() && gs[jg] == g;
            assert(present(cnt, gs[jg]));
            let kg = keys0[jg];
            keys0.to_multiset_ensures();
            sorted.to_multiset_ensures();
            assert(keys0.to_multiset().count(kg) > 0);
            assert(sorted.contains(kg));
            let x = choose|x: int| 0 <= x < sorted.len() && sorted[x] == kg;
            assert(present(cnt, og[x]));
            lemma_skey(cnt, og[x]);
            lemma_skey(cnt, g);
            assert(og[x] == g);
            assert(out[x] == row);
        }
    }
}

/// One more range's groups appended to the groups of the sorted keys before it.
proof fn lemma_og_step(ss: Seq<u64>, og: Seq<int>, og2: Seq<int>, cnt: Seq<u64>, lo: int)
    requires emit_rows(ss, 0, og, cnt), emit_rows(ss, lo, og2, cnt), og.len() == lo,
    ensures emit_rows(ss, 0, og + og2, cnt),
{
    let og1 = og + og2;
    assert forall|x: int| 0 <= x < og1.len() implies #[trigger] present(cnt, og1[x]) && ss[0 + x] == skey(cnt, og1[x]) by {
        if x < og.len() {
            assert(og1[x] == og[x]);
            assert(present(cnt, og[x]));
        } else {
            let y = x - og.len();
            assert(og1[x] == og2[y]);
            assert(present(cnt, og2[y]));
            assert(lo + y == x);
        }
    }
}

/// The result columns: the rows of the present groups, sorted by the ORDER BY keys, without duplicates.
pub fn build_output(bd: &Arc<KeyList>, td: &Arc<KeyList>, bord: &Arc<Vec<usize>>, tord: &Arc<Vec<usize>>, szl: &Vec<i64>,
    tab: &Arc<Vec<u64>>, dense: bool, pres: Vec<u64>, Ghost(kb): Ghost<Seq<Seq<u8>>>, Ghost(kt): Ghost<Seq<Seq<u8>>>,
    Ghost(gt): Ghost<Seq<u64>>, Ghost(cnt): Ghost<Seq<u64>>, workers: usize, dispatch: &mut Dispatch) -> (r: ResultColumns)
    requires
        bd.wf(), td.wf(), views_ok(**bd, **td, bord@, tord@, kb, kt), tables_ok(kb, kt, szl@, gt, cnt), gt_tab(gt, tab@, dense),
        pres_part(pres@, cnt, 0), 1 <= workers <= MAX_WORKERS,
        cnt.len() * bd.kbytes@.len() <= usize::MAX, cnt.len() * td.kbytes@.len() <= usize::MAX,
    ensures ({
        let out = columns_view(r);
        &&& columns_wf(r)
        &&& out.no_duplicates()
        &&& sorted_by(order_keys(), out)
        &&& forall|row: Row| #[trigger] out.contains(row) <==> exists|g: int| #[trigger] present(cnt, g)
            && row == orow(kb, kt, szl@, gt, cnt, g)
    }),
{
    let ghost p0 = pres@;
    let ghost gs = Seq::new(p0.len(), |i: int| pgid(p0, i));
    let ghost keys0 = pkeys(p0, cnt, 0, p0.len() as int);
    proof { lemma_pres_gids(p0, cnt); }
    let pres = Arc::new(pres);
    let sorted = sorted_keys(&pres, workers, dispatch, Ghost(cnt));
    let n = sorted.len();
    proof {
        sorted@.to_multiset_ensures();
        keys0.to_multiset_ensures();
        assert(n == keys0.len());
        assert forall|x: int| 0 <= x < gs.len() implies #[trigger] present(cnt, gs[x]) && keys0[x] == skey(cnt, gs[x]) by {}
    }
    // The keys are distinct, so the sorted keys are too.
    proof {
        assert forall|i: int, j: int| 0 <= i < j < keys0.len() implies keys0[i] != keys0[j] by {
            assert(present(cnt, gs[i]) && present(cnt, gs[j]));
            lemma_skey(cnt, gs[i]);
            lemma_skey(cnt, gs[j]);
        }
        keys0.lemma_multiset_has_no_duplicates();
        sorted@.lemma_multiset_has_no_duplicates_conv();
    }
    // Every sorted key is the key of a present group.
    let ghost ss = sorted@;
    let ghost (kbn, ktn) = (bd.kbytes@.len() as int, td.kbytes@.len() as int);
    proof {
        assert(n <= cnt.len()) by {
            assert(n == keys0.len());
        }
        assert forall|x: int| 0 <= x < n implies #[trigger] kp(ss[x], cnt) by {
            sorted@.to_multiset_ensures();
            keys0.to_multiset_ensures();
            let k = ss[x];
            assert(sorted@.contains(k));
            assert(keys0.to_multiset().count(k) > 0);
            assert(keys0.contains(k));
            let j = choose|j: int| 0 <= j < keys0.len() && keys0[j] == k;
            assert(present(cnt, gs[j]));
        }
    }
    // The rows of ranges of the sorted keys, in parallel.
    let sorted = Arc::new(sorted);
    let szla = Arc::new(copy_i64(szl));
    let rgs: Vec<(usize, usize)> = if n == 0 { Vec::new() } else { split_ranges(n, if n < 16384 { 1 } else { workers }) };
    let mut tasks: Vec<EmitTask> = Vec::new();
    let mut t: usize = 0;
    while t < rgs.len()
        invariant
            n >= 1 ==> covers(rgs@, n as int), n == 0 ==> rgs@.len() == 0, n == ss.len(), n <= cnt.len(),
            t <= rgs@.len(), tasks@.len() == t, sorted@ == ss,
            bd.wf(), td.wf(), views_ok(**bd, **td, bord@, tord@, kb, kt), bd.kbytes@.len() == kbn, td.kbytes@.len() == ktn,
            szla@ == szl@, tables_ok(kb, kt, szl@, gt, cnt), gt_tab(gt, tab@, dense),
            forall|x: int| 0 <= x < n ==> #[trigger] kp(ss[x], cnt),
            cnt.len() * kbn <= usize::MAX, cnt.len() * ktn <= usize::MAX,
            forall|x: int| 0 <= x < t ==> (#[trigger] tasks@[x]).lo == rgs@[x].0 && tasks@[x].hi == rgs@[x].1 && tasks@[x].pre()
                && tasks@[x].sorted@ == ss && tasks@[x].kb@ == kb && tasks@[x].kt@ == kt
                && tasks@[x].bd.kbytes@.len() == kbn && tasks@[x].td.kbytes@.len() == ktn && tasks@[x].szl@ == szl@
                && tasks@[x].gt@ == gt && tasks@[x].cnt@ == cnt,
        decreases rgs@.len() - t,
    {
        proof { lemma_in_bounds(rgs@, n as int, t as int); }
        let task = EmitTask { lo: rgs[t].0, hi: rgs[t].1, sorted: sorted.clone(), bd: bd.clone(), td: td.clone(),
            bord: bord.clone(), tord: tord.clone(), szl: szla.clone(), tab: tab.clone(), dense, kb: Ghost(kb), kt: Ghost(kt),
            gt: Ghost(gt), cnt: Ghost(cnt) };
        proof {
            assert forall|x: int| task.lo <= x < task.hi implies #[trigger] kp(task.sorted@[x], cnt) by {
                assert(kp(ss[x], cnt));
            }
        }
        tasks.push(task);
        t = t + 1;
    }
    let ghost tv = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { return ResultColumns { rows: 0, columns: Vec::new() }; },
    };
    let nr = outs.len();
    proof {
        assert forall|x: int| 0 <= x < nr implies emitted(kb, kt, szl@, gt, cnt, (#[trigger] outs@[x]).bo@, outs@[x].bb@, outs@[x].to@,
            outs@[x].tb@, outs@[x].sz@, outs@[x].cn@, outs@[x].og@) && outs@[x].og@.len() == rgs@[x].1 - rgs@[x].0
            && emit_rows(ss, rgs@[x].0 as int, outs@[x].og@, cnt)
            && outs@[x].bb@.len() <= (rgs@[x].1 - rgs@[x].0) * kbn && outs@[x].tb@.len() <= (rgs@[x].1 - rgs@[x].0) * ktn by {
            assert(tv[x].post(outs@[x]));
        }
    }
    // The ranges' columns, one after the other, into vectors of the total sizes.
    let mut nbb: usize = 0;
    let mut ntb: usize = 0;
    let mut t: usize = 0;
    while t < nr
        invariant nr == outs@.len(), t <= nr,
        decreases nr - t,
    {
        let (x, y) = (outs[t].bb.len(), outs[t].tb.len());
        nbb = if nbb <= usize::MAX - x { nbb + x } else { usize::MAX };
        ntb = if ntb <= usize::MAX - y { ntb + y } else { usize::MAX };
        t = t + 1;
    }
    let n1 = if n < usize::MAX { n + 1 } else { n };
    let mut bo: Vec<usize> = Vec::with_capacity(n1);
    bo.push(0);
    let mut bb: Vec<u8> = Vec::with_capacity(nbb);
    let mut to: Vec<usize> = Vec::with_capacity(n1);
    to.push(0);
    let mut tb: Vec<u8> = Vec::with_capacity(ntb);
    let mut sz: Vec<i64> = Vec::with_capacity(n);
    let mut cn: Vec<i64> = Vec::with_capacity(n);
    proof {
        assert(bo@ =~= seq![0usize]);
        assert(to@ =~= seq![0usize]);
    }
    let ghost mut og: Seq<int> = Seq::empty();
    let mut pos: usize = 0;
    let mut t: usize = 0;
    while t < nr
        invariant
            n >= 1 ==> covers(rgs@, n as int), n == 0 ==> rgs@.len() == 0, n == ss.len(), n <= cnt.len(), nr == rgs@.len(),
            nr == outs@.len(), t <= nr,
            cnt.len() * kbn <= usize::MAX, cnt.len() * ktn <= usize::MAX, kbn >= 0, ktn >= 0,
            forall|x: int| 0 <= x < nr ==> emitted(kb, kt, szl@, gt, cnt, (#[trigger] outs@[x]).bo@, outs@[x].bb@, outs@[x].to@,
                outs@[x].tb@, outs@[x].sz@, outs@[x].cn@, outs@[x].og@) && outs@[x].og@.len() == rgs@[x].1 - rgs@[x].0
                && emit_rows(ss, rgs@[x].0 as int, outs@[x].og@, cnt)
                && outs@[x].bb@.len() <= (rgs@[x].1 - rgs@[x].0) * kbn && outs@[x].tb@.len() <= (rgs@[x].1 - rgs@[x].0) * ktn,
            emitted(kb, kt, szl@, gt, cnt, bo@, bb@, to@, tb@, sz@, cn@, og),
            og.len() == pos, pos == if t == 0 { 0 } else { rgs@[t - 1].1 as int }, pos <= n,
            emit_rows(ss, 0, og, cnt),
            bb@.len() <= pos * kbn, tb@.len() <= pos * ktn,
        decreases nr - t,
    {
        proof {
            lemma_in_bounds(rgs@, n as int, t as int);
            if t > 0 { assert(rgs@[t - 1].1 == rgs@[t as int].0); }
        }
        let e = &outs[t];
        let ghost (bo0, bb0, to0, tb0, sz0, cn0) = (bo@, bb@, to@, tb@, sz@, cn@);
        let ghost (lo, hi) = (rgs@[t as int].0 as int, rgs@[t as int].1 as int);
        proof {
            lemma_offs(kb, kt, szl@, gt, cnt, e.bo@, e.bb@, e.to@, e.tb@, e.sz@, e.cn@, e.og@);
            assert(pos * kbn + (hi - lo) * kbn == hi * kbn) by (nonlinear_arith) requires pos == lo;
            assert(pos * ktn + (hi - lo) * ktn == hi * ktn) by (nonlinear_arith) requires pos == lo;
            assert(hi * kbn <= cnt.len() * kbn) by (nonlinear_arith) requires hi <= cnt.len(), kbn >= 0;
            assert(hi * ktn <= cnt.len() * ktn) by (nonlinear_arith) requires hi <= cnt.len(), ktn >= 0;
        }
        append_text(&mut bo, &mut bb, &e.bo, &e.bb);
        append_text(&mut to, &mut tb, &e.to, &e.tb);
        append_ints(&mut sz, &e.sz);
        append_ints(&mut cn, &e.cn);
        proof {
            let og2 = e.og@;
            lemma_concat(kb, kt, szl@, gt, cnt, bo0, bb0, to0, tb0, sz0, cn0, og, e.bo@, e.bb@, e.to@, e.tb@, e.sz@, e.cn@, og2,
                bo@, bb@, to@, tb@, sz@, cn@);
            let og1 = og + og2;
            lemma_og_step(ss, og, og2, cnt, lo);
            og = og1;
        }
        pos = rgs[t].1;
        t = t + 1;
    }
    proof {
        if n >= 1 { assert(rgs@[rgs@.len() - 1].1 == n); }
        assert forall|x: int| 0 <= x < og.len() implies #[trigger] present(cnt, og[x]) && ss[x] == skey(cnt, og[x]) by {
            assert(present(cnt, og[x]));
            assert(0 + x == x);
        }
    }
    let ghost (gbo, gbb, gto, gtb, gsz, gcn) = (bo@, bb@, to@, tb@, sz@, cn@);
    let mut cols: Vec<ResultColumn> = Vec::new();
    cols.push(ResultColumn::Text { offsets: bo, bytes: bb });
    cols.push(ResultColumn::Text { offsets: to, bytes: tb });
    cols.push(ResultColumn::Int(sz));
    cols.push(ResultColumn::Int(cn));
    let r = ResultColumns { rows: n, columns: cols };
    proof {
        lemma_columns(r, kb, kt, szl@, gt, cnt, ss, keys0, gs, og, gbo, gbb, gto, gtb, gsz, gcn);
    }
    r
}

} // verus!
