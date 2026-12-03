//! The statement's answer from the body's rows: sorted by the ORDER BY keys (a full sort, or a top-k selection under a
//! LIMIT), sliced by OFFSET and LIMIT, as result rows.
//!
//! Rows are never moved: a vector of row indices of the materialized relation is ordered instead. The comparator
//! `rows_cmp` is proved equal to `spec::order::keys_cmp` on the rows. On the body's rows `keys_cmp` is antisymmetric
//! and transitive (`total_on`, from the key families of a well-typed statement), which is all the merge sort and
//! the top-k selection need. The sorted indices, viewed as rows, are a sorted permutation of the body's rows, so
//! their OFFSET/LIMIT slice is an allowed answer (`engine_link::bag::lemma_bag_eq_ordered`).
use vstd::prelude::*;
use vstd::multiset::Multiset;
use vstd::seq_lib::*;
use crate::spec::value::*;
use crate::spec::ast::{OrderKey, OrderedQuery};
use crate::spec::order::*;
use crate::spec::typing::db_wf;
use crate::schema::schema_spec;
use crate::exec::ast::*;
use crate::exec::value::*;
use crate::link::query::view_rows;
use crate::bridge::order::{keys_ok, all_keys_ok, lemma_keys_cmp_antisym, lemma_keys_cmp_trans, lemma_compare_range};
use crate::engine_link::bag::{lemma_bag_contains, lemma_map_bag, lemma_bag_eq_ordered};
use crate::engine_link::topk::lemma_body_keys_ok;
use crate::gendb_entry::{outcome_ok, supported, Answer};
use crate::gendb_entry::runtime::QueryError;
use crate::agent::values::sql_values::*;
use crate::agent::relations::inputs_and_tuples::*;

verus! {

broadcast use vstd::seq_lib::group_to_multiset_ensures;

// ------------------------------------------------------------------------------------ comparing rows of `m`

pub open spec fn icmp<'a>(m: &MRel<'a>, keys: Seq<OrderKey>, a: usize, b: usize) -> int {
    keys_cmp(keys, mrel_row(m, a as int), mrel_row(m, b as int))
}

#[verifier::opaque]
pub open spec fn total_on<'a>(m: &MRel<'a>, keys: Seq<OrderKey>) -> bool {
    &&& forall|a: usize, b: usize| a < m.len && b < m.len ==> #[trigger] icmp(m, keys, a, b) == -icmp(m, keys, b, a)
    &&& forall|a: usize, b: usize, c: usize|
        #![trigger icmp(m, keys, a, b), icmp(m, keys, b, c)]
        a < m.len && b < m.len && c < m.len && icmp(m, keys, a, b) <= 0 && icmp(m, keys, b, c) <= 0
            ==> icmp(m, keys, a, c) <= 0
}

proof fn lemma_antisym<'a>(m: &MRel<'a>, keys: Seq<OrderKey>, a: usize, b: usize)
    requires total_on(m, keys), a < m.len, b < m.len,
    ensures icmp(m, keys, a, b) == -icmp(m, keys, b, a),
{
    reveal(total_on);
}

proof fn lemma_trans<'a>(m: &MRel<'a>, keys: Seq<OrderKey>, a: usize, b: usize, c: usize)
    requires total_on(m, keys), a < m.len, b < m.len, c < m.len, icmp(m, keys, a, b) <= 0, icmp(m, keys, b, c) <= 0,
    ensures icmp(m, keys, a, c) <= 0,
{
    reveal(total_on);
}

pub open spec fn idx_in(s: Seq<usize>, n: int) -> bool {
    forall|i: int| #![trigger s[i]] 0 <= i < s.len() ==> (s[i] as int) < n
}

pub open spec fn ix_rows<'a>(m: &MRel<'a>, s: Seq<usize>) -> Seq<Row> {
    s.map_values(|i: usize| mrel_row(m, i as int))
}

/// The rows of `m` have the key families of the body's rows, so `keys_cmp` is a total preorder on them.
proof fn lemma_rows_total<'a>(db: Database, oq: OrderedQuery, m: &MRel<'a>)
    requires
        db.schema == schema_spec(),
        db_wf(db),
        crate::spec::typing::wf_ordered(schema_spec(), oq),
        bag_ok(db, Seq::empty(), oq.body, mrel_rows(m)),
    ensures total_on(m, oq.keys),
{
    reveal(total_on);
    let keys = oq.keys;
    let fams = lemma_body_keys_ok(db, oq);
    let body = denote_body(db, oq)->Ok_0;
    let rows = mrel_rows(m);
    assert forall|a: usize| a < m.len implies keys_ok(keys, fams, #[trigger] mrel_row(m, a as int)) by {
        let j = lemma_bag_contains(body, rows, a as int);
        assert(rows[a as int] == mrel_row(m, a as int));
        assert(keys_ok(keys, fams, body[j]));
    }
    assert forall|a: usize, b: usize| a < m.len && b < m.len implies #[trigger] icmp(m, keys, a, b) == -icmp(m, keys, b, a) by {
        lemma_keys_cmp_antisym(keys, fams, mrel_row(m, a as int), mrel_row(m, b as int));
    }
    assert forall|a: usize, b: usize, c: usize|
        #![trigger icmp(m, keys, a, b), icmp(m, keys, b, c)]
        a < m.len && b < m.len && c < m.len && icmp(m, keys, a, b) <= 0 && icmp(m, keys, b, c) <= 0
        implies icmp(m, keys, a, c) <= 0 by {
        lemma_keys_cmp_trans(keys, fams, mrel_row(m, a as int), mrel_row(m, b as int), mrel_row(m, c as int));
    }
}

/// The value of row `i` of `m` at an ORDER BY key position (NULL past the row's end, as `key_cmp` reads it).
fn key_sval<'a>(m: &MRel<'a>, col: usize, i: usize) -> (r: SVal<'a>)
    requires mrel_wf(m), i < m.len,
    ensures
        r@ == (if (col as nat) < mrel_row(m, i as int).len() { mrel_row(m, i as int)[col as int] } else { Val::Null }),
{
    if col < m.width { m.cols[col][i] } else { SVal::Null }
}

fn key_cmp_rows<'a>(m: &MRel<'a>, k: &EOrderKey, a: usize, b: usize) -> (r: i8)
    requires mrel_wf(m), a < m.len, b < m.len,
    ensures r as int == key_cmp(view_order_key(*k), mrel_row(m, a as int), mrel_row(m, b as int)),
{
    let x = key_sval(m, k.col, a);
    let y = key_sval(m, k.col, b);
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

fn rows_cmp<'a>(m: &MRel<'a>, keys: &Vec<EOrderKey>, a: usize, b: usize) -> (r: i8)
    requires mrel_wf(m), a < m.len, b < m.len,
    ensures r as int == icmp(m, view_order_keys(keys@), a, b),
{
    let ghost vk = view_order_keys(keys@);
    let ghost ra = mrel_row(m, a as int);
    let ghost rb = mrel_row(m, b as int);
    let n = keys.len();
    let mut i: usize = 0;
    proof {
        assert(vk.skip(0) =~= vk);
    }
    while i < n
        invariant
            n == keys@.len(), i <= n, vk == view_order_keys(keys@), vk.len() == n,
            mrel_wf(m), a < m.len, b < m.len,
            ra == mrel_row(m, a as int), rb == mrel_row(m, b as int),
            keys_cmp(vk, ra, rb) == keys_cmp(vk.skip(i as int), ra, rb),
        decreases n - i,
    {
        let c = key_cmp_rows(m, &keys[i], a, b);
        proof {
            let s = vk.skip(i as int);
            assert(s[0] == view_order_key(keys@[i as int]));
            assert(s.drop_first() =~= vk.skip(i + 1));
        }
        if c != 0 {
            return c;
        }
        i = i + 1;
    }
    proof {
        assert(vk.skip(n as int).len() == 0);
    }
    0
}

// ------------------------------------------------------------------------------------ integer sort keys
//
// When every row's value at an ORDER BY key is an integer, a decimal of one common scale or a date (none NULL), the
// key orders the rows as plain integers do (negated for a descending key). The sort and the top-k selection then
// compare those integers (`ks_cmp`) instead of the values (`rows_cmp`): the same result, a cheaper comparison.

/// The value `v` of a key is a number or date of kind `tag` (0 integer, 1 decimal of scale `sc`, 2 date) whose
/// integer, negated for a descending key, is `x`.
pub open spec fn kint_val(desc: bool, v: Val, tag: u8, sc: u32, x: i128) -> bool {
    match v {
        Val::Int(y) => tag == 0 && x as int == (if desc { -y } else { y }),
        Val::Num { coeff, scale } => tag == 1 && scale == sc as nat && x as int == (if desc { -coeff } else { coeff }),
        Val::Date(d) => tag == 2 && x as int == (if desc { -d } else { d }),
        _ => false,
    }
}

pub open spec fn kcol_ok<'a>(m: &MRel<'a>, k: OrderKey, ks: Seq<i128>) -> bool {
    &&& ks.len() == m.len
    &&& forall|a: int, b: int| #![trigger ks[a], ks[b]] 0 <= a < m.len && 0 <= b < m.len ==>
        key_cmp(k, mrel_row(m, a), mrel_row(m, b)) == crate::spec::numeric::sign(ks[a] - ks[b])
}

/// Integer keys for every ORDER BY key, or none (fewer vectors than keys: the rows are compared).
pub open spec fn kss_ok<'a>(m: &MRel<'a>, keys: Seq<OrderKey>, kss: Seq<Vec<i128>>) -> bool {
    kss.len() == keys.len() ==> forall|i: int| 0 <= i < keys.len() ==> kcol_ok(m, #[trigger] keys[i], kss[i]@)
}

proof fn lemma_kint_cmp(k: OrderKey, ra: Row, rb: Row, tag: u8, sc: u32, xa: i128, xb: i128)
    requires
        k.col < ra.len(), k.col < rb.len(),
        kint_val(k.desc, ra[k.col as int], tag, sc, xa),
        kint_val(k.desc, rb[k.col as int], tag, sc, xb),
    ensures key_cmp(k, ra, rb) == crate::spec::numeric::sign(xa - xb),
{
    let a = ra[k.col as int];
    let b = rb[k.col as int];
    match (a, b) {
        (Val::Num { coeff: c1, scale: s1 }, Val::Num { coeff: c2, scale: s2 }) => {
            assert(s1 == s2);
            assert(crate::spec::numeric::pow10(0) == 1);
            assert(crate::spec::numeric::max_nat(s1, s2) == s1);
            assert(crate::spec::numeric::align(c1, s1, s1) == c1);
            assert(crate::spec::numeric::align(c2, s2, s1) == c2);
            assert(crate::spec::numeric::num_sub_coeff(c1, s1, c2, s2) == c1 - c2);
        },
        _ => {},
    }
}

/// Integer keys of key `k` over the rows of `m`: `None` unless every value is an integer, a decimal of one scale or a
/// date (none NULL).
fn key_ints<'a>(m: &MRel<'a>, k: &EOrderKey) -> (r: Option<Vec<i128>>)
    requires mrel_wf(m),
    ensures r matches Some(ks) ==> kcol_ok(m, view_order_key(*k), ks@),
{
    let n = m.len;
    let c = k.col;
    if c >= m.width || n == 0 {
        return None;
    }
    let col: &Vec<SVal<'a>> = &m.cols[c];
    let (tag, sc): (u8, u32) = match col[0] {
        SVal::Int(_) => (0, 0),
        SVal::Num(_, s) => (1, s),
        SVal::Date(_) => (2, 0),
        _ => { return None; },
    };
    let desc = k.desc;
    let mut ks: Vec<i128> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            mrel_wf(m), n == m.len, c < m.width, col@ == m.cols@[c as int]@, desc == k.desc,
            i <= n, ks@.len() == i,
            forall|t: int| 0 <= t < i ==> kint_val(desc, #[trigger] col@[t]@, tag, sc, ks@[t]),
        decreases n - i,
    {
        let x: i128 = match col[i] {
            SVal::Int(y) => {
                if tag != 0 {
                    return None;
                }
                if desc { -(y as i128) } else { y as i128 }
            },
            SVal::Num(cf, s) => {
                if tag != 1 || s != sc || cf == i128::MIN {
                    return None;
                }
                if desc { -cf } else { cf }
            },
            SVal::Date(d) => {
                if tag != 2 {
                    return None;
                }
                if desc { -(d as i128) } else { d as i128 }
            },
            _ => { return None; },
        };
        ks.push(x);
        i = i + 1;
    }
    proof {
        let vk = view_order_key(*k);
        assert forall|a: int, b: int| #![trigger ks@[a], ks@[b]] 0 <= a < n && 0 <= b < n implies
            key_cmp(vk, mrel_row(m, a), mrel_row(m, b)) == crate::spec::numeric::sign(ks@[a] - ks@[b]) by {
            assert(mrel_row(m, a)[c as int] == col@[a]@);
            assert(mrel_row(m, b)[c as int] == col@[b]@);
            assert(kint_val(desc, col@[a]@, tag, sc, ks@[a]));
            assert(kint_val(desc, col@[b]@, tag, sc, ks@[b]));
            lemma_kint_cmp(vk, mrel_row(m, a), mrel_row(m, b), tag, sc, ks@[a], ks@[b]);
        }
    }
    Some(ks)
}

/// Integer keys for every ORDER BY key, or none (an empty vector) when some key's values do not qualify.
pub fn fast_keys<'a>(m: &MRel<'a>, keys: &Vec<EOrderKey>) -> (kss: Vec<Vec<i128>>)
    requires mrel_wf(m),
    ensures kss_ok(m, view_order_keys(keys@), kss@),
{
    let ghost vk = view_order_keys(keys@);
    let nk = keys.len();
    let mut kss: Vec<Vec<i128>> = Vec::new();
    let mut i: usize = 0;
    while i < nk
        invariant
            mrel_wf(m), nk == keys@.len(), vk == view_order_keys(keys@), i <= nk, kss@.len() == i,
            forall|j: int| 0 <= j < i ==> kcol_ok(m, #[trigger] vk[j], kss@[j]@),
        decreases nk - i,
    {
        match key_ints(m, &keys[i]) {
            Some(ks) => {
                proof {
                    assert(vk[i as int] == view_order_key(keys@[i as int]));
                }
                kss.push(ks);
            },
            None => {
                let e: Vec<Vec<i128>> = Vec::new();
                proof {
                    assert(e@.len() == 0);
                }
                return e;
            },
        }
        i = i + 1;
    }
    kss
}

fn ks_cmp<'a>(m: &MRel<'a>, keys: &Vec<EOrderKey>, kss: &Vec<Vec<i128>>, a: usize, b: usize) -> (r: i8)
    requires
        mrel_wf(m), a < m.len, b < m.len,
        kss@.len() == keys@.len(),
        kss_ok(m, view_order_keys(keys@), kss@),
    ensures r as int == icmp(m, view_order_keys(keys@), a, b),
{
    let ghost vk = view_order_keys(keys@);
    let ghost ra = mrel_row(m, a as int);
    let ghost rb = mrel_row(m, b as int);
    let n = keys.len();
    let mut i: usize = 0;
    proof {
        assert(vk.skip(0) =~= vk);
    }
    while i < n
        invariant
            n == keys@.len(), i <= n, vk == view_order_keys(keys@), vk.len() == n, kss@.len() == n,
            kss_ok(m, vk, kss@),
            mrel_wf(m), a < m.len, b < m.len,
            ra == mrel_row(m, a as int), rb == mrel_row(m, b as int),
            keys_cmp(vk, ra, rb) == keys_cmp(vk.skip(i as int), ra, rb),
        decreases n - i,
    {
        let ks = &kss[i];
        proof {
            assert(kcol_ok(m, vk[i as int], kss@[i as int]@));
        }
        let x = ks[a];
        let y = ks[b];
        let c: i8 = if x < y { -1 } else if x > y { 1 } else { 0 };
        proof {
            let s = vk.skip(i as int);
            assert(key_cmp(vk[i as int], ra, rb) == crate::spec::numeric::sign(ks@[a as int] - ks@[b as int]));
            assert(s[0] == vk[i as int]);
            assert(s.drop_first() =~= vk.skip(i + 1));
        }
        if c != 0 {
            return c;
        }
        i = i + 1;
    }
    proof {
        assert(vk.skip(n as int).len() == 0);
    }
    0
}

fn cmp_rows<'a>(m: &MRel<'a>, keys: &Vec<EOrderKey>, kss: &Vec<Vec<i128>>, a: usize, b: usize) -> (r: i8)
    requires mrel_wf(m), a < m.len, b < m.len, kss_ok(m, view_order_keys(keys@), kss@),
    ensures r as int == icmp(m, view_order_keys(keys@), a, b),
{
    if kss.len() == keys.len() {
        ks_cmp(m, keys, kss, a, b)
    } else {
        rows_cmp(m, keys, a, b)
    }
}

// ------------------------------------------------------------------------------------- merge sort of indices

pub open spec fn asorted<'a>(m: &MRel<'a>, keys: Seq<OrderKey>, s: Seq<usize>) -> bool {
    forall|i: int| #![trigger s[i]] 0 <= i < s.len() - 1 ==> icmp(m, keys, s[i], s[i + 1]) <= 0
}

proof fn lemma_asorted_push<'a>(m: &MRel<'a>, keys: Seq<OrderKey>, s: Seq<usize>, x: usize)
    requires asorted(m, keys, s), s.len() > 0 ==> icmp(m, keys, s.last(), x) <= 0,
    ensures asorted(m, keys, s.push(x)),
{
    let t = s.push(x);
    assert forall|i: int| 0 <= i < t.len() - 1 implies icmp(m, keys, #[trigger] t[i], t[i + 1]) <= 0 by {
        assert(t[i] == s[i]);
        if i + 1 < s.len() {
            assert(t[i + 1] == s[i + 1]);
        } else {
            assert(t[i + 1] == x);
        }
    }
}

proof fn lemma_asorted_at<'a>(m: &MRel<'a>, keys: Seq<OrderKey>, s: Seq<usize>, lo: int, hi: int, a: int)
    requires 0 <= lo <= a, a + 1 < hi <= s.len(), asorted(m, keys, s.subrange(lo, hi)),
    ensures icmp(m, keys, s[a], s[a + 1]) <= 0,
{
    let g = s.subrange(lo, hi);
    assert(g[a - lo] == s[a] && g[a - lo + 1] == s[a + 1]);
}

proof fn lemma_seg_push(s: Seq<usize>, lo: int, hi: int)
    requires 0 <= lo <= hi < s.len(),
    ensures s.subrange(lo, hi + 1) == s.subrange(lo, hi).push(s[hi]),
{
    assert(s.subrange(lo, hi + 1) =~= s.subrange(lo, hi).push(s[hi]));
}

proof fn lemma_seg_concat(s: Seq<usize>, lo: int, mid: int, hi: int)
    requires 0 <= lo <= mid <= hi <= s.len(),
    ensures
        s.subrange(lo, hi) == s.subrange(lo, mid) + s.subrange(mid, hi),
        s.subrange(lo, hi).to_multiset() == s.subrange(lo, mid).to_multiset().add(s.subrange(mid, hi).to_multiset()),
{
    assert(s.subrange(lo, hi) =~= s.subrange(lo, mid) + s.subrange(mid, hi));
    lemma_multiset_commutative(s.subrange(lo, mid), s.subrange(mid, hi));
}

/// The merge state after `k - lo` steps: `dst[lo .. k]` is ordered, a permutation of `src[lo .. i]` and
/// `src[mid .. j]`, its last row is not after either head still to come, and other slots are unchanged.
pub open spec fn merge_inv<'a>(m: &MRel<'a>, keys: Seq<OrderKey>, src: Seq<usize>, dst: Seq<usize>, old_dst: Seq<usize>,
    lo: int, mid: int, hi: int, i: int, j: int, k: int) -> bool
{
    &&& 0 <= lo <= i <= mid <= j <= hi <= src.len() && dst.len() == src.len() && old_dst.len() == src.len()
    &&& k == lo + (i - lo) + (j - mid)
    &&& idx_in(src, m.len as int)
    &&& asorted(m, keys, src.subrange(lo, mid)) && asorted(m, keys, src.subrange(mid, hi))
    &&& asorted(m, keys, dst.subrange(lo, k))
    &&& dst.subrange(lo, k).to_multiset() == src.subrange(lo, i).to_multiset().add(src.subrange(mid, j).to_multiset())
    &&& k > lo ==> (i < mid ==> icmp(m, keys, dst[k - 1], src[i]) <= 0) && (j < hi ==> icmp(m, keys, dst[k - 1], src[j]) <= 0)
    &&& forall|x: int| #![trigger dst[x]] lo <= x < k ==> (dst[x] as int) < m.len
    &&& forall|x: int| 0 <= x < dst.len() && !(lo <= x < hi) ==> #[trigger] dst[x] == old_dst[x]
}

proof fn lemma_merge_step<'a>(m: &MRel<'a>, keys: Seq<OrderKey>, src: Seq<usize>, d0: Seq<usize>, d1: Seq<usize>,
    old_dst: Seq<usize>, lo: int, mid: int, hi: int, i: int, j: int, k: int, left: bool)
    requires
        merge_inv(m, keys, src, d0, old_dst, lo, mid, hi, i, j, k),
        left ==> i < mid && (j < hi ==> icmp(m, keys, src[i], src[j]) <= 0),
        !left ==> j < hi && (i < mid ==> icmp(m, keys, src[j], src[i]) <= 0),
        d1 == d0.update(k, if left { src[i] } else { src[j] }),
    ensures
        left ==> merge_inv(m, keys, src, d1, old_dst, lo, mid, hi, i + 1, j, k + 1),
        !left ==> merge_inv(m, keys, src, d1, old_dst, lo, mid, hi, i, j + 1, k + 1),
{
    let x = if left { src[i] } else { src[j] };
    assert(k < hi);
    lemma_seg_push(d1, lo, k);
    assert(d1.subrange(lo, k) =~= d0.subrange(lo, k));
    if k > lo {
        assert(d0.subrange(lo, k).last() == d0[k - 1]);
    }
    lemma_asorted_push(m, keys, d0.subrange(lo, k), x);
    assert(d1[k] == x);
    assert(src[i] == src[i]);
    assert forall|y: int| 0 <= y < d1.len() && !(lo <= y < hi) implies #[trigger] d1[y] == old_dst[y] by {
        assert(d1[y] == d0[y]);
    }
    assert forall|y: int| #![trigger d1[y]] lo <= y < k + 1 implies (d1[y] as int) < m.len by {
        if y < k {
            assert(d1[y] == d0[y]);
        }
    }
    if left {
        lemma_seg_push(src, lo, i);
        if i + 1 < mid {
            lemma_asorted_at(m, keys, src, lo, mid, i);
        }
        assert(d1.subrange(lo, k + 1).to_multiset() =~= src.subrange(lo, i + 1).to_multiset().add(src.subrange(mid, j).to_multiset()));
    } else {
        lemma_seg_push(src, mid, j);
        if j + 1 < hi {
            lemma_asorted_at(m, keys, src, mid, hi, j);
        }
        assert(d1.subrange(lo, k + 1).to_multiset() =~= src.subrange(lo, i).to_multiset().add(src.subrange(mid, j + 1).to_multiset()));
    }
}

#[verifier::spinoff_prover]
fn merge_into<'a>(m: &MRel<'a>, keys: &Vec<EOrderKey>, kss: &Vec<Vec<i128>>, src: &Vec<usize>, lo: usize, mid: usize, hi: usize, dst: &mut Vec<usize>)
    requires
        mrel_wf(m), total_on(m, view_order_keys(keys@)), idx_in(src@, m.len as int), kss_ok(m, view_order_keys(keys@), kss@),
        lo <= mid <= hi <= src@.len(), old(dst)@.len() == src@.len(),
        asorted(m, view_order_keys(keys@), src@.subrange(lo as int, mid as int)),
        asorted(m, view_order_keys(keys@), src@.subrange(mid as int, hi as int)),
    ensures
        final(dst)@.len() == old(dst)@.len(),
        asorted(m, view_order_keys(keys@), final(dst)@.subrange(lo as int, hi as int)),
        final(dst)@.subrange(lo as int, hi as int).to_multiset() == src@.subrange(lo as int, hi as int).to_multiset(),
        forall|x: int| #![trigger final(dst)@[x]] lo <= x < hi ==> (final(dst)@[x] as int) < m.len,
        forall|x: int| 0 <= x < final(dst)@.len() && !(lo <= x < hi) ==> #[trigger] final(dst)@[x] == old(dst)@[x],
{
    let ghost vk = view_order_keys(keys@);
    let mut i = lo;
    let mut j = mid;
    let mut k = lo;
    proof {
        let e = Seq::<usize>::empty();
        assert(dst@.subrange(lo as int, lo as int) =~= e);
        assert(src@.subrange(lo as int, lo as int) =~= e);
        assert(src@.subrange(mid as int, mid as int) =~= e);
        assert(e.to_multiset() =~= Multiset::empty());
        assert(Multiset::<usize>::empty().add(Multiset::empty()) =~= Multiset::empty());
    }
    while i < mid && j < hi
        invariant
            mrel_wf(m), total_on(m, vk), vk == view_order_keys(keys@), kss_ok(m, vk, kss@),
            merge_inv(m, vk, src@, dst@, old(dst)@, lo as int, mid as int, hi as int, i as int, j as int, k as int),
        decreases hi - k,
    {
        let ghost d0 = dst@;
        let c = cmp_rows(m, keys, kss, src[i], src[j]);
        let left = c <= 0;
        proof {
            if !left {
                lemma_antisym(m, vk, src@[i as int], src@[j as int]);
            }
        }
        let p = if left { i } else { j };
        dst.set(k, src[p]);
        proof { lemma_merge_step(m, vk, src@, d0, dst@, old(dst)@, lo as int, mid as int, hi as int, i as int, j as int, k as int, left); }
        i = if left { i + 1 } else { i };
        j = if left { j } else { j + 1 };
        k = k + 1;
    }
    while i < mid
        invariant
            merge_inv(m, vk, src@, dst@, old(dst)@, lo as int, mid as int, hi as int, i as int, j as int, k as int),
            i == mid || j == hi,
        decreases mid - i,
    {
        let ghost d0 = dst@;
        dst.set(k, src[i]);
        proof { lemma_merge_step(m, vk, src@, d0, dst@, old(dst)@, lo as int, mid as int, hi as int, i as int, j as int, k as int, true); }
        i = i + 1;
        k = k + 1;
    }
    while j < hi
        invariant
            merge_inv(m, vk, src@, dst@, old(dst)@, lo as int, mid as int, hi as int, i as int, j as int, k as int),
            i == mid,
        decreases hi - j,
    {
        let ghost d0 = dst@;
        dst.set(k, src[j]);
        proof { lemma_merge_step(m, vk, src@, d0, dst@, old(dst)@, lo as int, mid as int, hi as int, i as int, j as int, k as int, false); }
        j = j + 1;
        k = k + 1;
    }
    proof {
        lemma_seg_concat(src@, lo as int, mid as int, hi as int);
    }
}

fn copy_seg(src: &Vec<usize>, lo: usize, hi: usize, dst: &mut Vec<usize>)
    requires lo <= hi <= src@.len(), old(dst)@.len() == src@.len(),
    ensures
        final(dst)@.len() == old(dst)@.len(),
        final(dst)@.subrange(lo as int, hi as int) == src@.subrange(lo as int, hi as int),
        forall|x: int| lo <= x < hi ==> #[trigger] final(dst)@[x] == src@[x],
        forall|x: int| 0 <= x < final(dst)@.len() && !(lo <= x < hi) ==> #[trigger] final(dst)@[x] == old(dst)@[x],
{
    let mut k = lo;
    while k < hi
        invariant
            lo <= k <= hi <= src@.len(), dst@.len() == src@.len(),
            forall|x: int| lo <= x < k ==> #[trigger] dst@[x] == src@[x],
            forall|x: int| 0 <= x < dst@.len() && !(lo <= x < hi) ==> #[trigger] dst@[x] == old(dst)@[x],
        decreases hi - k,
    {
        dst.set(k, src[k]);
        k = k + 1;
    }
    assert(dst@.subrange(lo as int, hi as int) =~= src@.subrange(lo as int, hi as int));
}

/// Sorts the indices `v[lo .. hi]` by the keys, in place (scratch `tmp`; other slots unchanged).
fn msort<'a>(m: &MRel<'a>, keys: &Vec<EOrderKey>, kss: &Vec<Vec<i128>>, v: &mut Vec<usize>, tmp: &mut Vec<usize>, lo: usize, hi: usize)
    requires
        mrel_wf(m), total_on(m, view_order_keys(keys@)), idx_in(old(v)@, m.len as int), kss_ok(m, view_order_keys(keys@), kss@),
        lo <= hi <= old(v)@.len(), old(tmp)@.len() == old(v)@.len(),
    ensures
        final(v)@.len() == old(v)@.len(), final(tmp)@.len() == old(tmp)@.len(),
        idx_in(final(v)@, m.len as int),
        asorted(m, view_order_keys(keys@), final(v)@.subrange(lo as int, hi as int)),
        final(v)@.subrange(lo as int, hi as int).to_multiset() == old(v)@.subrange(lo as int, hi as int).to_multiset(),
        forall|x: int| 0 <= x < final(v)@.len() && !(lo <= x < hi) ==> #[trigger] final(v)@[x] == old(v)@[x],
    decreases hi - lo,
{
    if hi - lo < 2 {
        return;
    }
    let ghost vk = view_order_keys(keys@);
    let ghost v0 = v@;
    let mid = lo + (hi - lo) / 2;
    msort(m, keys, kss, v, tmp, lo, mid);
    let ghost v1 = v@;
    msort(m, keys, kss, v, tmp, mid, hi);
    let ghost v2 = v@;
    proof {
        assert(v2.subrange(lo as int, mid as int) =~= v1.subrange(lo as int, mid as int));
        assert(v1.subrange(mid as int, hi as int) =~= v0.subrange(mid as int, hi as int));
        lemma_seg_concat(v0, lo as int, mid as int, hi as int);
        lemma_seg_concat(v2, lo as int, mid as int, hi as int);
    }
    merge_into(m, keys, kss, v, lo, mid, hi, tmp);
    let ghost t1 = tmp@;
    copy_seg(tmp, lo, hi, v);
    proof {
        assert forall|x: int| #![trigger v@[x]] 0 <= x < v@.len() implies (v@[x] as int) < m.len by {
            if lo <= x < hi {
                assert(v@[x] == t1[x]);
            } else {
                assert(v@[x] == v2[x]);
            }
        }
    }
}

pub proof fn lemma_asorted_pair<'a>(m: &MRel<'a>, keys: Seq<OrderKey>, s: Seq<usize>, i: int, j: int)
    requires total_on(m, keys), idx_in(s, m.len as int), asorted(m, keys, s), 0 <= i < j < s.len(),
    ensures icmp(m, keys, s[i], s[j]) <= 0,
    decreases j - i,
{
    if j > i + 1 {
        lemma_asorted_pair(m, keys, s, i, j - 1);
        assert(icmp(m, keys, s[j - 1], s[j]) <= 0);
        lemma_trans(m, keys, s[i], s[j - 1], s[j]);
    }
}

pub proof fn lemma_asorted_sorted<'a>(m: &MRel<'a>, keys: Seq<OrderKey>, s: Seq<usize>)
    requires total_on(m, keys), idx_in(s, m.len as int), asorted(m, keys, s),
    ensures sorted_by(keys, ix_rows(m, s)),
{
    let p = ix_rows(m, s);
    assert forall|i: int, j: int| 0 <= i < j < p.len() implies keys_cmp(keys, #[trigger] p[i], #[trigger] p[j]) <= 0 by {
        lemma_asorted_pair(m, keys, s, i, j);
    }
}

// ------------------------------------------------------------------------------------------------- top-k

/// The selection state at input position `pos`: `v` is a permutation of `0 .. n`; `v[0 .. b)` are the candidates
/// (at most `2k`), `v[b .. pos)` the discarded rows. Once a threshold row `thr` exists, every candidate is not after
/// it and every discarded row not before it; without a threshold nothing was discarded.
pub open spec fn topk_inv<'a>(m: &MRel<'a>, keys: Seq<OrderKey>, v: Seq<usize>, k: int, b: int, pos: int,
    has_thr: bool, thr: usize) -> bool
{
    &&& v.len() == m.len
    &&& idx_in(v, m.len as int)
    &&& v.to_multiset() == Seq::new(m.len as nat, |x: int| x as usize).to_multiset()
    &&& 1 <= k && 0 <= b <= 2 * k && b <= pos <= v.len()
    &&& has_thr ==> b >= k && thr < m.len
        && (forall|i: int| #![trigger v[i]] 0 <= i < b ==> icmp(m, keys, v[i], thr) <= 0)
        && (forall|i: int| #![trigger v[i]] b <= i < pos ==> icmp(m, keys, thr, v[i]) <= 0)
    &&& !has_thr ==> b == pos
}

proof fn lemma_swap_multiset(s: Seq<usize>, a: int, b: int)
    requires 0 <= a < s.len(), 0 <= b < s.len(),
    ensures s.update(a, s[b]).update(b, s[a]).to_multiset() == s.to_multiset(),
{
    let s1 = s.update(a, s[b]);
    if a == b {
        assert(s1.update(b, s[a]) =~= s);
    } else {
        let ms = s.to_multiset();
        assert(s1.to_multiset() == ms.insert(s[b]).remove(s[a]));
        assert(s1[b] == s[b]);
        assert(s1.update(b, s[a]).to_multiset() == s1.to_multiset().insert(s[a]).remove(s[b]));
        assert(s.contains(s[a]));
        assert(ms.count(s[a]) > 0);
        assert(ms.insert(s[b]).remove(s[a]).insert(s[a]).remove(s[b]) =~= ms);
    }
}

proof fn lemma_candidate<'a>(m: &MRel<'a>, keys: Seq<OrderKey>, v: Seq<usize>, k: int, b: int, pos: int, has_thr: bool, thr: usize)
    requires
        topk_inv(m, keys, v, k, b, pos, has_thr, thr), total_on(m, keys), b < 2 * k, pos < v.len(),
        has_thr ==> icmp(m, keys, thr, v[pos]) > 0,
    ensures topk_inv(m, keys, v.update(b, v[pos]).update(pos, v[b]), k, b + 1, pos + 1, has_thr, thr),
{
    let w = v.update(b, v[pos]).update(pos, v[b]);
    lemma_swap_multiset(v, b, pos);
    assert forall|i: int| #![trigger w[i]] 0 <= i < w.len() implies (w[i] as int) < m.len by {
        if i != pos && i != b {
            assert(w[i] == v[i]);
        }
    }
    if has_thr {
        lemma_antisym(m, keys, thr, v[pos]);
        assert forall|i: int| #![trigger w[i]] 0 <= i < b + 1 implies icmp(m, keys, w[i], thr) <= 0 by {
            if i < b {
                assert(w[i] == v[i]);
            } else {
                assert(w[i] == v[pos]);
            }
        }
        assert forall|i: int| #![trigger w[i]] b + 1 <= i < pos + 1 implies icmp(m, keys, thr, w[i]) <= 0 by {
            if i < pos {
                assert(w[i] == v[i]);
            } else {
                assert(w[i] == v[b]);
            }
        }
    }
}

proof fn lemma_discard<'a>(m: &MRel<'a>, keys: Seq<OrderKey>, v: Seq<usize>, k: int, b: int, pos: int, has_thr: bool, thr: usize)
    requires
        topk_inv(m, keys, v, k, b, pos, has_thr, thr), pos < v.len(), has_thr, icmp(m, keys, thr, v[pos]) <= 0,
    ensures topk_inv(m, keys, v, k, b, pos + 1, has_thr, thr),
{
}

proof fn lemma_sorted_front<'a>(m: &MRel<'a>, v0: Seq<usize>, v1: Seq<usize>, b: int)
    requires
        0 <= b <= v0.len(), v1.len() == v0.len(),
        v1.subrange(0, b).to_multiset() == v0.subrange(0, b).to_multiset(),
        forall|x: int| 0 <= x < v1.len() && !(0 <= x < b) ==> #[trigger] v1[x] == v0[x],
    ensures
        v1.to_multiset() == v0.to_multiset(),
{
    let n = v0.len() as int;
    lemma_seg_concat(v0, 0, b, n);
    lemma_seg_concat(v1, 0, b, n);
    assert(v1.subrange(b, n) =~= v0.subrange(b, n));
    assert(v0.subrange(0, n) =~= v0);
    assert(v1.subrange(0, n) =~= v1);
}

/// Compaction: the `2k` candidates sorted, the first `k` stay candidates and the `k`-th becomes the threshold.
proof fn lemma_compact<'a>(m: &MRel<'a>, keys: Seq<OrderKey>, v0: Seq<usize>, v1: Seq<usize>, k: int, pos: int,
    has_thr: bool, thr: usize)
    requires
        topk_inv(m, keys, v0, k, 2 * k, pos, has_thr, thr), total_on(m, keys),
        v1.len() == v0.len(), idx_in(v1, m.len as int),
        asorted(m, keys, v1.subrange(0, 2 * k)),
        v1.subrange(0, 2 * k).to_multiset() == v0.subrange(0, 2 * k).to_multiset(),
        forall|x: int| 0 <= x < v1.len() && !(0 <= x < 2 * k) ==> #[trigger] v1[x] == v0[x],
    ensures
        topk_inv(m, keys, v1, k, k, pos, true, v1[k - 1]),
{
    let s = v1.subrange(0, 2 * k);
    let t = v1[k - 1];
    lemma_sorted_front(m, v0, v1, 2 * k);
    assert(idx_in(s, m.len as int)) by {
        assert forall|i: int| #![trigger s[i]] 0 <= i < s.len() implies (s[i] as int) < m.len by {
            assert(s[i] == v1[i]);
        }
    }
    assert(s[k - 1] == t);
    lemma_antisym(m, keys, t, t);
    assert forall|i: int| #![trigger v1[i]] 0 <= i < k implies icmp(m, keys, v1[i], t) <= 0 by {
        assert(s[i] == v1[i]);
        if i < k - 1 {
            lemma_asorted_pair(m, keys, s, i, k - 1);
        }
    }
    assert forall|i: int| #![trigger v1[i]] k <= i < pos implies icmp(m, keys, t, v1[i]) <= 0 by {
        if i < 2 * k {
            assert(s[i] == v1[i]);
            lemma_asorted_pair(m, keys, s, k - 1, i);
        } else {
            assert(has_thr);
            assert(v1[i] == v0[i]);
            let j = lemma_bag_contains(v0.subrange(0, 2 * k), s, k - 1);
            assert(v0.subrange(0, 2 * k)[j] == v0[j]);
            assert(icmp(m, keys, v0[j], thr) <= 0);
            assert(icmp(m, keys, thr, v0[i]) <= 0);
            lemma_trans(m, keys, t, thr, v1[i]);
        }
    }
}

proof fn lemma_topk_end<'a>(m: &MRel<'a>, keys: Seq<OrderKey>, v0: Seq<usize>, v1: Seq<usize>, k: int, b: int,
    has_thr: bool, thr: usize)
    requires
        topk_inv(m, keys, v0, k, b, v0.len() as int, has_thr, thr), total_on(m, keys), k < v0.len(),
        v1.len() == v0.len(), idx_in(v1, m.len as int),
        asorted(m, keys, v1.subrange(0, b)),
        v1.subrange(0, b).to_multiset() == v0.subrange(0, b).to_multiset(),
        forall|x: int| 0 <= x < v1.len() && !(0 <= x < b) ==> #[trigger] v1[x] == v0[x],
    ensures
        v1.to_multiset() == Seq::new(m.len as nat, |x: int| x as usize).to_multiset(),
        asorted(m, keys, v1.subrange(0, k)),
        forall|i: int, j: int| #![trigger v1[i], v1[j]] 0 <= i < k <= j < v1.len() ==> icmp(m, keys, v1[i], v1[j]) <= 0,
{
    let n = v0.len() as int;
    let s = v1.subrange(0, b);
    lemma_sorted_front(m, v0, v1, b);
    assert(b >= k);
    assert(idx_in(s, m.len as int)) by {
        assert forall|i: int| #![trigger s[i]] 0 <= i < s.len() implies (s[i] as int) < m.len by {
            assert(s[i] == v1[i]);
        }
    }
    let f = v1.subrange(0, k);
    assert forall|i: int| #![trigger f[i]] 0 <= i < f.len() - 1 implies icmp(m, keys, f[i], f[i + 1]) <= 0 by {
        assert(f[i] == s[i] && f[i + 1] == s[i + 1]);
    }
    assert forall|i: int, j: int| #![trigger v1[i], v1[j]] 0 <= i < k <= j < n implies icmp(m, keys, v1[i], v1[j]) <= 0 by {
        assert(s[i] == v1[i]);
        if j < b {
            assert(s[j] == v1[j]);
            lemma_asorted_pair(m, keys, s, i, j);
        } else {
            assert(has_thr);
            assert(v1[j] == v0[j]);
            let l = lemma_bag_contains(v0.subrange(0, b), s, i);
            assert(v0.subrange(0, b)[l] == v0[l]);
            assert(icmp(m, keys, v0[l], thr) <= 0);
            assert(icmp(m, keys, thr, v0[j]) <= 0);
            lemma_trans(m, keys, v1[i], thr, v1[j]);
        }
    }
}

/// Top-`k` selection over the identity permutation `v`: afterwards `v` is a permutation of `0 .. n` whose first `k`
/// indices are sorted by the keys and none of them after any later index. Candidates are collected in `v[0 .. 2k)`;
/// when that is full it is sorted and cut to `k`, the `k`-th becoming the threshold that later rows must beat
/// (O(n log k) comparisons).
pub fn select_top<'a>(m: &MRel<'a>, keys: &Vec<EOrderKey>, v: &mut Vec<usize>, k: usize)
    requires
        mrel_wf(m), total_on(m, view_order_keys(keys@)),
        old(v)@ == Seq::new(m.len as nat, |x: int| x as usize),
        1 <= k, 2 * k <= m.len,
    ensures
        final(v)@.len() == m.len, idx_in(final(v)@, m.len as int),
        final(v)@.to_multiset() == Seq::new(m.len as nat, |x: int| x as usize).to_multiset(),
        asorted(m, view_order_keys(keys@), final(v)@.subrange(0, k as int)),
        forall|i: int, j: int| #![trigger final(v)@[i], final(v)@[j]] 0 <= i < k <= j < m.len
            ==> icmp(m, view_order_keys(keys@), final(v)@[i], final(v)@[j]) <= 0,
{
    let kss = fast_keys(m, keys);
    select_top_k(m, keys, &kss, v, k);
}

fn select_top_k<'a>(m: &MRel<'a>, keys: &Vec<EOrderKey>, kss: &Vec<Vec<i128>>, v: &mut Vec<usize>, k: usize)
    requires
        mrel_wf(m), total_on(m, view_order_keys(keys@)), kss_ok(m, view_order_keys(keys@), kss@),
        old(v)@ == Seq::new(m.len as nat, |x: int| x as usize),
        1 <= k, 2 * k <= m.len,
    ensures
        final(v)@.len() == m.len, idx_in(final(v)@, m.len as int),
        final(v)@.to_multiset() == Seq::new(m.len as nat, |x: int| x as usize).to_multiset(),
        asorted(m, view_order_keys(keys@), final(v)@.subrange(0, k as int)),
        forall|i: int, j: int| #![trigger final(v)@[i], final(v)@[j]] 0 <= i < k <= j < m.len
            ==> icmp(m, view_order_keys(keys@), final(v)@[i], final(v)@[j]) <= 0,
{
    let ghost vk = view_order_keys(keys@);
    let n = m.len;
    let k2 = 2 * k;
    let mut tmp: Vec<usize> = vec![0usize; n];
    let mut b: usize = 0;
    let mut pos: usize = 0;
    let mut has_thr = false;
    let mut thr: usize = 0;
    while pos < n
        invariant
            mrel_wf(m), total_on(m, vk), vk == view_order_keys(keys@), kss_ok(m, vk, kss@), n == m.len, k2 == 2 * k, 1 <= k,
            tmp@.len() == n, b < k2,
            topk_inv(m, vk, v@, k as int, b as int, pos as int, has_thr, thr),
        decreases n - pos,
    {
        let x = v[pos];
        let is_candidate = if has_thr { cmp_rows(m, keys, kss, thr, x) > 0 } else { true };
        if is_candidate {
            let ghost v0 = v@;
            let y = v[b];
            v.set(b, x);
            v.set(pos, y);
            proof {
                assert(v@ == v0.update(b as int, v0[pos as int]).update(pos as int, v0[b as int]));
                lemma_candidate(m, vk, v0, k as int, b as int, pos as int, has_thr, thr);
            }
            b = b + 1;
            if b == k2 {
                let ghost v1 = v@;
                msort(m, keys, kss, v, &mut tmp, 0, b);
                proof { lemma_compact(m, vk, v1, v@, k as int, pos as int + 1, has_thr, thr); }
                thr = v[k - 1];
                has_thr = true;
                b = k;
            }
        } else {
            proof { lemma_discard(m, vk, v@, k as int, b as int, pos as int, has_thr, thr); }
        }
        pos = pos + 1;
    }
    let ghost v0 = v@;
    msort(m, keys, kss, v, &mut tmp, 0, b);
    proof { lemma_topk_end(m, vk, v0, v@, k as int, b as int, has_thr, thr); }
}

// ------------------------------------------------------------------------------------------------ the answer

fn row_of<'a>(m: &MRel<'a>, i: usize) -> (r: Vec<EVal>)
    requires mrel_wf(m), i < m.len,
    ensures view_row(r@) == mrel_row(m, i as int),
{
    let w = m.width;
    let mut r: Vec<EVal> = Vec::with_capacity(w);
    let mut c: usize = 0;
    while c < w
        invariant
            w == m.width, mrel_wf(m), i < m.len, c <= w, r@.len() == c,
            forall|j: int| 0 <= j < c ==> (#[trigger] r@[j])@ == m.cols@[j]@[i as int]@,
        decreases w - c,
    {
        r.push(to_eval(m.cols[c][i]));
        c = c + 1;
    }
    proof {
        assert(view_row(r@) =~= mrel_row(m, i as int));
    }
    r
}

pub fn identity(n: usize) -> (v: Vec<usize>)
    ensures v@ == Seq::new(n as nat, |x: int| x as usize),
{
    let mut v: Vec<usize> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant i <= n, v@ == Seq::new(i as nat, |x: int| x as usize),
        decreases n - i,
    {
        v.push(i);
        i = i + 1;
        proof {
            assert(v@ =~= Seq::new(i as nat, |x: int| x as usize));
        }
    }
    v
}

proof fn lemma_perm_rows<'a>(m: &MRel<'a>, v: Seq<usize>)
    requires v.to_multiset() == Seq::new(m.len as nat, |x: int| x as usize).to_multiset(),
    ensures ix_rows(m, v).to_multiset() == mrel_rows(m).to_multiset(),
{
    let id = Seq::new(m.len as nat, |x: int| x as usize);
    let f = |i: usize| mrel_row(m, i as int);
    lemma_map_bag(v, id, f);
    assert(id.map_values(f) =~= mrel_rows(m));
}

/// The first output position: OFFSET, at most the row count (as `slice_rows`).
pub open spec fn lo_of(oq: OrderedQuery, n: nat) -> int {
    if oq.offset <= n { oq.offset as int } else { n as int }
}

/// The end of the output: OFFSET + LIMIT, at most the row count (as `slice_rows`).
pub open spec fn hi_of(oq: OrderedQuery, n: nat) -> int {
    match oq.limit {
        Some(l) => if l <= n - lo_of(oq, n) { lo_of(oq, n) + l } else { n as int },
        None => n as int,
    }
}

pub open spec fn finish_pre<'a>(db: Database, oq: OrderedQuery, m: &MRel<'a>) -> bool {
    &&& mrel_wf(m)
    &&& db.schema == schema_spec()
    &&& db_wf(db)
    &&& crate::spec::typing::wf_ordered(schema_spec(), oq)
    &&& bag_ok(db, Seq::empty(), oq.body, mrel_rows(m))
}

proof fn lemma_topk_answer<'a>(db: Database, oq: OrderedQuery, m: &MRel<'a>, v: Seq<usize>)
    requires
        finish_pre(db, oq, m), total_on(m, oq.keys),
        v.len() == m.len, idx_in(v, m.len as int),
        v.to_multiset() == Seq::new(m.len as nat, |x: int| x as usize).to_multiset(),
        0 <= hi_of(oq, m.len as nat) < m.len,
        asorted(m, oq.keys, v.subrange(0, hi_of(oq, m.len as nat))),
        forall|i: int, j: int| #![trigger v[i], v[j]] 0 <= i < hi_of(oq, m.len as nat) <= j < m.len
            ==> icmp(m, oq.keys, v[i], v[j]) <= 0,
    ensures
        ordered_ok(db, oq, Ok::<Relation, SqlError>(ix_rows(m, v).subrange(lo_of(oq, m.len as nat), hi_of(oq, m.len as nat)))),
{
    let n = m.len as int;
    let k = hi_of(oq, n as nat);
    let rows = mrel_rows(m);
    let p = ix_rows(m, v);
    let f = v.subrange(0, k);
    let t = ix_rows(m, f);
    let rest = ix_rows(m, v.subrange(k, n));
    assert(t + rest =~= p);
    lemma_perm_rows(m, v);
    assert(idx_in(f, n)) by {
        assert forall|i: int| #![trigger f[i]] 0 <= i < f.len() implies (f[i] as int) < n by {
            assert(f[i] == v[i]);
        }
    }
    lemma_asorted_sorted(m, oq.keys, f);
    assert forall|i: int, j: int| 0 <= i < t.len() && 0 <= j < rest.len()
        implies keys_cmp(oq.keys, #[trigger] t[i], #[trigger] rest[j]) <= 0 by {
        assert(t[i] == mrel_row(m, v[i] as int));
        assert(rest[j] == mrel_row(m, v[k + j] as int));
    }
    let fams = lemma_body_keys_ok(db, oq);
    crate::engine_link::topk::lemma_topk_ok(db, oq, Ok::<Relation, SqlError>(rows), t, rest, fams);
    assert(slice_rows(t, oq.offset, oq.limit) =~= p.subrange(lo_of(oq, n as nat), k));
}

proof fn lemma_empty_answer<'a>(db: Database, oq: OrderedQuery, m: &MRel<'a>)
    requires finish_pre(db, oq, m), hi_of(oq, m.len as nat) == 0,
    ensures ordered_ok(db, oq, Ok::<Relation, SqlError>(Seq::<Row>::empty())),
{
    let rows = mrel_rows(m);
    let t = Seq::<Row>::empty();
    assert(t + rows =~= rows);
    let fams = lemma_body_keys_ok(db, oq);
    crate::engine_link::topk::lemma_topk_ok(db, oq, Ok::<Relation, SqlError>(rows), t, rows, fams);
    assert(slice_rows(t, oq.offset, oq.limit) =~= t);
}

pub fn finish<'a>(m: &MRel<'a>, oq: &EOrderedQuery, Ghost(db): Ghost<Database>) -> (r: Answer)
    requires
        mrel_wf(m),
        db.schema == schema_spec(),
        db_wf(db),
        supported(view_ordered(*oq)),
        bag_ok(db, Seq::empty(), view_ordered(*oq).body, mrel_rows(m)),
    ensures
        outcome_ok(db, view_ordered(*oq), Ok::<Answer, QueryError>(r)),
{
    let ghost voq = view_ordered(*oq);
    let ghost vk = view_order_keys(oq.keys@);
    let n = m.len;
    proof {
        lemma_rows_total(db, voq, m);
        assert(voq.keys == vk);
    }
    let lo: usize = if oq.offset <= n as u64 { oq.offset as usize } else { n };
    let hi: usize = match oq.limit {
        Some(l) => if l <= (n - lo) as u64 { lo + l as usize } else { n },
        None => n,
    };
    assert(lo == lo_of(voq, n as nat) && hi == hi_of(voq, n as nat));
    if hi == 0 {
        proof {
            lemma_empty_answer(db, voq, m);
            assert(view_rows(Seq::<Vec<EVal>>::empty()) =~= Seq::<Row>::empty());
        }
        return Answer::Rows(Vec::new());
    }
    let mut v = identity(n);
    let ghost v0 = v@;
    let kss: Vec<Vec<i128>> = if oq.keys.len() > 0 && n >= 2 { fast_keys(m, &oq.keys) } else { Vec::new() };
    if oq.keys.len() > 0 && hi <= n / 8 {
        select_top_k(m, &oq.keys, &kss, &mut v, hi);
        proof { lemma_topk_answer(db, voq, m, v@); }
    } else {
        if oq.keys.len() > 0 {
            let mut tmp: Vec<usize> = vec![0usize; n];
            msort(m, &oq.keys, &kss, &mut v, &mut tmp, 0, n);
            proof {
                assert(v@.subrange(0, n as int) =~= v@);
                assert(v0.subrange(0, n as int) =~= v0);
            }
        } else {
            proof {
                assert(vk.len() == 0);
                assert forall|i: int| #![trigger v@[i]] 0 <= i < v@.len() - 1 implies icmp(m, vk, v@[i], v@[i + 1]) <= 0 by {}
            }
        }
        proof {
            let p = ix_rows(m, v@);
            lemma_asorted_sorted(m, vk, v@);
            lemma_perm_rows(m, v@);
            lemma_bag_eq_ordered(db, voq, Ok::<Relation, SqlError>(mrel_rows(m)), p);
            assert(slice_rows(p, voq.offset, voq.limit) =~= p.subrange(lo as int, hi as int));
        }
    }
    let ghost p = ix_rows(m, v@);
    let mut out: Vec<Vec<EVal>> = Vec::with_capacity(hi - lo);
    let mut t = lo;
    while t < hi
        invariant
            mrel_wf(m), n == m.len, v@.len() == n, idx_in(v@, n as int), p == ix_rows(m, v@),
            lo <= t <= hi <= n, out@.len() == t - lo,
            forall|j: int| 0 <= j < out@.len() ==> view_row((#[trigger] out@[j])@) == p[lo + j],
        decreases hi - t,
    {
        let row = row_of(m, v[t]);
        out.push(row);
        t = t + 1;
    }
    proof {
        assert(view_rows(out@) =~= p.subrange(lo as int, hi as int));
    }
    Answer::Rows(out)
}

} // verus!
