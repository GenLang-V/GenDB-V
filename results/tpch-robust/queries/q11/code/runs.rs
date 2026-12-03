//! Run lists ordered by key: their absolute mass (`rs_abs`), the laws that sums and keys do not depend on the order
//! of the entries (`lemma_rs_perm`), and three allocation-free steps on a range `[0, n)` of the parallel vectors
//! (`Vec<i128>` sums, `Vec<i64>` keys) of a run list: the check that the keys do not decrease (`is_asc`), the
//! combination of adjacent entries with equal keys (`combine_runs`: a key-ascending list becomes a strictly
//! increasing one with the same sums per key), and the HAVING filter in place (`keep_above`).
//!
//! Entries are `(sum, key)` pairs (`msort::pairs`). Each step writes only at positions below the one it reads, so
//! the unread part of the input stays in place.
use vstd::prelude::*;
use crate::spec::numeric::abs;
use crate::agent::groups::*;
use crate::agent::normal::*;
use crate::agent::scan::imax;
use crate::agent::common::msort::{pairs, lemma_pairs_push, lemma_pairs_frame};
use crate::agent::common::ksort::asc_k;

verus! {

broadcast use vstd::multiset::group_multiset_axioms, vstd::seq_lib::group_to_multiset_ensures;

// ------------------------------------------------------------------------------------------ absolute mass

/// The sum of the absolute sums of all entries.
pub open spec fn rs_abs(rs: Seq<(int, int)>) -> int
    decreases rs.len(),
{
    if rs.len() == 0 { 0 } else { rs_abs(rs.drop_last()) + abs(rs.last().0) }
}

/// One more entry.
pub proof fn lemma_abs_push(rs: Seq<(int, int)>, e: (int, int))
    ensures rs_abs(rs.push(e)) == rs_abs(rs) + abs(e.0),
{
    assert(rs.push(e).drop_last() =~= rs);
}

/// The mass of a concatenation.
pub proof fn lemma_abs_concat(a: Seq<(int, int)>, b: Seq<(int, int)>)
    ensures rs_abs(a + b) == rs_abs(a) + rs_abs(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_abs_concat(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

/// The mass is not negative.
pub proof fn lemma_abs_nonneg(rs: Seq<(int, int)>)
    ensures rs_abs(rs) >= 0,
    decreases rs.len(),
{
    if rs.len() > 0 {
        lemma_abs_nonneg(rs.drop_last());
    }
}

/// One entry's absolute sum is at most the mass.
pub proof fn lemma_abs_entry(rs: Seq<(int, int)>, i: int)
    requires 0 <= i < rs.len(),
    ensures abs(rs[i].0) <= rs_abs(rs),
    decreases rs.len(),
{
    lemma_abs_nonneg(rs.drop_last());
    if i < rs.len() - 1 {
        assert(rs.drop_last()[i] == rs[i]);
        lemma_abs_entry(rs.drop_last(), i);
    }
}

/// A prefix has at most the mass of the whole list.
pub proof fn lemma_abs_prefix(rs: Seq<(int, int)>, t: int)
    requires 0 <= t <= rs.len(),
    ensures rs_abs(rs.take(t)) <= rs_abs(rs),
{
    assert(rs =~= rs.take(t) + rs.skip(t));
    lemma_abs_concat(rs.take(t), rs.skip(t));
    lemma_abs_nonneg(rs.skip(t));
}

// ------------------------------------------------------------------------------------------ order does not matter

/// Without an entry of key `k`, its sum is 0 and it is absent.
pub proof fn lemma_rs_absent(rs: Seq<(int, int)>, k: int)
    requires forall|i: int| 0 <= i < rs.len() ==> (#[trigger] rs[i]).1 != k,
    ensures rs_sum(rs, k) == 0, !rs_has(rs, k),
    decreases rs.len(),
{
    if rs.len() > 0 {
        let d = rs.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies (#[trigger] d[i]).1 != k by {
            assert(d[i] == rs[i]);
        }
        lemma_rs_absent(d, k);
        assert(rs.last() == rs[rs.len() - 1]);
    }
}

/// Removing entry `i`.
proof fn lemma_rs_remove(b: Seq<(int, int)>, i: int, k: int)
    requires 0 <= i < b.len(),
    ensures
        rs_sum(b, k) == rs_sum(b.remove(i), k) + if b[i].1 == k { b[i].0 } else { 0 },
        rs_has(b, k) == (rs_has(b.remove(i), k) || b[i].1 == k),
        rs_abs(b) == rs_abs(b.remove(i)) + abs(b[i].0),
{
    let x = b.take(i);
    let y = b.skip(i + 1);
    let e = b[i];
    assert(b =~= x.push(e) + y);
    assert(b.remove(i) =~= x + y);
    lemma_rs_concat(x.push(e), y, k);
    lemma_rs_concat(x, y, k);
    lemma_rs_push(x, e, k);
    lemma_abs_concat(x.push(e), y);
    lemma_abs_concat(x, y);
    lemma_abs_push(x, e);
}

/// Two lists with the same multiset of entries have the same sums, keys and mass.
pub proof fn lemma_rs_perm(a: Seq<(int, int)>, b: Seq<(int, int)>)
    requires a.to_multiset() == b.to_multiset(),
    ensures
        rs_abs(a) == rs_abs(b),
        forall|k: int| #[trigger] rs_sum(a, k) == rs_sum(b, k),
        forall|k: int| #[trigger] rs_has(a, k) == rs_has(b, k),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(b.to_multiset().len() == 0);
        assert(b =~= Seq::<(int, int)>::empty());
        assert(a =~= b);
    } else {
        let e = a.last();
        let a1 = a.drop_last();
        assert(a1.push(e) =~= a);
        assert(a.to_multiset() == a1.to_multiset().insert(e));
        assert(b.to_multiset().count(e) > 0);
        assert(b.contains(e));
        let i = choose|i: int| 0 <= i < b.len() && b[i] == e;
        let b1 = b.remove(i);
        assert(b1.to_multiset() == b.to_multiset().remove(e));
        assert(a1.to_multiset() =~= b1.to_multiset());
        lemma_rs_perm(a1, b1);
        assert forall|k: int| #[trigger] rs_sum(a, k) == rs_sum(b, k) by {
            lemma_rs_push(a1, e, k);
            lemma_rs_remove(b, i, k);
        }
        assert forall|k: int| #[trigger] rs_has(a, k) == rs_has(b, k) by {
            lemma_rs_push(a1, e, k);
            lemma_rs_remove(b, i, k);
        }
        lemma_abs_push(a1, e);
        lemma_rs_remove(b, i, 0);
    }
}

/// Lists with the same multiset describe the same rows.
pub proof fn lemma_runs_perm(sv: crate::gendb_entry::stores::StoresView, p: Seq<u8>, lo: int, hi: int,
    a: Seq<(int, int)>, b: Seq<(int, int)>)
    requires runs_ok(sv, p, lo, hi, a), a.to_multiset() == b.to_multiset(),
    ensures runs_ok(sv, p, lo, hi, b), rs_abs(a) == rs_abs(b),
{
    lemma_rs_perm(a, b);
    assert forall|k: int| #[trigger] rs_sum(b, k) == rsum(sv, p, t_sum(sv, k), lo, hi) by {
        assert(rs_sum(a, k) == rs_sum(b, k));
    }
    assert forall|k: int| #[trigger] rs_has(b, k) <==> rsum(sv, p, t_cnt(sv, k), lo, hi) > 0 by {
        assert(rs_has(a, k) == rs_has(b, k));
    }
}

/// A list of distinct keys, each of which some entry of `a` has, is at most as long as `a`.
pub proof fn lemma_distinct_len(g: Seq<(int, int)>, a: Seq<(int, int)>)
    requires distinct(g), forall|k: int| #[trigger] rs_has(g, k) ==> rs_has(a, k),
    ensures g.len() <= a.len(),
{
    let gk = g.map_values(|e: (int, int)| e.1);
    let ak = a.map_values(|e: (int, int)| e.1);
    assert(gk.no_duplicates()) by {
        assert forall|i: int, j: int| 0 <= i < gk.len() && 0 <= j < gk.len() && i != j implies gk[i] != gk[j] by {
            assert(gk[i] == g[i].1 && gk[j] == g[j].1);
        }
    }
    gk.unique_seq_to_set();
    ak.lemma_cardinality_of_set();
    assert(gk.to_set().subset_of(ak.to_set())) by {
        assert forall|x: int| gk.to_set().contains(x) implies ak.to_set().contains(x) by {
            assert(gk.contains(x));
            let i = choose|i: int| 0 <= i < gk.len() && gk[i] == x;
            assert(g[i].1 == x);
            assert(rs_has(g, x));
            let j = choose|j: int| 0 <= j < a.len() && #[trigger] a[j].1 == x;
            assert(ak[j] == x);
            assert(ak.contains(x));
        }
    }
    vstd::set_lib::lemma_len_subset(gk.to_set(), ak.to_set());
}

/// Under `runs_ok` and distinct keys, every entry is a whole group of the range.
pub proof fn lemma_distinct_entry(sv: crate::gendb_entry::stores::StoresView, p: Seq<u8>, lo: int, hi: int,
    rs: Seq<(int, int)>, i: int)
    requires runs_ok(sv, p, lo, hi, rs), distinct(rs), 0 <= i < rs.len(),
    ensures
        rs[i].0 == rsum(sv, p, t_sum(sv, rs[i].1), lo, hi),
        rsum(sv, p, t_cnt(sv, rs[i].1), lo, hi) > 0,
{
    lemma_distinct_sum(rs, i);
    assert(rs_has(rs, rs[i].1));
}

/// With distinct keys, the sum of key `rs[i].1` is `rs[i].0`.
pub proof fn lemma_distinct_sum(rs: Seq<(int, int)>, i: int)
    requires distinct(rs), 0 <= i < rs.len(),
    ensures rs_sum(rs, rs[i].1) == rs[i].0,
{
    let k = rs[i].1;
    let x = rs.take(i);
    let y = rs.skip(i + 1);
    assert(rs =~= x.push(rs[i]) + y);
    assert forall|j: int| 0 <= j < x.len() implies (#[trigger] x[j]).1 != k by { assert(x[j] == rs[j]); }
    assert forall|j: int| 0 <= j < y.len() implies (#[trigger] y[j]).1 != k by { assert(y[j] == rs[i + 1 + j]); }
    lemma_rs_absent(x, k);
    lemma_rs_absent(y, k);
    lemma_rs_concat(x.push(rs[i]), y, k);
    lemma_rs_push(x, rs[i], k);
}

// ------------------------------------------------------------------------------------------ steps

/// Whether the keys of `[0, n)` do not decrease.
pub fn is_asc(v: &Vec<i128>, k: &Vec<i64>, n: usize) -> (r: bool)
    requires n <= v@.len(), v@.len() == k@.len(),
    ensures r ==> asc_k(pairs(v@, k@, 0, n as int)),
    no_unwind
{
    let mut i: usize = 1;
    while i < n
        invariant
            n <= v@.len(), v@.len() == k@.len(), 1 <= i,
            forall|a: int| 1 <= a < i && a < n ==> k@[a - 1] <= #[trigger] k@[a],
        decreases n - i,
    {
        if k[i - 1] > k[i] {
            return false;
        }
        i = i + 1;
    }
    proof {
        let s = pairs(v@, k@, 0, n as int);
        assert forall|a: int, b: int| 0 <= a < b < s.len() implies (#[trigger] s[a]).1 <= (#[trigger] s[b]).1 by {
            lemma_asc_steps(k@, a, b);
        }
    }
    true
}

/// Adjacent steps that do not decrease give no decrease between any two positions.
proof fn lemma_asc_steps(k: Seq<i64>, a: int, b: int)
    requires 0 <= a <= b < k.len(), forall|x: int| a < x <= b ==> k[x - 1] <= #[trigger] k[x],
    ensures k[a] <= k[b],
    decreases b - a,
{
    if b > a {
        lemma_asc_steps(k, a, b - 1);
    }
}

/// What `combine_runs` keeps between the input `inp` and the output prefix `out`.
pub open spec fn same_runs(out: Seq<(int, int)>, inp: Seq<(int, int)>) -> bool {
    &&& forall|key: int| #[trigger] rs_sum(out, key) == rs_sum(inp, key)
    &&& forall|key: int| #[trigger] rs_has(out, key) == rs_has(inp, key)
    &&& rs_abs(out) <= rs_abs(inp)
}

/// Combine adjacent entries of equal keys of the key-ascending list `[0, n)`, in place: the result `[0, g)` has
/// strictly increasing keys, the same sums and keys, and at most the same mass (at most `i128::MAX`, so no sum
/// overflows).
pub fn combine_runs(v: &mut Vec<i128>, k: &mut Vec<i64>, n: usize) -> (g: usize)
    requires
        n <= old(v)@.len(), old(v)@.len() == old(k)@.len(),
        asc_k(pairs(old(v)@, old(k)@, 0, n as int)),
        rs_abs(pairs(old(v)@, old(k)@, 0, n as int)) <= imax(),
    ensures
        final(v)@.len() == old(v)@.len(), final(k)@.len() == old(k)@.len(), g <= n,
        strict(pairs(final(v)@, final(k)@, 0, g as int)),
        same_runs(pairs(final(v)@, final(k)@, 0, g as int), pairs(old(v)@, old(k)@, 0, n as int)),
    no_unwind
{
    let ghost iv = v@;
    let ghost ik = k@;
    let ghost inp = pairs(iv, ik, 0, n as int);
    if n == 0 {
        proof {
            assert(pairs(v@, k@, 0, 0) =~= inp);
        }
        return 0;
    }
    let len = v.len();
    proof {
        assert(pairs(v@, k@, 0, 1) =~= pairs(iv, ik, 0, 1));
        assert(pairs(iv, ik, 0, 1) =~= inp.take(1));
    }
    let mut w: usize = 1;
    let mut r: usize = 1;
    while r < n
        invariant
            len == v@.len(), v@.len() == k@.len(), v@.len() == iv.len(), iv.len() == ik.len(),
            1 <= w <= r <= n, n <= v@.len(),
            inp == pairs(iv, ik, 0, n as int), asc_k(inp), rs_abs(inp) <= imax(),
            forall|j: int| r <= j < n ==> v@[j] == iv[j] && k@[j] == ik[j],
            strict(pairs(v@, k@, 0, w as int)),
            k@[w - 1] == ik[r - 1],
            same_runs(pairs(v@, k@, 0, w as int), inp.take(r as int)),
        decreases n - r,
    {
        let ghost out0 = pairs(v@, k@, 0, w as int);
        let ghost v0 = v@;
        let ghost k0 = k@;
        let kr = k[r];
        let vr = v[r];
        let ghost e = (vr as int, kr as int);
        proof {
            assert(inp[r as int] == e);
            assert(inp.take(r + 1) =~= inp.take(r as int).push(e));
            lemma_abs_push(inp.take(r as int), e);
            lemma_abs_prefix(inp, r + 1);
            lemma_abs_nonneg(out0);
            assert(inp[r - 1].1 <= inp[r as int].1);
        }
        if kr == k[w - 1] {
            let last = v[w - 1];
            proof {
                assert(out0[w - 1] == (last as int, k@[w - 1] as int));
                lemma_abs_entry(out0, w - 1);
                assert(abs(last as int) + abs(vr as int) <= imax());
            }
            v[w - 1] = last + vr;
            proof {
                let out1 = pairs(v@, k@, 0, w as int);
                let d = out0.drop_last();
                assert(out0 =~= d.push((last as int, kr as int)));
                assert(out1 =~= d.push((last + vr, kr as int)));
                assert forall|key: int| #[trigger] rs_sum(out1, key) == rs_sum(inp.take(r + 1), key) by {
                    lemma_rs_push(d, (last as int, kr as int), key);
                    lemma_rs_push(d, (last + vr, kr as int), key);
                    lemma_rs_push(inp.take(r as int), e, key);
                }
                assert forall|key: int| #[trigger] rs_has(out1, key) == rs_has(inp.take(r + 1), key) by {
                    lemma_rs_push(d, (last as int, kr as int), key);
                    lemma_rs_push(d, (last + vr, kr as int), key);
                    lemma_rs_push(inp.take(r as int), e, key);
                }
                lemma_abs_push(d, (last as int, kr as int));
                lemma_abs_push(d, (last + vr, kr as int));
                assert forall|a: int, b: int| 0 <= a < b < out1.len() implies (#[trigger] out1[a]).1 < (#[trigger] out1[b]).1 by {
                    assert(out1[a].1 == out0[a].1 && out1[b].1 == out0[b].1);
                }
                assert forall|j: int| r + 1 <= j < n implies v@[j] == iv[j] && k@[j] == ik[j] by {
                    assert(v@[j] == v0[j]);
                }
            }
        } else {
            v[w] = vr;
            k[w] = kr;
            proof {
                lemma_pairs_frame(v0, k0, v@, k@, 0, w as int);
                lemma_pairs_push(v@, k@, 0, w as int);
                let out1 = pairs(v@, k@, 0, w + 1);
                assert(out1 == out0.push(e));
                assert forall|key: int| #[trigger] rs_sum(out1, key) == rs_sum(inp.take(r + 1), key) by {
                    lemma_rs_push(out0, e, key);
                    lemma_rs_push(inp.take(r as int), e, key);
                }
                assert forall|key: int| #[trigger] rs_has(out1, key) == rs_has(inp.take(r + 1), key) by {
                    lemma_rs_push(out0, e, key);
                    lemma_rs_push(inp.take(r as int), e, key);
                }
                lemma_abs_push(out0, e);
                assert(k0[w - 1] < kr);
                assert forall|a: int, b: int| 0 <= a < b < out1.len() implies (#[trigger] out1[a]).1 < (#[trigger] out1[b]).1 by {
                    if b < w {
                        assert(out1[a] == out0[a] && out1[b] == out0[b]);
                    } else if a < w - 1 {
                        assert(out1[a] == out0[a]);
                        assert(out0[a].1 < out0[w - 1].1);
                    } else {
                        assert(out1[a] == out0[a]);
                    }
                }
                assert forall|j: int| r + 1 <= j < n implies v@[j] == iv[j] && k@[j] == ik[j] by {
                    assert(v@[j] == v0[j] && k@[j] == k0[j]);
                }
            }
            w = w + 1;
        }
        r = r + 1;
    }
    proof {
        assert(inp.take(n as int) =~= inp);
    }
    w
}

/// Keep the entries of `[0, n)` whose sum exceeds `thr`, in order, at `[0, f)` (in place).
pub fn keep_above(v: &mut Vec<i128>, k: &mut Vec<i64>, n: usize, thr: i128) -> (f: usize)
    requires n <= old(v)@.len(), old(v)@.len() == old(k)@.len(),
    ensures
        final(v)@.len() == old(v)@.len(), final(k)@.len() == old(k)@.len(), f <= n,
        pairs(final(v)@, final(k)@, 0, f as int) == above(pairs(old(v)@, old(k)@, 0, n as int), thr as int),
    no_unwind
{
    let ghost iv = v@;
    let ghost ik = k@;
    let ghost inp = pairs(iv, ik, 0, n as int);
    let len = v.len();
    let mut f: usize = 0;
    let mut j: usize = 0;
    proof {
        assert(pairs(v@, k@, 0, 0) =~= Seq::<(int, int)>::empty());
        assert(inp.take(0) =~= Seq::<(int, int)>::empty());
    }
    while j < n
        invariant
            len == v@.len(), v@.len() == k@.len(), v@.len() == iv.len(), iv.len() == ik.len(),
            f <= j <= n, n <= v@.len(), inp == pairs(iv, ik, 0, n as int),
            forall|x: int| j <= x < n ==> v@[x] == iv[x] && k@[x] == ik[x],
            pairs(v@, k@, 0, f as int) == above(inp.take(j as int), thr as int),
        decreases n - j,
    {
        let ghost v0 = v@;
        let ghost k0 = k@;
        let s = v[j];
        let key = k[j];
        proof {
            let e = (s as int, key as int);
            assert(inp[j as int] == e);
            assert(inp.take(j + 1).drop_last() =~= inp.take(j as int));
            assert(inp.take(j + 1).last() == e);
        }
        if s > thr {
            v[f] = s;
            k[f] = key;
            proof {
                lemma_pairs_frame(v0, k0, v@, k@, 0, f as int);
                lemma_pairs_push(v@, k@, 0, f as int);
                assert forall|x: int| j + 1 <= x < n implies v@[x] == iv[x] && k@[x] == ik[x] by {
                    assert(v@[x] == v0[x] && k@[x] == k0[x]);
                }
            }
            f = f + 1;
        }
        j = j + 1;
    }
    proof {
        assert(inp.take(n as int) =~= inp);
    }
    f
}

} // verus!
