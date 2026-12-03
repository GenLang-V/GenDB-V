//! Sorted sets of `i64` keys: a vector of keys made strictly increasing with the same members (`sort_unique`), and
//! the membership test by binary search (`kset_has`).
use vstd::prelude::*;
use crate::agent::common::msort::pairs;
use crate::agent::common::ksort::{asc_k, sort_range_k};

verus! {

broadcast use vstd::multiset::group_multiset_axioms, vstd::seq_lib::group_to_multiset_ensures;

/// `x` occurs in `s`.
pub open spec fn has_key(s: Seq<i64>, x: int) -> bool {
    exists|i: int| 0 <= i < s.len() && #[trigger] s[i] as int == x
}

/// Strictly increasing.
pub open spec fn incr(s: Seq<i64>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> s[i] < s[j]
}

/// The members of `keys`, strictly increasing.
pub fn sort_unique(keys: &Vec<i64>) -> (r: Vec<i64>)
    ensures incr(r@), forall|x: int| #[trigger] has_key(r@, x) == has_key(keys@, x),
{
    let n = keys.len();
    let mut kv: Vec<i64> = keys.clone();
    let mut vv: Vec<i128> = vec![0i128; n];
    let mut tv: Vec<i128> = vec![0i128; n];
    let mut tk: Vec<i64> = vec![0i64; n];
    let ghost before = pairs(vv@, kv@, 0, n as int);
    proof {
        assert(kv@ == keys@);
    }
    sort_range_k(&mut vv, &mut kv, &mut tv, &mut tk, 0, n);
    let ghost after = pairs(vv@, kv@, 0, n as int);
    proof {
        assert forall|x: int| has_key(kv@, x) == has_key(keys@, x) by {
            if has_key(keys@, x) {
                let i = choose|i: int| 0 <= i < keys@.len() && #[trigger] keys@[i] as int == x;
                let e = before[i];
                assert(before.contains(e));
                assert(after.to_multiset().count(e) > 0);
                assert(after.contains(e));
                let q = choose|q: int| 0 <= q < after.len() && after[q] == e;
                assert(kv@[q] as int == x);
            }
            if has_key(kv@, x) {
                let q = choose|q: int| 0 <= q < kv@.len() && #[trigger] kv@[q] as int == x;
                let e = after[q];
                assert(after.contains(e));
                assert(before.to_multiset().count(e) > 0);
                assert(before.contains(e));
                let i = choose|i: int| 0 <= i < before.len() && before[i] == e;
                assert(keys@[i] as int == x);
            }
        }
    }
    let mut r: Vec<i64> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            n == kv@.len(), i <= n, asc_k(after), after == pairs(vv@, kv@, 0, n as int), vv@.len() == n,
            incr(r@),
            i > 0 ==> r@.len() > 0 && r@[r@.len() - 1] == kv@[i - 1],
            i == 0 ==> r@.len() == 0,
            forall|x: int| #[trigger] has_key(r@, x) == has_key(kv@.take(i as int), x),
        decreases n - i,
    {
        let x = kv[i];
        let ghost r0 = r@;
        proof {
            assert(kv@.take(i + 1) =~= kv@.take(i as int).push(x));
            if i > 0 {
                assert(after[i - 1].1 <= after[i as int].1);
                assert(after[i - 1].1 == kv@[i - 1] as int && after[i as int].1 == kv@[i as int] as int);
                assert(kv@[i - 1] <= x);
            }
        }
        if i == 0 || r[r.len() - 1] != x {
            r.push(x);
            proof {
                assert forall|a: int, b: int| 0 <= a < b < r@.len() implies r@[a] < r@[b] by {
                    if b < r0.len() {
                        assert(r@[a] == r0[a] && r@[b] == r0[b]);
                    } else {
                        assert(r@[b] == x);
                        assert(r0[r0.len() - 1] == kv@[i - 1]);
                        assert(r0[r0.len() - 1] < x);
                        assert(r@[a] == r0[a]);
                        if a < r0.len() - 1 {
                            assert(r0[a] < r0[r0.len() - 1]);
                        }
                    }
                }
            }
        }
        proof {
            assert forall|y: int| #[trigger] has_key(r@, y) == has_key(kv@.take(i + 1), y) by {
                let t0 = kv@.take(i as int);
                let t1 = kv@.take(i + 1);
                if has_key(t0, y) {
                    let a = choose|a: int| 0 <= a < t0.len() && #[trigger] t0[a] as int == y;
                    assert(t1[a] == t0[a]);
                }
                if has_key(t1, y) {
                    let a = choose|a: int| 0 <= a < t1.len() && #[trigger] t1[a] as int == y;
                    if a < i { assert(t0[a] == t1[a]); }
                }
                if has_key(r0, y) {
                    let a = choose|a: int| 0 <= a < r0.len() && #[trigger] r0[a] as int == y;
                    assert(r@[a] == r0[a]);
                }
                if has_key(r@, y) {
                    let a = choose|a: int| 0 <= a < r@.len() && #[trigger] r@[a] as int == y;
                    if a < r0.len() { assert(r0[a] == r@[a]); }
                }
                assert(t1[i as int] == x);
                if r@.len() == r0.len() {
                    assert(r0[r0.len() - 1] == x);
                } else {
                    assert(r@[r0.len() as int] == x);
                }
            }
        }
        i = i + 1;
    }
    proof {
        assert(kv@.take(n as int) =~= kv@);
    }
    r
}

/// Whether `x` is a member of the strictly increasing `s` (binary search).
pub fn kset_has(s: &Vec<i64>, n: usize, x: i64) -> (r: bool)
    requires n == s@.len(), incr(s@),
    ensures r == has_key(s@, x as int),
    no_unwind
{
    let mut lo: usize = 0;
    let mut hi: usize = n;
    while lo < hi
        invariant
            n == s@.len(), lo <= hi <= n, incr(s@),
            forall|i: int| 0 <= i < lo ==> s@[i] < x,
            forall|i: int| hi <= i < n ==> s@[i] > x,
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        let y = s[mid];
        if y == x {
            proof { assert(s@[mid as int] as int == x as int); }
            return true;
        }
        if y < x {
            proof {
                assert forall|i: int| 0 <= i < mid + 1 implies s@[i] < x by {
                    if i < mid { assert(s@[i] < s@[mid as int]); }
                }
            }
            lo = mid + 1;
        } else {
            proof {
                assert forall|i: int| mid <= i < n implies s@[i] > x by {
                    if i > mid { assert(s@[mid as int] < s@[i]); }
                }
            }
            hi = mid;
        }
    }
    proof {
        if has_key(s@, x as int) {
            let i = choose|i: int| 0 <= i < s@.len() && #[trigger] s@[i] as int == x as int;
        }
    }
    false
}

} // verus!
