//! The items `0 .. n` of two `i64` columns `a`, `b` in (a, b, index) order (`pair_sort`, a merge sort of item
//! indices), and the first item holding a pair by binary search over that order (`pair_find`). A lookup costs
//! O(log n) comparisons whatever the key values: the structure for key sets that a hash spreads badly.
use vstd::prelude::*;

verus! {

/// Item `u` comes before item `v` (or is `v`) in (a, b, index) order.
pub open spec fn ple(a: Seq<i64>, b: Seq<i64>, u: int, v: int) -> bool {
    a[u] < a[v] || (a[u] == a[v] && (b[u] < b[v] || (b[u] == b[v] && u <= v)))
}

/// `s` lists items below `n`, in (a, b, index) order.
pub open spec fn psorted(a: Seq<i64>, b: Seq<i64>, n: int, s: Seq<u32>) -> bool {
    &&& forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]) < n
    &&& forall|i: int, j: int| 0 <= i < j < s.len() ==> ple(a, b, #[trigger] s[i] as int, #[trigger] s[j] as int)
}

/// The indices `lo .. hi`.
pub open spec fn idx_range(lo: int, hi: int) -> Seq<u32> { Seq::new((hi - lo) as nat, |i: int| (lo + i) as u32) }

/// `s` is a sorted order of all items `0 .. n` of `a` and `b`.
pub open spec fn porder_ok(a: Seq<i64>, b: Seq<i64>, n: int, s: Seq<u32>) -> bool {
    &&& n <= a.len() && n <= b.len() && n < 0x1_0000_0000
    &&& psorted(a, b, n, s)
    &&& s.to_multiset() == idx_range(0, n).to_multiset()
}

proof fn lemma_ple_trans(a: Seq<i64>, b: Seq<i64>, u: int, v: int, w: int)
    requires ple(a, b, u, v), ple(a, b, v, w),
    ensures ple(a, b, u, w),
{
}

proof fn lemma_ple_total(a: Seq<i64>, b: Seq<i64>, u: int, v: int)
    ensures ple(a, b, u, v) || ple(a, b, v, u),
{
}

/// Whether item `u` comes before item `v` (or is `v`).
#[inline(always)]
fn ple_exec(a: &Vec<i64>, b: &Vec<i64>, u: u32, v: u32) -> (r: bool)
    requires (u as int) < a@.len(), (u as int) < b@.len(), (v as int) < a@.len(), (v as int) < b@.len(),
    ensures r == ple(a@, b@, u as int, v as int),
{
    let (au, av) = (a[u as usize], a[v as usize]);
    au < av || (au == av && (b[u as usize] < b[v as usize] || (b[u as usize] == b[v as usize] && u <= v)))
}

/// The merge of two sorted index lists.
fn pmerge(a: &Vec<i64>, b: &Vec<i64>, n: usize, x: &Vec<u32>, y: &Vec<u32>) -> (r: Vec<u32>)
    requires
        n <= a@.len(), n <= b@.len(), psorted(a@, b@, n as int, x@), psorted(a@, b@, n as int, y@),
        x@.len() + y@.len() <= usize::MAX,
    ensures psorted(a@, b@, n as int, r@), r@.to_multiset() == x@.to_multiset().add(y@.to_multiset()),
{
    let xl = x.len();
    let yl = y.len();
    let mut r: Vec<u32> = Vec::with_capacity(xl + yl);
    let mut i: usize = 0;
    let mut j: usize = 0;
    proof {
        assert(x@.subrange(0, 0) =~= Seq::<u32>::empty());
        assert(y@.subrange(0, 0) =~= Seq::<u32>::empty());
        let e = Seq::<u32>::empty();
        e.to_multiset_ensures();
        vstd::multiset::lemma_multiset_empty_len(e.to_multiset());
        assert(r@ =~= e);
        assert(e.to_multiset().add(e.to_multiset()) =~= e.to_multiset());
    }
    while i < xl || j < yl
        invariant
            n <= a@.len(), n <= b@.len(), psorted(a@, b@, n as int, x@), psorted(a@, b@, n as int, y@),
            xl == x@.len(), yl == y@.len(), i <= xl, j <= yl, r@.len() == i + j, xl + yl <= usize::MAX,
            psorted(a@, b@, n as int, r@),
            r@.to_multiset() == x@.subrange(0, i as int).to_multiset().add(y@.subrange(0, j as int).to_multiset()),
            forall|k: int| 0 <= k < r@.len() && i < xl ==> ple(a@, b@, #[trigger] r@[k] as int, x@[i as int] as int),
            forall|k: int| 0 <= k < r@.len() && j < yl ==> ple(a@, b@, #[trigger] r@[k] as int, y@[j as int] as int),
        decreases xl + yl - i - j,
    {
        let take_x = if i < xl && j < yl { ple_exec(a, b, x[i], y[j]) } else { i < xl };
        let v = if take_x { x[i] } else { y[j] };
        let ghost r0 = r@;
        let ghost (i0, j0) = (i as int, j as int);
        r.push(v);
        proof {
            r0.to_multiset_ensures();
            assert(r@ =~= r0.push(v));
            assert forall|p: int, c: int| 0 <= p < c < r@.len() implies ple(a@, b@, #[trigger] r@[p] as int, #[trigger] r@[c] as int) by {
                if c == r0.len() {
                    assert(r@[p] == r0[p]);
                }
            }
        }
        if take_x {
            i = i + 1;
            proof {
                assert(x@.subrange(0, i as int) =~= x@.subrange(0, i0).push(v));
                x@.subrange(0, i0).to_multiset_ensures();
                assert(r@.to_multiset() =~= x@.subrange(0, i as int).to_multiset().add(y@.subrange(0, j as int).to_multiset()));
                assert forall|k: int| 0 <= k < r@.len() && i < xl implies ple(a@, b@, #[trigger] r@[k] as int, x@[i as int] as int) by {
                    assert(ple(a@, b@, v as int, x@[i as int] as int));
                    if k < r0.len() {
                        assert(r@[k] == r0[k]);
                        lemma_ple_trans(a@, b@, r0[k] as int, v as int, x@[i as int] as int);
                    }
                }
            }
        } else {
            j = j + 1;
            proof {
                if i0 < xl {
                    lemma_ple_total(a@, b@, x@[i0] as int, y@[j0] as int);
                }
                assert(y@.subrange(0, j as int) =~= y@.subrange(0, j0).push(v));
                y@.subrange(0, j0).to_multiset_ensures();
                assert(r@.to_multiset() =~= x@.subrange(0, i as int).to_multiset().add(y@.subrange(0, j as int).to_multiset()));
                assert forall|k: int| 0 <= k < r@.len() && j < yl implies ple(a@, b@, #[trigger] r@[k] as int, y@[j as int] as int) by {
                    assert(ple(a@, b@, v as int, y@[j as int] as int));
                    if k < r0.len() {
                        assert(r@[k] == r0[k]);
                        lemma_ple_trans(a@, b@, r0[k] as int, v as int, y@[j as int] as int);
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

/// The items `lo .. hi` in (a, b, index) order (merge sort).
fn psort_range(a: &Vec<i64>, b: &Vec<i64>, n: usize, lo: usize, hi: usize) -> (r: Vec<u32>)
    requires n <= a@.len(), n <= b@.len(), n < 0x1_0000_0000, lo <= hi <= n,
    ensures psorted(a@, b@, n as int, r@), r@.to_multiset() == idx_range(lo as int, hi as int).to_multiset(),
    decreases hi - lo,
{
    if hi - lo <= 1 {
        let mut r: Vec<u32> = Vec::new();
        if hi > lo {
            r.push(lo as u32);
        }
        proof { assert(r@ =~= idx_range(lo as int, hi as int)); }
        return r;
    }
    let mid = lo + (hi - lo) / 2;
    let x = psort_range(a, b, n, lo, mid);
    let y = psort_range(a, b, n, mid, hi);
    proof {
        let (sx, sy) = (idx_range(lo as int, mid as int), idx_range(mid as int, hi as int));
        assert(idx_range(lo as int, hi as int) =~= sx + sy);
        vstd::seq_lib::lemma_multiset_commutative(sx, sy);
        x@.to_multiset_ensures();
        y@.to_multiset_ensures();
        sx.to_multiset_ensures();
        sy.to_multiset_ensures();
        assert(x@.len() == mid - lo);
        assert(y@.len() == hi - mid);
    }
    pmerge(a, b, n, &x, &y)
}

/// The sorted order of the items `0 .. n` (`None` when `n` does not fit `u32`).
pub fn pair_sort(a: &Vec<i64>, b: &Vec<i64>, n: usize) -> (r: Option<Vec<u32>>)
    requires n <= a@.len(), n <= b@.len(),
    ensures r matches Some(s) ==> porder_ok(a@, b@, n as int, s@),
{
    if n as u64 >= 0x1_0000_0000u64 {
        return None;
    }
    Some(psort_range(a, b, n, 0, n))
}

/// Every item below `n` is listed in a sorted order.
pub proof fn lemma_porder_has(a: Seq<i64>, b: Seq<i64>, n: int, s: Seq<u32>, t: int)
    requires porder_ok(a, b, n, s), 0 <= t < n,
    ensures exists|k: int| 0 <= k < s.len() && s[k] as int == t,
{
    let ir = idx_range(0, n);
    ir.to_multiset_ensures();
    s.to_multiset_ensures();
    assert(ir[t] == t as u32);
    assert(ir.contains(t as u32));
    assert(s.to_multiset().count(t as u32) > 0);
    assert(s.contains(t as u32));
}

/// The first item (lowest index) with the pair `(x, y)`, by binary search over the sorted order `s`; `None` when no
/// item below `n` has it.
pub fn pair_find(a: &Vec<i64>, b: &Vec<i64>, n: usize, s: &Vec<u32>, x: i64, y: i64) -> (r: Option<usize>)
    requires porder_ok(a@, b@, n as int, s@),
    ensures
        r matches Some(i) ==> i < n && a@[i as int] == x && b@[i as int] == y
            && forall|t: int| 0 <= t < i ==> !(#[trigger] a@[t] == x && b@[t] == y),
        r is None ==> forall|t: int| 0 <= t < n ==> !(#[trigger] a@[t] == x && b@[t] == y),
    no_unwind
{
    let len = s.len();
    proof {
        s@.to_multiset_ensures();
        idx_range(0, n as int).to_multiset_ensures();
    }
    // the first position whose pair is not below (x, y)
    let mut lo: usize = 0;
    let mut hi: usize = len;
    while lo < hi
        invariant
            porder_ok(a@, b@, n as int, s@), len == s@.len(), lo <= hi <= len,
            forall|k: int| 0 <= k < lo ==> (a@[#[trigger] s@[k] as int] < x || (a@[s@[k] as int] == x && b@[s@[k] as int] < y)),
            forall|k: int| hi <= k < len ==> !(a@[#[trigger] s@[k] as int] < x || (a@[s@[k] as int] == x && b@[s@[k] as int] < y)),
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        let u = s[mid] as usize;
        let below = a[u] < x || (a[u] == x && b[u] < y);
        if below {
            proof {
                assert forall|k: int| 0 <= k < mid + 1 implies (a@[#[trigger] s@[k] as int] < x || (a@[s@[k] as int] == x && b@[s@[k] as int] < y)) by {
                    if k < mid {
                        assert(ple(a@, b@, s@[k] as int, s@[mid as int] as int));
                    }
                }
            }
            lo = mid + 1;
        } else {
            proof {
                assert forall|k: int| mid <= k < len implies !(a@[#[trigger] s@[k] as int] < x || (a@[s@[k] as int] == x && b@[s@[k] as int] < y)) by {
                    if k > mid {
                        assert(ple(a@, b@, s@[mid as int] as int, s@[k] as int));
                    }
                }
            }
            hi = mid;
        }
    }
    if lo < len {
        let u = s[lo] as usize;
        if a[u] == x && b[u] == y {
            proof {
                assert forall|t: int| 0 <= t < u implies !(#[trigger] a@[t] == x && b@[t] == y) by {
                    if a@[t] == x && b@[t] == y {
                        lemma_porder_has(a@, b@, n as int, s@, t);
                        let k = choose|k: int| 0 <= k < s@.len() && s@[k] as int == t;
                        if k < lo as int {
                        } else if k > lo as int {
                            assert(ple(a@, b@, s@[lo as int] as int, s@[k] as int));
                        }
                    }
                }
            }
            return Some(u);
        }
    }
    proof {
        assert forall|t: int| 0 <= t < n implies !(#[trigger] a@[t] == x && b@[t] == y) by {
            if a@[t] == x && b@[t] == y {
                lemma_porder_has(a@, b@, n as int, s@, t);
                let k = choose|k: int| 0 <= k < s@.len() && s@[k] as int == t;
                if k < lo as int {
                } else if k > lo as int {
                    let u = s@[lo as int] as int;
                    assert(ple(a@, b@, u, t));
                } else {
                }
            }
        }
    }
    None
}

} // verus!
