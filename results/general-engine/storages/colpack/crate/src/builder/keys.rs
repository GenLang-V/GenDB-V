//! Key indexes of integer columns by counting sort (ported from the admitted `narrowpack` builder): the smallest and largest key `lo`, `hi` (both in the `i32`
//! range, `hi - lo + 1` at most `4 * rows + 1024`, else no index), the count of every key, the bucket starts
//! (prefix sums of the counts, U32), then every row placed at the next free position of its key's bucket, in row
//! order (stable). The placement is checked as it runs (a full bucket or a bucket left unfilled gives no index),
//! so the proof needs no counting argument. When the permutation is the identity the column is sorted ascending and
//! the permutation is dropped (positions are rows).
use vstd::prelude::*;
use crate::spec::value::Val;
use super::own::iface::{index_row, starts_ok, key_of, in_bucket, vindex_ok};

verus! {

/// The largest key range indexed for `n` rows.
pub open spec fn range_cap(n: int) -> int {
    4 * n + 1024
}

/// `(lo, sorted, starts, perm)` is a sound and complete key index of the values `vals` (`index_ok` over values).
pub open spec fn kindex_ok(lo: int, sorted: bool, starts: Seq<u32>, perm: Seq<u32>, vals: Seq<i64>) -> bool {
    let m = starts.len() - 1;
    &&& starts_ok(starts, vals.len() as int)
    &&& if sorted {
        perm.len() == 0
    } else {
        perm.len() == vals.len() && forall|p: int| 0 <= p < vals.len() ==> (#[trigger] perm[p] as int) < vals.len()
    }
    &&& forall|j: int, p: int| #![trigger starts[j], index_row(sorted, perm, p)]
        0 <= j < m && starts[j] <= p < starts[j + 1] ==> vals[index_row(sorted, perm, p)] == lo + j
    &&& forall|j: int, p: int, q: int| #![trigger starts[j], index_row(sorted, perm, p), index_row(sorted, perm, q)]
        0 <= j < m && starts[j] <= p < q < starts[j + 1] ==> index_row(sorted, perm, p) < index_row(sorted, perm, q)
    &&& forall|r: int| 0 <= r < vals.len() ==> lo <= #[trigger] vals[r] < lo + m
    &&& forall|r: int| 0 <= r < vals.len() ==> #[trigger] kin_bucket(lo, sorted, starts, perm, vals[r] as int, r)
}

/// Row `r`, of value `v`, has a position in the bucket of `v`.
pub open spec fn kin_bucket(lo: int, sorted: bool, starts: Seq<u32>, perm: Seq<u32>, v: int, r: int) -> bool {
    exists|p: int| starts[v - lo] <= p < starts[v - lo + 1] && #[trigger] index_row(sorted, perm, p) == r
}

/// An index of the integers `vals` is an index of the column values `vs` they are.
pub proof fn lemma_kindex_vals(lo: int, sorted: bool, starts: Seq<u32>, perm: Seq<u32>, vals: Seq<i64>, vs: Seq<Val>)
    requires
        kindex_ok(lo, sorted, starts, perm, vals),
        vs.len() == vals.len(),
        forall|i: int| 0 <= i < vs.len() ==> #[trigger] vs[i] == Val::Int(vals[i] as int),
    ensures
        vindex_ok(lo, sorted, starts, perm, vs),
{
    let m = starts.len() - 1;
    let n = vs.len() as int;
    assert forall|j: int, p: int| #![trigger starts[j], index_row(sorted, perm, p)]
        0 <= j < m && starts[j] <= p < starts[j + 1] implies vs[index_row(sorted, perm, p)] == Val::Int(lo + j) by {
        let r = index_row(sorted, perm, p);
        assert(starts[0] <= starts[j] && starts[j + 1] <= starts[m]);
        if !sorted {
            assert(perm[p] < n);
        }
        assert(vals[r] == lo + j);
        assert(vs[r] == Val::Int(vals[r] as int));
    }
    assert forall|r: int| 0 <= r < n implies (#[trigger] vs[r]) is Int && lo <= key_of(vs[r]) < lo + m by {
        assert(vs[r] == Val::Int(vals[r] as int));
        assert(lo <= vals[r] < lo + m);
    }
    assert forall|r: int| 0 <= r < n implies #[trigger] in_bucket(lo, sorted, starts, perm, vs[r], r) by {
        assert(vs[r] == Val::Int(vals[r] as int));
        assert(kin_bucket(lo, sorted, starts, perm, vals[r] as int, r));
        let p = choose|p: int| starts[vals[r] - lo] <= p < starts[vals[r] - lo + 1] && #[trigger] index_row(sorted, perm, p) == r;
        assert(key_of(vs[r]) == vals[r]);
    }
}

/// An index whose permutation is the identity is an index of a sorted column without the permutation.
proof fn lemma_vindex_sorted(lo: int, starts: Seq<u32>, perm: Seq<u32>, vals: Seq<i64>)
    requires
        kindex_ok(lo, false, starts, perm, vals),
        forall|p: int| 0 <= p < vals.len() ==> #[trigger] perm[p] as int == p,
    ensures
        kindex_ok(lo, true, starts, Seq::empty(), vals),
{
    let m = starts.len() - 1;
    let n = vals.len() as int;
    let e: Seq<u32> = Seq::empty();
    assert forall|p: int| 0 <= p < n implies #[trigger] index_row(true, e, p) == index_row(false, perm, p) by {
        assert(perm[p] as int == p);
    }
    assert forall|j: int, p: int| #![trigger starts[j], index_row(true, e, p)]
        0 <= j < m && starts[j] <= p < starts[j + 1] implies vals[index_row(true, e, p)] == lo + j by {
        assert(starts[0] <= starts[j] && starts[j + 1] <= starts[m]);
        assert(index_row(true, e, p) == index_row(false, perm, p));
    }
    assert forall|j: int, p: int, q: int| #![trigger starts[j], index_row(true, e, p), index_row(true, e, q)]
        0 <= j < m && starts[j] <= p < q < starts[j + 1] implies index_row(true, e, p) < index_row(true, e, q) by {
    }
    assert forall|r: int| 0 <= r < n implies #[trigger] kin_bucket(lo, true, starts, e, vals[r] as int, r) by {
        assert(kin_bucket(lo, false, starts, perm, vals[r] as int, r));
        let p = choose|p: int| starts[vals[r] - lo] <= p < starts[vals[r] - lo + 1] && #[trigger] index_row(false, perm, p) == r;
        let k = vals[r] - lo;
        assert(0 <= k < m);
        assert(starts[0] <= starts[k] && starts[k + 1] <= starts[m]);
        assert(index_row(true, e, p) == index_row(false, perm, p));
    }
}

/// Positions of a filled bucket prefix of another bucket than `j0` differ from the next free position `x` of
/// bucket `j0` (buckets are disjoint: the starts are nondecreasing).
proof fn lemma_other_bucket(s: Seq<u32>, pos: Seq<u32>, j0: int, k: int, p: int)
    requires
        s.len() >= 1,
        pos.len() == s.len() - 1,
        forall|a: int, b: int| 0 <= a <= b < s.len() ==> #[trigger] s[a] <= #[trigger] s[b],
        forall|j: int| 0 <= j < pos.len() ==> s[j] <= #[trigger] pos[j] <= s[j + 1],
        0 <= j0 < pos.len(),
        pos[j0] < s[j0 + 1],
        0 <= k < pos.len(),
        k != j0,
        s[k] <= p < pos[k],
    ensures
        p != pos[j0],
{
    assert(s[j0] <= pos[j0] && s[k] <= pos[k] && pos[k] <= s[k + 1]);
    if k < j0 {
        assert(s[k + 1] <= s[j0]);
    } else {
        assert(s[j0 + 1] <= s[k]);
    }
}

/// The smallest and largest of `vals` (at least one value).
fn min_max(vals: &[i64]) -> (r: (i64, i64))
    requires
        vals@.len() >= 1,
    ensures
        r.0 <= r.1,
        forall|k: int| 0 <= k < vals@.len() ==> r.0 <= #[trigger] vals@[k] <= r.1,
{
    let n = vals.len();
    let mut lo = vals[0];
    let mut hi = vals[0];
    let mut i: usize = 1;
    while i < n
        invariant
            n == vals@.len(),
            1 <= i <= n,
            lo <= hi,
            forall|k: int| 0 <= k < i ==> lo <= #[trigger] vals@[k] <= hi,
        decreases n - i,
    {
        let x = vals[i];
        if x < lo {
            lo = x;
        }
        if x > hi {
            hi = x;
        }
        i += 1;
    }
    (lo, hi)
}

/// `n` zeros.
fn zeros(n: usize) -> (v: Vec<u32>)
    ensures
        v@.len() == n,
        forall|i: int| 0 <= i < n ==> #[trigger] v@[i] == 0,
{
    let mut v: Vec<u32> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            v@.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] v@[k] == 0,
        decreases n - i,
    {
        v.push(0);
        i += 1;
    }
    v
}

/// The count of every key `lo + j` (`j < m`); `None` when a count would exceed `u32`.
fn key_counts(vals: &[i64], lo: i64, hi: i64, m: usize) -> (r: Option<Vec<u32>>)
    requires
        i32::MIN <= lo <= hi <= i32::MAX,
        m as int == hi - lo + 1,
        forall|k: int| 0 <= k < vals@.len() ==> lo <= #[trigger] vals@[k] <= hi,
    ensures
        r matches Some(cs) ==> cs@.len() == m,
{
    let n = vals.len();
    let mut counts = zeros(m);
    let mut r: usize = 0;
    while r < n
        invariant
            n == vals@.len(),
            r <= n,
            counts@.len() == m,
            i32::MIN <= lo <= hi <= i32::MAX,
            m as int == hi - lo + 1,
            forall|k: int| 0 <= k < vals@.len() ==> lo <= #[trigger] vals@[k] <= hi,
        decreases n - r,
    {
        let x = vals[r];
        let j = (x - lo) as usize;
        if counts[j] == u32::MAX {
            return None;
        }
        counts[j] = counts[j] + 1;
        r += 1;
    }
    Some(counts)
}

/// The bucket starts: prefix sums of `counts` (`m + 1` entries, from 0, nondecreasing); `None` when a sum exceeds
/// `u32`.
fn prefix_starts(counts: &Vec<u32>) -> (r: Option<Vec<u32>>)
    ensures
        r matches Some(s) ==> s@.len() == counts@.len() + 1 && s@[0] == 0
            && forall|a: int, b: int| 0 <= a <= b < s@.len() ==> #[trigger] s@[a] <= #[trigger] s@[b],
{
    let m = counts.len();
    let mut s: Vec<u32> = Vec::new();
    s.push(0);
    let mut acc: u64 = 0;
    let mut j: usize = 0;
    while j < m
        invariant
            m == counts@.len(),
            j <= m,
            s@.len() == j + 1,
            s@[0] == 0,
            s@[j as int] == acc,
            acc <= u32::MAX,
            forall|a: int, b: int| 0 <= a <= b < s@.len() ==> #[trigger] s@[a] <= #[trigger] s@[b],
        decreases m - j,
    {
        acc = acc + counts[j] as u64;
        if acc > u32::MAX as u64 {
            return None;
        }
        let ghost s0 = s@;
        s.push(acc as u32);
        proof {
            assert forall|a: int, b: int| 0 <= a <= b < s@.len() implies #[trigger] s@[a] <= #[trigger] s@[b] by {
                if b == j + 1 {
                    if a < b {
                        assert(s0[a] <= s0[j as int]);
                    }
                } else {
                    assert(s0[a] <= s0[b]);
                }
            }
        }
        j += 1;
    }
    Some(s)
}

/// The fill invariant: rows before `r` placed at the filled prefixes `starts[j] .. pos[j]` of their buckets.
pub open spec fn fill_inv(lo: int, s: Seq<u32>, pos: Seq<u32>, perm: Seq<u32>, vals: Seq<i64>, r: int) -> bool {
    &&& fill_shape(s, pos, perm, vals)
    &&& fill_sound(lo, s, pos, perm, vals, r)
    &&& fill_incr(s, pos, perm)
    &&& fill_placed(lo, s, pos, perm, vals, r)
}

/// The shape of the fill state: one free position per bucket inside it, row numbers below `n`.
pub open spec fn fill_shape(s: Seq<u32>, pos: Seq<u32>, perm: Seq<u32>, vals: Seq<i64>) -> bool {
    let m = s.len() - 1;
    let n = vals.len();
    &&& pos.len() == m
    &&& perm.len() == n
    &&& forall|j: int| 0 <= j < m ==> s[j] <= #[trigger] pos[j] <= s[j + 1]
    &&& forall|p: int| 0 <= p < n ==> (#[trigger] perm[p] as int) < n
}

/// Filled positions hold earlier rows of their bucket's key.
pub open spec fn fill_sound(lo: int, s: Seq<u32>, pos: Seq<u32>, perm: Seq<u32>, vals: Seq<i64>, r: int) -> bool {
    forall|j: int, p: int| #![trigger s[j], perm[p]]
        0 <= j < s.len() - 1 && s[j] <= p < pos[j] ==> perm[p] < r && vals[perm[p] as int] == lo + j
}

/// Filled positions of a bucket hold increasing rows.
pub open spec fn fill_incr(s: Seq<u32>, pos: Seq<u32>, perm: Seq<u32>) -> bool {
    forall|j: int, p: int, q: int| #![trigger s[j], perm[p], perm[q]]
        0 <= j < s.len() - 1 && s[j] <= p < q < pos[j] ==> perm[p] < perm[q]
}

/// Every row before `r` is placed.
pub open spec fn fill_placed(lo: int, s: Seq<u32>, pos: Seq<u32>, perm: Seq<u32>, vals: Seq<i64>, r: int) -> bool {
    forall|r1: int| 0 <= r1 < r ==> #[trigger] placed(lo, s, pos, perm, vals[r1] as int, r1)
}

/// Row `r1`, of value `v`, sits in the filled prefix of the bucket of `v`.
pub open spec fn placed(lo: int, s: Seq<u32>, pos: Seq<u32>, perm: Seq<u32>, v: int, r1: int) -> bool {
    exists|p: int| s[v - lo] <= p < pos[v - lo] && #[trigger] perm[p] == r1
}

/// The preconditions of one placement step: row `r` at the free position `pos[j0]` of the bucket `j0` of its key.
pub open spec fn step_pre(lo: int, s: Seq<u32>, pos: Seq<u32>, perm: Seq<u32>, vals: Seq<i64>, r: int, j0: int) -> bool {
    &&& fill_shape(s, pos, perm, vals)
    &&& starts_ok(s, vals.len() as int)
    &&& 0 <= r < vals.len()
    &&& forall|k: int| 0 <= k < vals.len() ==> lo <= #[trigger] vals[k] < lo + s.len() - 1
    &&& j0 == vals[r] - lo
    &&& pos[j0] < s[j0 + 1]
    &&& r < u32::MAX
}

/// The shape after one placement step.
proof fn lemma_step_shape(lo: int, s: Seq<u32>, pos: Seq<u32>, perm: Seq<u32>, vals: Seq<i64>, r: int, j0: int)
    requires
        step_pre(lo, s, pos, perm, vals, r, j0),
    ensures
        0 <= j0 < s.len() - 1,
        0 <= pos[j0] < vals.len(),
        fill_shape(s, pos.update(j0, (pos[j0] + 1) as u32), perm.update(pos[j0] as int, r as u32), vals),
{
    let m = s.len() - 1;
    let n = vals.len() as int;
    let x = pos[j0] as int;
    let pos2 = pos.update(j0, (pos[j0] + 1) as u32);
    let perm2 = perm.update(x, r as u32);
    assert(lo <= vals[r] < lo + m);
    assert(s[j0 + 1] <= s[m]);
    assert forall|j: int| 0 <= j < m implies s[j] <= #[trigger] pos2[j] <= s[j + 1] by {}
    assert forall|p: int| 0 <= p < n implies (#[trigger] perm2[p] as int) < n by {
        if p != x {
            assert(perm[p] < n);
        }
    }
}

/// Soundness after one placement step.
proof fn lemma_step_sound(lo: int, s: Seq<u32>, pos: Seq<u32>, perm: Seq<u32>, vals: Seq<i64>, r: int, j0: int)
    requires
        step_pre(lo, s, pos, perm, vals, r, j0),
        fill_sound(lo, s, pos, perm, vals, r),
    ensures
        fill_sound(lo, s, pos.update(j0, (pos[j0] + 1) as u32), perm.update(pos[j0] as int, r as u32), vals, r + 1),
{
    lemma_step_shape(lo, s, pos, perm, vals, r, j0);
    let m = s.len() - 1;
    let x = pos[j0] as int;
    let pos2 = pos.update(j0, (pos[j0] + 1) as u32);
    let perm2 = perm.update(x, r as u32);
    assert forall|j: int, p: int| #![trigger s[j], perm2[p]]
        0 <= j < m && s[j] <= p < pos2[j] implies perm2[p] < r + 1 && vals[perm2[p] as int] == lo + j by {
        if j == j0 {
            if p != x {
                assert(perm[p] < r && vals[perm[p] as int] == lo + j);
            }
        } else {
            lemma_other_bucket(s, pos, j0, j, p);
            assert(perm[p] < r && vals[perm[p] as int] == lo + j);
        }
    }
}

/// Increasing rows within buckets after one placement step.
proof fn lemma_step_incr(lo: int, s: Seq<u32>, pos: Seq<u32>, perm: Seq<u32>, vals: Seq<i64>, r: int, j0: int)
    requires
        step_pre(lo, s, pos, perm, vals, r, j0),
        fill_sound(lo, s, pos, perm, vals, r),
        fill_incr(s, pos, perm),
    ensures
        fill_incr(s, pos.update(j0, (pos[j0] + 1) as u32), perm.update(pos[j0] as int, r as u32)),
{
    lemma_step_shape(lo, s, pos, perm, vals, r, j0);
    let m = s.len() - 1;
    let x = pos[j0] as int;
    let pos2 = pos.update(j0, (pos[j0] + 1) as u32);
    let perm2 = perm.update(x, r as u32);
    assert forall|j: int, p: int, q: int| #![trigger s[j], perm2[p], perm2[q]]
        0 <= j < m && s[j] <= p < q < pos2[j] implies perm2[p] < perm2[q] by {
        if j == j0 {
            assert(perm[p] < r);
            if q != x {
                assert(perm[p] < perm[q]);
            }
        } else {
            lemma_other_bucket(s, pos, j0, j, p);
            lemma_other_bucket(s, pos, j0, j, q);
            assert(perm[p] < perm[q]);
        }
    }
}

/// Every row up to `r` placed after one placement step.
proof fn lemma_step_placed(lo: int, s: Seq<u32>, pos: Seq<u32>, perm: Seq<u32>, vals: Seq<i64>, r: int, j0: int)
    requires
        step_pre(lo, s, pos, perm, vals, r, j0),
        fill_placed(lo, s, pos, perm, vals, r),
    ensures
        fill_placed(lo, s, pos.update(j0, (pos[j0] + 1) as u32), perm.update(pos[j0] as int, r as u32), vals, r + 1),
{
    lemma_step_shape(lo, s, pos, perm, vals, r, j0);
    let m = s.len() - 1;
    let x = pos[j0] as int;
    let pos2 = pos.update(j0, (pos[j0] + 1) as u32);
    let perm2 = perm.update(x, r as u32);
    assert forall|r1: int| 0 <= r1 < r + 1 implies #[trigger] placed(lo, s, pos2, perm2, vals[r1] as int, r1) by {
        if r1 == r {
            assert(perm2[x] == r1);
            assert(s[vals[r1] - lo] <= x < pos2[vals[r1] - lo]);
        } else {
            assert(placed(lo, s, pos, perm, vals[r1] as int, r1));
            let k = vals[r1] - lo;
            assert(lo <= vals[r1] < lo + m);
            let p = choose|p: int| s[vals[r1] - lo] <= p < pos[vals[r1] - lo] && #[trigger] perm[p] == r1;
            if k == j0 {
                assert(p != x);
            } else {
                lemma_other_bucket(s, pos, j0, k, p);
            }
            assert(perm2[p] == r1);
            assert(s[k] <= p < pos2[k]);
        }
    }
}

/// One placement step keeps the fill invariant: row `r` at position `x = pos[j0]` of bucket `j0` of its value.
proof fn lemma_fill_step(lo: int, s: Seq<u32>, pos: Seq<u32>, perm: Seq<u32>, vals: Seq<i64>, r: int, j0: int)
    requires
        fill_inv(lo, s, pos, perm, vals, r),
        step_pre(lo, s, pos, perm, vals, r, j0),
    ensures
        fill_inv(lo, s, pos.update(j0, (pos[j0] + 1) as u32), perm.update(pos[j0] as int, r as u32), vals, r + 1),
{
    lemma_step_shape(lo, s, pos, perm, vals, r, j0);
    lemma_step_sound(lo, s, pos, perm, vals, r, j0);
    lemma_step_incr(lo, s, pos, perm, vals, r, j0);
    lemma_step_placed(lo, s, pos, perm, vals, r, j0);
}

/// The filled buckets (every `pos[j]` at the end of its bucket) give an index of `vals`.
proof fn lemma_fill_done(lo: int, s: Seq<u32>, pos: Seq<u32>, perm: Seq<u32>, vals: Seq<i64>)
    requires
        fill_inv(lo, s, pos, perm, vals, vals.len() as int),
        starts_ok(s, vals.len() as int),
        forall|k: int| 0 <= k < vals.len() ==> lo <= #[trigger] vals[k] < lo + s.len() - 1,
        forall|j: int| 0 <= j < pos.len() ==> #[trigger] pos[j] == s[j + 1],
    ensures
        kindex_ok(lo, false, s, perm, vals),
{
    let m = s.len() - 1;
    let n = vals.len() as int;
    assert forall|j: int, p: int| #![trigger s[j], index_row(false, perm, p)]
        0 <= j < m && s[j] <= p < s[j + 1] implies vals[index_row(false, perm, p)] == lo + j by {
        assert(pos[j] == s[j + 1]);
        assert(vals[perm[p] as int] == lo + j);
    }
    assert forall|j: int, p: int, q: int| #![trigger s[j], index_row(false, perm, p), index_row(false, perm, q)]
        0 <= j < m && s[j] <= p < q < s[j + 1] implies index_row(false, perm, p) < index_row(false, perm, q) by {
        assert(pos[j] == s[j + 1]);
        assert(perm[p] < perm[q]);
    }
    assert forall|r: int| 0 <= r < n implies #[trigger] kin_bucket(lo, false, s, perm, vals[r] as int, r) by {
        assert(placed(lo, s, pos, perm, vals[r] as int, r));
        let k = vals[r] - lo;
        assert(0 <= k < m);
        let p = choose|p: int| s[vals[r] - lo] <= p < pos[vals[r] - lo] && #[trigger] perm[p] == r;
        assert(pos[k] == s[k + 1]);
        assert(index_row(false, perm, p) == r);
    }
}

/// Every row placed at the next free position of its key's bucket (stable); `None` when a bucket overflows or is
/// left unfilled (never for correct counts).
fn place_rows(vals: &[i64], lo: i64, starts: &Vec<u32>) -> (r: Option<Vec<u32>>)
    requires
        starts_ok(starts@, vals@.len() as int),
        vals@.len() < u32::MAX,
        starts@.len() <= u32::MAX,
        i32::MIN <= lo <= i32::MAX,
        forall|k: int| 0 <= k < vals@.len() ==> lo <= #[trigger] vals@[k] < lo + starts@.len() - 1,
    ensures
        r matches Some(perm) ==> kindex_ok(lo as int, false, starts@, perm@, vals@),
{
    let n = vals.len();
    let m = starts.len() - 1;
    let ghost s = starts@;
    let mut pos: Vec<u32> = Vec::with_capacity(m);
    let mut j: usize = 0;
    while j < m
        invariant
            m == s.len() - 1,
            s == starts@,
            j <= m,
            pos@.len() == j,
            forall|k: int| 0 <= k < j ==> #[trigger] pos@[k] == s[k],
        decreases m - j,
    {
        pos.push(starts[j]);
        j += 1;
    }
    let mut perm = zeros(n);
    proof {
        assert forall|j: int| 0 <= j < m implies s[j] <= #[trigger] pos@[j] <= s[j + 1] by {
            assert(s[j] <= s[j + 1]);
        }
        assert forall|p: int| 0 <= p < n implies (#[trigger] perm@[p] as int) < n by {}
    }
    let mut r: usize = 0;
    while r < n
        invariant
            n == vals@.len(),
            n < u32::MAX,
            m == s.len() - 1,
            s == starts@,
            starts_ok(s, n as int),
            s.len() <= u32::MAX,
            i32::MIN <= lo <= i32::MAX,
            forall|k: int| 0 <= k < vals@.len() ==> lo <= #[trigger] vals@[k] < lo + s.len() - 1,
            r <= n,
            fill_inv(lo as int, s, pos@, perm@, vals@, r as int),
        decreases n - r,
    {
        let x = vals[r];
        proof {
            assert(lo <= vals@[r as int] < lo + s.len() - 1);
        }
        let j0 = (x - lo) as usize;
        let at = pos[j0];
        if at >= starts[j0 + 1] {
            return None;
        }
        proof {
            assert(step_pre(lo as int, s, pos@, perm@, vals@, r as int, j0 as int));
            lemma_fill_step(lo as int, s, pos@, perm@, vals@, r as int, j0 as int);
        }
        perm.set(at as usize, r as u32);
        pos.set(j0, at + 1);
        r += 1;
    }
    let mut k: usize = 0;
    while k < m
        invariant
            m == s.len() - 1,
            s == starts@,
            pos@.len() == m,
            k <= m,
            forall|i: int| 0 <= i < k ==> #[trigger] pos@[i] == s[i + 1],
        decreases m - k,
    {
        if pos[k] != starts[k + 1] {
            return None;
        }
        k += 1;
    }
    proof {
        lemma_fill_done(lo as int, s, pos@, perm@, vals@);
    }
    Some(perm)
}

/// Whether the permutation is the identity (the column is sorted ascending).
fn is_identity(perm: &Vec<u32>) -> (b: bool)
    ensures
        b ==> forall|p: int| 0 <= p < perm@.len() ==> #[trigger] perm@[p] as int == p,
{
    let n = perm.len();
    let mut p: usize = 0;
    while p < n
        invariant
            n == perm@.len(),
            p <= n,
            forall|i: int| 0 <= i < p ==> #[trigger] perm@[i] as int == i,
        decreases n - p,
    {
        if perm[p] as usize != p {
            return false;
        }
        p += 1;
    }
    true
}

/// The key index of the values `vals`: `(lo, sorted, starts, perm)` (`perm` empty when sorted); `None` when the
/// checks fail (no values, `u32::MAX` values or more, keys outside `i32`, a key range above `range_cap`).
pub fn build_index(vals: &[i64]) -> (r: Option<(i64, bool, Vec<u32>, Vec<u32>)>)
    ensures
        r matches Some(ix) ==> kindex_ok(ix.0 as int, ix.1, ix.2@, ix.3@, vals@) && ix.2@.len() <= u32::MAX
            && vals@.len() < u32::MAX,
{
    let n = vals.len();
    if n == 0 || n >= u32::MAX as usize {
        return None;
    }
    let (lo, hi) = min_max(vals);
    if lo < i32::MIN as i64 || hi > i32::MAX as i64 {
        return None;
    }
    let range: u64 = (hi - lo) as u64 + 1;
    if range > 4 * (n as u64) + 1024 || range >= u32::MAX as u64 {
        return None;
    }
    let m = range as usize;
    if m as u64 != range {
        return None;
    }
    let counts = match key_counts(vals, lo, hi, m) {
        Some(cs) => cs,
        None => return None,
    };
    let starts = match prefix_starts(&counts) {
        Some(s) => s,
        None => return None,
    };
    if starts[m] as usize != n {
        return None;
    }
    assert(starts@.len() <= u32::MAX);
    let perm = match place_rows(vals, lo, &starts) {
        Some(p) => p,
        None => return None,
    };
    if is_identity(&perm) {
        proof {
            lemma_vindex_sorted(lo as int, starts@, perm@, vals@);
        }
        let e: Vec<u32> = Vec::new();
        assert(e@ =~= Seq::<u32>::empty());
        Some((lo, true, starts, e))
    } else {
        Some((lo, false, starts, perm))
    }
}

} // verus!
