//! Stable counting sort of positions by a bucket id: bucket offsets and, per bucket, its positions ascending.
//!
//! `csr_perm(bk, nbk)` returns `(off, perm)`: bucket `b` owns `perm[off[b] .. off[b + 1])`, which lists the positions
//! `x` with `bk[x] == b` in ascending order (`csr_ok`, with the ghost lists `ls[b]`). Two passes over `bk` (counts,
//! then placement) and one over the buckets (offsets): `O(n + nbk)` time, `O(n + nbk)` memory.
use vstd::prelude::*;

verus! {

/// The number of positions `y < x` with bucket `b`.
pub open spec fn bcount(bk: Seq<u32>, b: int, x: int) -> int
    decreases x,
{
    if x <= 0 { 0 } else { bcount(bk, b, x - 1) + if bk[x - 1] as int == b { 1int } else { 0int } }
}

/// `Σ_{b < m} bcount(bk, b, x)`.
pub open spec fn bsum(bk: Seq<u32>, m: int, x: int) -> int
    decreases m,
{
    if m <= 0 { 0 } else { bsum(bk, m - 1, x) + bcount(bk, m - 1, x) }
}

/// The result of a counting sort: bucket `b`'s slice `perm[off[b] .. off[b + 1])` is the list `ls[b]`, the positions
/// with bucket `b`, ascending; every position is in its bucket's list.
pub open spec fn csr_ok(bk: Seq<u32>, nbk: int, off: Seq<usize>, perm: Seq<usize>, ls: Seq<Seq<int>>) -> bool {
    let n = bk.len() as int;
    &&& off.len() == nbk + 1 && ls.len() == nbk && perm.len() == n && off[0] == 0 && off[nbk] == n
    &&& forall|b: int| 0 <= b < nbk ==> off[b] + (#[trigger] ls[b]).len() == off[b + 1]
    &&& forall|b: int, i: int| 0 <= b < nbk && 0 <= i < ls[b].len() ==>
            perm[off[b] + i] as int == #[trigger] ls[b][i] && 0 <= ls[b][i] < n && bk[ls[b][i]] as int == b
    &&& forall|b: int, i: int, j: int| 0 <= b < nbk && 0 <= i < j < ls[b].len() ==> #[trigger] ls[b][i] < #[trigger] ls[b][j]
    &&& forall|x: int| 0 <= x < n ==> #[trigger] ls[bk[x] as int].contains(x)
    &&& forall|y: int| 0 <= y < n ==> (#[trigger] perm[y] as int) < n
    &&& forall|x: int| 0 <= x < n ==> (#[trigger] bk[x] as int) < nbk
}

/// The shape of a counting sort.
pub proof fn lemma_csr_wf(bk: Seq<u32>, nbk: int, off: Seq<usize>, perm: Seq<usize>, ls: Seq<Seq<int>>)
    requires csr_ok(bk, nbk, off, perm, ls),
    ensures
        off.len() == nbk + 1, ls.len() == nbk, perm.len() == bk.len(), off[0] == 0, off[nbk] == bk.len(),
        forall|b: int| 0 <= b < nbk ==> off[b] + (#[trigger] ls[b]).len() == off[b + 1],
        forall|b: int, c: int| 0 <= b <= c <= nbk ==> #[trigger] off[b] <= #[trigger] off[c],
        forall|y: int| 0 <= y < bk.len() ==> (#[trigger] perm[y] as int) < bk.len(),
{
    reveal(csr_ok);
    assert forall|b: int, c: int| 0 <= b <= c <= nbk implies #[trigger] off[b] <= #[trigger] off[c] by {
        assert forall|d: int| 0 <= d < nbk implies #[trigger] off[d] <= off[d + 1] by {
            assert(off[d] + ls[d].len() == off[d + 1]);
        }
        lemma_off_mono(off, nbk, b, c);
    }
}

/// Entry `i` of bucket `b`'s list: its slot and its bucket.
pub proof fn lemma_csr_at(bk: Seq<u32>, nbk: int, off: Seq<usize>, perm: Seq<usize>, ls: Seq<Seq<int>>, b: int, i: int)
    requires csr_ok(bk, nbk, off, perm, ls), 0 <= b < nbk, 0 <= i < ls[b].len(),
    ensures
        off[b] + ls[b].len() == off[b + 1], perm[off[b] + i] as int == ls[b][i], 0 <= ls[b][i] < bk.len(),
        bk[ls[b][i]] as int == b,
{
    reveal(csr_ok);
}

/// The slot of position `q` of bucket `b`'s slice holds a position with bucket `b`.
pub proof fn lemma_csr_slot(bk: Seq<u32>, nbk: int, off: Seq<usize>, perm: Seq<usize>, ls: Seq<Seq<int>>, b: int, q: int)
    requires csr_ok(bk, nbk, off, perm, ls), 0 <= b < nbk, off[b] <= q < off[b + 1],
    ensures 0 <= perm[q] < bk.len(), bk[perm[q] as int] as int == b, perm[q] as int == ls[b][q - off[b]],
{
    reveal(csr_ok);
    let i = q - off[b];
    assert(perm[off[b] + i] as int == ls[b][i]);
}

/// Bucket lists ascend.
pub proof fn lemma_csr_asc(bk: Seq<u32>, nbk: int, off: Seq<usize>, perm: Seq<usize>, ls: Seq<Seq<int>>, b: int, i: int, j: int)
    requires csr_ok(bk, nbk, off, perm, ls), 0 <= b < nbk, 0 <= i < j < ls[b].len(),
    ensures ls[b][i] < ls[b][j],
{
    reveal(csr_ok);
}

/// The slot of position `x` in its bucket's slice.
pub open spec fn csr_pos(bk: Seq<u32>, off: Seq<usize>, ls: Seq<Seq<int>>, x: int) -> int {
    off[bk[x] as int] + choose|i: int| 0 <= i < ls[bk[x] as int].len() && ls[bk[x] as int][i] == x
}

/// Position `x` lies in its bucket's slice, at `csr_pos`.
pub proof fn lemma_csr_find(bk: Seq<u32>, nbk: int, off: Seq<usize>, perm: Seq<usize>, ls: Seq<Seq<int>>, x: int) -> (i: int)
    requires csr_ok(bk, nbk, off, perm, ls), 0 <= x < bk.len(),
    ensures
        0 <= bk[x] < nbk, 0 <= i < ls[bk[x] as int].len(), ls[bk[x] as int][i] == x, csr_pos(bk, off, ls, x) == off[bk[x] as int] + i,
        off[bk[x] as int] <= off[bk[x] as int] + i < off[bk[x] as int + 1], perm[off[bk[x] as int] + i] as int == x,
        off[bk[x] as int + 1] <= bk.len(),
{
    reveal(csr_ok);
    let b = bk[x] as int;
    assert(b < nbk);
    assert(ls[b].contains(x));
    let i = choose|i: int| 0 <= i < ls[b].len() && ls[b][i] == x;
    lemma_csr_wf(bk, nbk, off, perm, ls);
    assert(off[b + 1] <= off[nbk]);
    i
}

proof fn lemma_bcount_bounds(bk: Seq<u32>, b: int, x: int, y: int)
    requires 0 <= x <= y,
    ensures 0 <= bcount(bk, b, x) <= x, bcount(bk, b, x) <= bcount(bk, b, y),
    decreases y,
{
    if y > x {
        lemma_bcount_bounds(bk, b, x, y - 1);
    } else if x > 0 {
        lemma_bcount_bounds(bk, b, x - 1, x - 1);
    }
}

proof fn lemma_bsum_step(bk: Seq<u32>, m: int, x: int)
    requires 0 <= x < bk.len(), m >= 0,
    ensures bsum(bk, m, x + 1) == bsum(bk, m, x) + if (bk[x] as int) < m { 1int } else { 0int },
    decreases m,
{
    if m > 0 {
        lemma_bsum_step(bk, m - 1, x);
    }
}

proof fn lemma_bsum_total(bk: Seq<u32>, m: int, x: int)
    requires 0 <= x <= bk.len(), m >= 0, forall|y: int| 0 <= y < bk.len() ==> (#[trigger] bk[y] as int) < m,
    ensures bsum(bk, m, x) == x,
    decreases x,
{
    if x > 0 {
        lemma_bsum_total(bk, m, x - 1);
        lemma_bsum_step(bk, m, x - 1);
    } else {
        lemma_bsum_zero(bk, m);
    }
}

proof fn lemma_bsum_zero(bk: Seq<u32>, m: int)
    requires m >= 0,
    ensures bsum(bk, m, 0) == 0,
    decreases m,
{
    if m > 0 { lemma_bsum_zero(bk, m - 1); }
}

proof fn lemma_bsum_mono(bk: Seq<u32>, m1: int, m2: int, x: int)
    requires 0 <= m1 <= m2, x >= 0,
    ensures bsum(bk, m1, x) <= bsum(bk, m2, x),
    decreases m2,
{
    if m2 > m1 {
        lemma_bsum_mono(bk, m1, m2 - 1, x);
        lemma_bcount_bounds(bk, m2 - 1, x, x);
    }
}

/// Monotone adjacent offsets are monotone across buckets.
pub proof fn lemma_off_mono(off: Seq<usize>, nbk: int, b: int, c: int)
    requires off.len() == nbk + 1, 0 <= b <= c <= nbk, forall|d: int| 0 <= d < nbk ==> #[trigger] off[d] <= off[d + 1],
    ensures off[b] <= off[c],
    decreases c - b,
{
    if c > b {
        lemma_off_mono(off, nbk, b, c - 1);
        assert(off[c - 1] <= off[c]);
    }
}

/// The placement invariant after the first `x` positions: bucket `c` has filled `[off[c], fill[c])` with its list.
pub open spec fn place_inv(s: Seq<u32>, nbk: int, off: Seq<usize>, fill: Seq<usize>, perm: Seq<usize>, ls: Seq<Seq<int>>, x: int) -> bool {
    let n = s.len() as int;
    &&& 0 <= x <= n && fill.len() == nbk && off.len() == nbk + 1 && perm.len() == n && ls.len() == nbk
    &&& off[0] == 0 && off[nbk] == n
    &&& forall|y: int| 0 <= y < n ==> (#[trigger] s[y] as int) < nbk
    &&& forall|c: int| 0 <= c < nbk ==> #[trigger] off[c] + bcount(s, c, n) == off[c + 1]
    &&& forall|d: int| 0 <= d < nbk ==> #[trigger] off[d] <= off[d + 1]
    &&& forall|c: int| 0 <= c < nbk ==> #[trigger] fill[c] as int == off[c] + bcount(s, c, x) && ls[c].len() == bcount(s, c, x)
    &&& forall|c: int, i: int| 0 <= c < nbk && 0 <= i < ls[c].len() ==>
            perm[off[c] + i] as int == #[trigger] ls[c][i] && 0 <= ls[c][i] < x && s[ls[c][i]] as int == c
    &&& forall|c: int, i: int, j: int| 0 <= c < nbk && 0 <= i < j < ls[c].len() ==> #[trigger] ls[c][i] < #[trigger] ls[c][j]
    &&& forall|y: int| 0 <= y < x ==> #[trigger] ls[s[y] as int].contains(y)
    &&& forall|y: int| 0 <= y < n ==> (#[trigger] perm[y] as int) < n
}

/// The free slot of position `x`'s bucket lies inside that bucket's range.
proof fn lemma_slot(s: Seq<u32>, nbk: int, off: Seq<usize>, fill: Seq<usize>, perm: Seq<usize>, ls: Seq<Seq<int>>, x: int)
    requires place_inv(s, nbk, off, fill, perm, ls, x), x < s.len(),
    ensures ({
        let b = s[x] as int;
        &&& 0 <= b < nbk
        &&& off[b] <= fill[b] < off[b + 1] <= s.len()
        &&& bcount(s, b, x + 1) == bcount(s, b, x) + 1
    }),
{
    let b = s[x] as int;
    let n = s.len() as int;
    lemma_bcount_bounds(s, b, x + 1, n);
    lemma_bcount_bounds(s, b, x, x);
    assert(fill[b] as int == off[b] + bcount(s, b, x));
    assert(off[b] + bcount(s, b, n) == off[b + 1]);
    lemma_off_mono(off, nbk, b + 1, nbk);
}

/// Placing position `x` at its bucket's free slot keeps the invariant.
proof fn lemma_place_step(s: Seq<u32>, nbk: int, off: Seq<usize>, fill: Seq<usize>, perm: Seq<usize>, ls: Seq<Seq<int>>, x: int)
    requires place_inv(s, nbk, off, fill, perm, ls, x), x < s.len(),
    ensures ({
        let b = s[x] as int;
        let p = fill[b] as int;
        place_inv(s, nbk, off, fill.update(b, (p + 1) as usize), perm.update(p, x as usize), ls.update(b, ls[b].push(x)), x + 1)
    }),
{
    let b = s[x] as int;
    let p = fill[b] as int;
    lemma_slot(s, nbk, off, fill, perm, ls, x);
    let fill2 = fill.update(b, (p + 1) as usize);
    let perm2 = perm.update(p, x as usize);
    let ls2 = ls.update(b, ls[b].push(x));
    assert forall|c: int| 0 <= c < nbk implies #[trigger] fill2[c] as int == off[c] + bcount(s, c, x + 1)
        && ls2[c].len() == bcount(s, c, x + 1) by {
        assert(fill[c] as int == off[c] + bcount(s, c, x));
    }
    assert forall|c: int, i: int| 0 <= c < nbk && 0 <= i < ls2[c].len() implies
        perm2[off[c] + i] as int == #[trigger] ls2[c][i] && 0 <= ls2[c][i] < x + 1 && s[ls2[c][i]] as int == c by {
        assert(fill[c] as int == off[c] + bcount(s, c, x));
        if c == b {
            if i < ls[c].len() {
                assert(ls2[c][i] == ls[c][i]);
            }
        } else {
            assert(ls2[c][i] == ls[c][i]);
            // bucket c's slot lies in [off[c], off[c + 1]), away from bucket b's free slot
            lemma_bcount_bounds(s, c, x, s.len() as int);
            assert(off[c] + bcount(s, c, s.len() as int) == off[c + 1]);
            if c < b { lemma_off_mono(off, nbk, c + 1, b); } else { lemma_off_mono(off, nbk, b + 1, c); }
        }
    }
    assert forall|c: int, i: int, j: int| 0 <= c < nbk && 0 <= i < j < ls2[c].len() implies
        #[trigger] ls2[c][i] < #[trigger] ls2[c][j] by {
        if c == b && j == ls[c].len() {
            assert(ls2[c][i] == ls[c][i]);
        } else if c == b {
            assert(ls2[c][i] == ls[c][i] && ls2[c][j] == ls[c][j]);
        }
    }
    assert forall|y: int| 0 <= y < x + 1 implies #[trigger] ls2[s[y] as int].contains(y) by {
        if y == x {
            assert(ls2[b][ls[b].len() as int] == y);
        } else {
            let c = s[y] as int;
            assert(ls[c].contains(y));
            let k = choose|k: int| 0 <= k < ls[c].len() && ls[c][k] == y;
            assert(ls2[c][k] == y);
        }
    }
}

/// The counting sort (see the module header).
pub fn csr_perm(bk: &Vec<u32>, nbk: usize) -> (r: (Vec<usize>, Vec<usize>, Ghost<Seq<Seq<int>>>))
    requires
        nbk < usize::MAX,
        forall|x: int| 0 <= x < bk@.len() ==> (#[trigger] bk@[x] as int) < nbk,
    ensures
        csr_ok(bk@, nbk as int, r.0@, r.1@, r.2@),
{
    let n = bk.len();
    let ghost s = bk@;
    // 1. counts
    let mut cnt: Vec<usize> = vec![0usize; nbk];
    let mut x: usize = 0;
    while x < n
        invariant
            n == s.len(), s == bk@, x <= n, cnt@.len() == nbk,
            forall|y: int| 0 <= y < n ==> (#[trigger] s[y] as int) < nbk,
            forall|b: int| 0 <= b < nbk ==> #[trigger] cnt@[b] as int == bcount(s, b, x as int),
        decreases n - x,
    {
        let b = bk[x] as usize;
        proof {
            lemma_bcount_bounds(s, b as int, x as int, x as int);
        }
        cnt.set(b, cnt[b] + 1);
        x = x + 1;
        proof {
            assert forall|c: int| 0 <= c < nbk implies #[trigger] cnt@[c] as int == bcount(s, c, x as int) by {}
        }
    }
    // 2. offsets: off[b] = Σ_{c < b} count(c)
    let mut off: Vec<usize> = Vec::with_capacity(nbk + 1);
    off.push(0);
    proof {
        lemma_bsum_total(s, nbk as int, n as int);
        lemma_bsum_zero(s, 0);
    }
    let mut b: usize = 0;
    while b < nbk
        invariant
            n == s.len(), b <= nbk, cnt@.len() == nbk, off@.len() == b + 1, bsum(s, nbk as int, n as int) == n,
            forall|c: int| 0 <= c < nbk ==> #[trigger] cnt@[c] as int == bcount(s, c, n as int),
            forall|c: int| 0 <= c <= b ==> #[trigger] off@[c] as int == bsum(s, c, n as int),
        decreases nbk - b,
    {
        proof {
            lemma_bsum_mono(s, b + 1, nbk as int, n as int);
        }
        let o = off[b] + cnt[b];
        off.push(o);
        b = b + 1;
    }
    // 3. placement: fill[b] is the next free slot of bucket b
    let mut fill = cnt;
    let mut b: usize = 0;
    while b < nbk
        invariant
            b <= nbk, fill@.len() == nbk, off@.len() == nbk + 1,
            forall|c: int| 0 <= c < b ==> #[trigger] fill@[c] == off@[c],
        decreases nbk - b,
    {
        fill.set(b, off[b]);
        b = b + 1;
    }
    let mut perm: Vec<usize> = vec![0usize; n];
    let ghost mut ls: Seq<Seq<int>> = Seq::new(nbk as nat, |c: int| Seq::<int>::empty());
    proof {
        assert forall|c: int| 0 <= c < nbk implies #[trigger] off@[c] + bcount(s, c, n as int) == off@[c + 1] by {}
        assert forall|d: int| 0 <= d < nbk implies #[trigger] off@[d] <= off@[d + 1] by {
            lemma_bcount_bounds(s, d, n as int, n as int);
            assert(off@[d] + bcount(s, d, n as int) == off@[d + 1]);
        }
        assert(off@[nbk as int] == n);
        assert(place_inv(s, nbk as int, off@, fill@, perm@, ls, 0));
    }
    let mut x: usize = 0;
    while x < n
        invariant
            n == s.len(), s == bk@, x <= n, place_inv(s, nbk as int, off@, fill@, perm@, ls, x as int),
        decreases n - x,
    {
        let b = bk[x] as usize;
        proof { lemma_slot(s, nbk as int, off@, fill@, perm@, ls, x as int); }
        let p = fill[b];
        proof { lemma_place_step(s, nbk as int, off@, fill@, perm@, ls, x as int); }
        perm.set(p, x);
        fill.set(b, p + 1);
        proof { ls = ls.update(b as int, ls[b as int].push(x as int)); }
        x = x + 1;
    }
    proof {
        assert forall|c: int| 0 <= c < nbk implies off@[c] + (#[trigger] ls[c]).len() == off@[c + 1] by {
            assert(fill@[c] as int == off@[c] + bcount(s, c, n as int));
        }
        reveal(csr_ok);
    }
    (off, perm, Ghost(ls))
}

} // verus!
