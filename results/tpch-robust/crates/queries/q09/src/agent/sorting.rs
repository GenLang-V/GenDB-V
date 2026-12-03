//! The orders the query sorts by, and a stable bottom-up merge sort of the indices `0..n` by one of them
//! (`IdxOrder::before`, `O(n log n)` calls): nation rows by (name, row), group slots by name, output entries by
//! name then year descending.
//!
//! The sort proves only its shape (`n` indices out); the caller checks what it needs of the result on the data (that
//! it is a permutation, `is_perm`, and that adjacent indices are in order), so no law of an order is proved here.
use vstd::prelude::*;
use crate::exec::text::lex_cmp_exec;
use crate::spec::text::lex_cmp;
use crate::agent::entries::Entry;
use std::sync::Arc;

verus! {

/// A strict order on indices, as the caller defines it (any answer for indices out of the caller's range).
pub trait IdxOrder {
    fn before(&self, a: usize, b: usize) -> bool;
}

/// Text values in place (`offs[r]..offs[r + 1]` of `bytes`) with the first eight bytes of each as a big-endian key
/// (`prefix8`): unequal keys order the values as `lex_cmp` does, equal keys leave it to the bytes.
pub struct NameKeys {
    pub offs: &'static [i64],
    pub bytes: &'static [u8],
    pub pk: Vec<u64>,
}

/// The first eight bytes of `b[s..e]` as a big-endian number, missing bytes as zero.
pub fn prefix8(b: &[u8], s: usize, e: usize) -> u64 {
    let mut k: u64 = 0;
    let mut i: usize = 0;
    while i < 8
        invariant i <= 8,
        decreases 8 - i,
    {
        let x: u64 = if s <= e && e <= b.len() && i < e - s { b[s + i] as u64 } else { 0 };
        k = (k << 8u64) | x;
        i = i + 1;
    }
    k
}

/// The keys of the values `0..n` of a text column.
pub fn name_keys(offs: &'static [i64], bytes: &'static [u8], n: usize) -> (k: NameKeys) {
    let mut pk: Vec<u64> = Vec::with_capacity(n);
    let mut r: usize = 0;
    while r < n
        invariant r <= n,
        decreases n - r,
    {
        let key = if r + 1 < offs.len() && 0 <= offs[r] && offs[r] <= offs[r + 1] {
            prefix8(bytes, offs[r] as usize, offs[r + 1] as usize)
        } else {
            0
        };
        pk.push(key);
        r = r + 1;
    }
    NameKeys { offs, bytes, pk }
}

/// `-1`, `0`, `1`: the order of values `a` and `b` (`0` also for values out of range).
pub fn name_cmp(k: &NameKeys, a: usize, b: usize) -> i8 {
    if a >= k.pk.len() || b >= k.pk.len() || a + 1 >= k.offs.len() || b + 1 >= k.offs.len() {
        return 0;
    }
    if k.pk[a] != k.pk[b] {
        return if k.pk[a] < k.pk[b] { -1 } else { 1 };
    }
    let (s1, e1, s2, e2) = (k.offs[a], k.offs[a + 1], k.offs[b], k.offs[b + 1]);
    if s1 < 0 || s1 > e1 || e1 as u64 > k.bytes.len() as u64 || s2 < 0 || s2 > e2 || e2 as u64 > k.bytes.len() as u64 {
        return 0;
    }
    lex_cmp_range(k.bytes, s1 as usize, e1 as usize, s2 as usize, e2 as usize)
}

/// `lex_cmp` of the byte ranges `s1..e1` and `s2..e2` of `b`.
pub fn lex_cmp_range(b: &[u8], s1: usize, e1: usize, s2: usize, e2: usize) -> (r: i8)
    requires s1 <= e1 <= b@.len(), s2 <= e2 <= b@.len(),
    ensures r as int == lex_cmp(b@.subrange(s1 as int, e1 as int), b@.subrange(s2 as int, e2 as int)),
{
    let ghost a0 = b@.subrange(s1 as int, e1 as int);
    let ghost b0 = b@.subrange(s2 as int, e2 as int);
    let n1 = e1 - s1;
    let n2 = e2 - s2;
    proof {
        assert(a0.subrange(0, n1 as int) =~= a0);
        assert(b0.subrange(0, n2 as int) =~= b0);
    }
    let mut i: usize = 0;
    while i < n1 && i < n2
        invariant
            i <= n1, i <= n2, n1 == e1 - s1, n2 == e2 - s2, s1 <= e1 <= b@.len(), s2 <= e2 <= b@.len(),
            a0 == b@.subrange(s1 as int, e1 as int), b0 == b@.subrange(s2 as int, e2 as int),
            lex_cmp(a0.subrange(i as int, n1 as int), b0.subrange(i as int, n2 as int)) == lex_cmp(a0, b0),
        decreases n1 - i,
    {
        let ghost sa = a0.subrange(i as int, n1 as int);
        let ghost sb = b0.subrange(i as int, n2 as int);
        let x = b[s1 + i];
        let y = b[s2 + i];
        proof { assert(sa[0] == x); assert(sb[0] == y); }
        if x < y {
            return -1;
        } else if x > y {
            return 1;
        }
        proof {
            assert(sa.drop_first() =~= a0.subrange(i + 1, n1 as int));
            assert(sb.drop_first() =~= b0.subrange(i + 1, n2 as int));
        }
        i = i + 1;
    }
    proof {
        let sa = a0.subrange(i as int, n1 as int);
        let sb = b0.subrange(i as int, n2 as int);
        assert(sa.len() == n1 - i && sb.len() == n2 - i);
    }
    if i < n1 { 1 } else if i < n2 { -1 } else { 0 }
}

/// Nation rows in the order of (name, row).
pub struct ByNameRow {
    pub k: NameKeys,
}

impl IdxOrder for ByNameRow {
    fn before(&self, a: usize, b: usize) -> bool {
        let c = name_cmp(&self.k, a, b);
        c < 0 || (c == 0 && a < b)
    }
}

/// Rows `rows` of a text column in the order of (name, row), by position.
pub struct ByNameRowSub {
    pub k: Arc<NameKeys>,
    pub rows: Vec<usize>,
}

impl IdxOrder for ByNameRowSub {
    fn before(&self, a: usize, b: usize) -> bool {
        if a >= self.rows.len() || b >= self.rows.len() {
            return false;
        }
        let (x, y) = (self.rows[a], self.rows[b]);
        let c = name_cmp(&*self.k, x, y);
        c < 0 || (c == 0 && x < y)
    }
}

/// Entries in output order (`entry_lt`): by name, then year descending.
pub struct ByEntry<'a> {
    pub k: NameKeys,
    pub es: &'a Vec<Entry>,
}

impl<'a> IdxOrder for ByEntry<'a> {
    fn before(&self, a: usize, b: usize) -> bool {
        if a >= self.es.len() || b >= self.es.len() {
            return false;
        }
        let (e, f) = (self.es[a], self.es[b]);
        if e.a == f.a {
            return e.y > f.y;
        }
        name_cmp(&self.k, e.a, f.a) < 0
    }
}

/// The strict order of keys `k`, by position.
pub struct ByU64 {
    pub k: Vec<u64>,
}

impl IdxOrder for ByU64 {
    fn before(&self, a: usize, b: usize) -> bool {
        a < self.k.len() && b < self.k.len() && (self.k[a] < self.k[b] || (self.k[a] == self.k[b] && a < b))
    }
}

/// The indices `0..n` merge-sorted by `k.before` (stable: equal indices keep their order).
pub fn msort<K: IdxOrder>(k: &K, n: usize) -> (r: Vec<usize>)
    ensures r@.len() == n,
{
    let mut a: Vec<usize> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant i <= n, a@.len() == i,
        decreases n - i,
    {
        a.push(i);
        i = i + 1;
    }
    let mut b: Vec<usize> = a.clone();
    let mut w: usize = 1;
    while w < n
        invariant a@.len() == n, b@.len() == n, w >= 1,
        decreases n - w,
    {
        // merge the runs of width w of a into b
        let mut lo: usize = 0;
        while lo < n
            invariant lo <= n, a@.len() == n, b@.len() == n, w >= 1,
            decreases n - lo,
        {
            let mid = if n - lo > w { lo + w } else { n };
            let hi = if n - mid > w { mid + w } else { n };
            let mut x = lo;
            let mut y = mid;
            let mut o = lo;
            while o < hi
                invariant
                    lo <= x <= mid, mid <= y <= hi, hi <= n, o == x + (y - mid), a@.len() == n, b@.len() == n,
                decreases hi - o,
            {
                if y >= hi || (x < mid && !k.before(a[y], a[x])) {
                    b.set(o, a[x]);
                    x = x + 1;
                } else {
                    b.set(o, a[y]);
                    y = y + 1;
                }
                o = o + 1;
            }
            lo = hi;
        }
        let t = a;
        a = b;
        b = t;
        w = if w > n / 2 { n } else { 2 * w };
    }
    a
}


// ------------------------------------------------------------------------------------------------ counting sort

/// The bucket of index `i` by `key` among `nb >= 1` buckets (keys beyond the buckets go to the last).
fn bucket_of(key: &Vec<usize>, i: usize, nb: usize) -> (b: usize)
    requires nb >= 1,
    ensures b < nb,
{
    if i < key.len() && key[i] < nb { key[i] } else { nb - 1 }
}

/// `src` stably reordered by the bucket of each index (`nb` buckets): `O(n + nb)`.
pub fn count_pass(src: &Vec<usize>, key: &Vec<usize>, nb: usize) -> (r: Vec<usize>)
    requires nb < usize::MAX,
    ensures r@.len() == src@.len(),
{
    let n = src.len();
    let nb = if nb == 0 { 1 } else { nb };
    // start[b + 1]: the indices in bucket b; then the first position of each bucket
    let mut start: Vec<usize> = Vec::with_capacity(nb + 1);
    let mut b: usize = 0;
    while b <= nb
        invariant b <= nb + 1, nb < usize::MAX, start@.len() == b,
        decreases nb + 1 - b,
    {
        start.push(0);
        b = b + 1;
    }
    let mut p: usize = 0;
    while p < n
        invariant p <= n, n == src@.len(), start@.len() == nb + 1, nb >= 1,
        decreases n - p,
    {
        let x = bucket_of(key, src[p], nb) + 1;
        let v = start[x];
        if v < usize::MAX { start.set(x, v + 1); }
        p = p + 1;
    }
    let mut b: usize = 0;
    while b < nb
        invariant b <= nb, start@.len() == nb + 1,
        decreases nb - b,
    {
        let (u, v) = (start[b], start[b + 1]);
        start.set(b + 1, if v <= usize::MAX - u { u + v } else { usize::MAX });
        b = b + 1;
    }
    let mut out: Vec<usize> = Vec::with_capacity(n);
    let mut p: usize = 0;
    while p < n
        invariant p <= n, out@.len() == p,
        decreases n - p,
    {
        out.push(0);
        p = p + 1;
    }
    let mut p: usize = 0;
    while p < n
        invariant p <= n, n == src@.len(), out@.len() == n, start@.len() == nb + 1, nb >= 1,
        decreases n - p,
    {
        let i = src[p];
        let x = bucket_of(key, i, nb);
        let q = start[x];
        if q < n {
            out.set(q, i);
            start.set(x, q + 1);
        }
        p = p + 1;
    }
    out
}

/// The indices `0..n` ordered by `(k1[i], k2[i])` ascending (`n1`, `n2` buckets), by two stable counting passes:
/// `O(n + n1 + n2)`.
pub fn radix2(k1: &Vec<usize>, n1: usize, k2: &Vec<usize>, n2: usize, n: usize) -> (r: Vec<usize>)
    requires n1 < usize::MAX, n2 < usize::MAX,
    ensures r@.len() == n,
{
    let mut ident: Vec<usize> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant i <= n, ident@.len() == i,
        decreases n - i,
    {
        ident.push(i);
        i = i + 1;
    }
    let a = count_pass(&ident, k2, n2);
    count_pass(&a, k1, n1)
}

// ------------------------------------------------------------------------------------------------ permutations

/// Index `h` is at some position of `s` below `n`.
pub open spec fn holds(s: Seq<usize>, n: int, h: int) -> bool {
    exists|i: int| 0 <= i < n && #[trigger] s[i] == h
}

/// `s` holds every index below `n` exactly once.
pub open spec fn perm_of(s: Seq<usize>, n: int) -> bool {
    &&& s.len() == n
    &&& forall|i: int| 0 <= i < n ==> #[trigger] s[i] < n
    &&& forall|i: int, j: int| 0 <= i < j < n ==> s[i] != s[j]
    &&& forall|h: int| 0 <= h < n ==> #[trigger] holds(s, n, h)
}

/// Whether `s` holds every index below `n` exactly once (one pass with a seen flag per index).
pub fn is_perm(s: &Vec<usize>, n: usize) -> (r: bool)
    ensures r ==> perm_of(s@, n as int),
{
    if s.len() != n {
        return false;
    }
    let mut seen: Vec<bool> = Vec::with_capacity(n);
    let mut g: usize = 0;
    while g < n
        invariant g <= n, seen@.len() == g, forall|x: int| 0 <= x < g ==> !#[trigger] seen@[x],
        decreases n - g,
    {
        seen.push(false);
        g = g + 1;
    }
    let mut x: usize = 0;
    while x < n
        invariant
            x <= n, s@.len() == n, seen@.len() == n,
            forall|y: int| 0 <= y < x ==> #[trigger] s@[y] < n && seen@[s@[y] as int],
            forall|y: int, z: int| 0 <= y < z < x ==> s@[y] != s@[z],
            forall|h: int| 0 <= h < n && #[trigger] seen@[h] ==> exists|y: int| 0 <= y < x && #[trigger] s@[y] == h,
        decreases n - x,
    {
        let v = s[x];
        if v >= n || seen[v] {
            return false;
        }
        let ghost s0 = seen@;
        proof {
            assert forall|y: int| 0 <= y < x implies s@[y] != v by { assert(seen@[s@[y] as int]); }
        }
        seen.set(v, true);
        proof {
            assert forall|h: int| 0 <= h < n && #[trigger] seen@[h] implies exists|y: int| 0 <= y < x + 1 && #[trigger] s@[y] == h by {
                if h == v as int { assert(s@[x as int] == h); } else { assert(s0[h]); }
            }
        }
        x = x + 1;
    }
    proof {
        assert forall|h: int| 0 <= h < n implies #[trigger] holds(s@, n as int, h) by {
            lemma_perm_cover(s@, n as int, h);
        }
    }
    true
}

/// `n` distinct values below `n` take every value below `n`.
pub proof fn lemma_perm_cover(s: Seq<usize>, n: int, h: int)
    requires
        s.len() == n, 0 <= h < n,
        forall|y: int| 0 <= y < n ==> #[trigger] s[y] < n,
        forall|y: int, z: int| 0 <= y < z < n ==> s[y] != s[z],
    ensures exists|y: int| 0 <= y < n && #[trigger] s[y] == h,
{
    if !(exists|y: int| 0 <= y < n && #[trigger] s[y] == h) {
        let f = |y: int| if (s[y] as int) < h { s[y] as int } else { s[y] as int - 1 };
        assert forall|y: int| 0 <= y < n implies 0 <= #[trigger] f(y) < n - 1 by { assert(s[y] != h); }
        assert forall|y: int, z: int| 0 <= y < z < n implies #[trigger] f(y) != #[trigger] f(z) by {
            assert(s[y] != h && s[z] != h && s[y] != s[z]);
        }
        lemma_pigeon(f, n);
    }
}

/// No injection of `0..n` into `0..n-1`.
pub proof fn lemma_pigeon(f: spec_fn(int) -> int, n: int)
    requires
        n >= 1,
        forall|y: int| 0 <= y < n ==> 0 <= #[trigger] f(y) < n - 1,
        forall|y: int, z: int| 0 <= y < z < n ==> #[trigger] f(y) != #[trigger] f(z),
    ensures false,
    decreases n,
{
    if n == 1 {
        let v = f(0);
        assert(0 <= v < n - 1);
    } else {
        let m = n - 2;
        if exists|y: int| 0 <= y < n && #[trigger] f(y) == m {
            let p = choose|y: int| 0 <= y < n && #[trigger] f(y) == m;
            let g = |y: int| if y < p { f(y) } else { f(y + 1) };
            assert forall|y: int| 0 <= y < n - 1 implies 0 <= #[trigger] g(y) < n - 2 by {
                if y < p { assert(f(y) != f(p)); } else { assert(f(y + 1) != f(p)); }
            }
            assert forall|y: int, z: int| 0 <= y < z < n - 1 implies #[trigger] g(y) != #[trigger] g(z) by {
                if y < p && z < p {} else if y < p { assert(f(y) != f(z + 1)); } else { assert(f(y + 1) != f(z + 1)); }
            }
            lemma_pigeon(g, n - 1);
        } else {
            let g = |y: int| f(y);
            assert forall|y: int| 0 <= y < n - 1 implies 0 <= #[trigger] g(y) < n - 2 by { assert(f(y) != m); }
            lemma_pigeon(g, n - 1);
        }
    }
}

} // verus!
