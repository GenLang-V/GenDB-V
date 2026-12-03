//! Sort keys of names: after the longest prefix `l` that every name shares (`name_lcp`, computed from the data),
//! the next 8 bytes of a name (0 past its end) as one number, the first byte most significant (`name_key`). A
//! smaller key means a smaller name (`lemma_key_lt`), so a comparison reads the names only when two keys tie
//! (`key_le`). Nothing is assumed of the names: with no common prefix `l` is 0, and when every key ties the
//! comparison is the full name comparison.
use vstd::prelude::*;
use crate::spec::text::lex_cmp;
use crate::agent::out::{nm, nle, offs_ok, rng, name_le, lemma_lex_skip};

verus! {

/// Byte `d` of `x` (0 past its end).
pub open spec fn pbyte(x: Seq<u8>, d: int) -> int { if 0 <= d < x.len() { x[d] as int } else { 0 } }

/// The first `m` bytes of `x` (0 past its end) as a base-256 number, the first byte most significant.
pub open spec fn pack(x: Seq<u8>, m: nat) -> int
    decreases m,
{
    if m == 0 { 0 } else { pack(x, (m - 1) as nat) * 256 + pbyte(x, m - 1) }
}

/// `256^m`.
pub open spec fn p256(m: nat) -> int
    decreases m,
{
    if m == 0 { 1 } else { p256((m - 1) as nat) * 256 }
}

proof fn lemma_p256_mono(d: nat, e: nat)
    requires d <= e,
    ensures 1 <= p256(d) <= p256(e),
    decreases e,
{
    if e > 0 {
        if d < e {
            lemma_p256_mono(d, (e - 1) as nat);
        } else {
            lemma_p256_mono((d - 1) as nat, (e - 1) as nat);
        }
    }
}

proof fn lemma_pack_bound(x: Seq<u8>, m: nat)
    ensures 0 <= pack(x, m) < p256(m),
    decreases m,
{
    if m > 0 {
        lemma_pack_bound(x, (m - 1) as nat);
        let a = pack(x, (m - 1) as nat);
        let p = p256((m - 1) as nat);
        let c = pbyte(x, m - 1);
        assert(0 <= c < 256);
        assert(0 <= a * 256 + c < p * 256) by (nonlinear_arith) requires 0 <= a < p, 0 <= c < 256;
    }
}

/// Equal numbers: equal bytes.
proof fn lemma_pack_eq(x: Seq<u8>, y: Seq<u8>, m: nat)
    requires pack(x, m) == pack(y, m),
    ensures forall|d: int| 0 <= d < m ==> #[trigger] pbyte(x, d) == pbyte(y, d),
    decreases m,
{
    if m > 0 {
        let (a, b) = (pack(x, (m - 1) as nat), pack(y, (m - 1) as nat));
        let (c, e) = (pbyte(x, m - 1), pbyte(y, m - 1));
        lemma_pack_bound(x, (m - 1) as nat);
        lemma_pack_bound(y, (m - 1) as nat);
        assert(0 <= c < 256 && 0 <= e < 256);
        assert((a - b) * 256 == e - c) by (nonlinear_arith) requires a * 256 + c == b * 256 + e;
        assert(a == b) by (nonlinear_arith) requires (a - b) * 256 == e - c, -256 < e - c < 256;
        lemma_pack_eq(x, y, (m - 1) as nat);
    }
}

/// The first byte where two texts differ decides their order.
proof fn lemma_first_diff(x: Seq<u8>, y: Seq<u8>, k: int)
    requires 0 <= k, forall|d: int| 0 <= d < k ==> #[trigger] pbyte(x, d) == pbyte(y, d), pbyte(x, k) < pbyte(y, k),
    ensures lex_cmp(x, y) < 0,
    decreases k,
{
    assert(y.len() > k);
    if x.len() == 0 {
    } else if k == 0 {
        assert(pbyte(x, 0) == x[0] as int && pbyte(y, 0) == y[0] as int);
    } else {
        assert(pbyte(x, 0) == pbyte(y, 0));
        assert(x[0] == y[0]);
        let (xs, ys) = (x.drop_first(), y.drop_first());
        assert forall|d: int| 0 <= d < k - 1 implies #[trigger] pbyte(xs, d) == pbyte(ys, d) by {
            assert(pbyte(x, d + 1) == pbyte(y, d + 1));
        }
        assert(pbyte(xs, k - 1) == pbyte(x, k) && pbyte(ys, k - 1) == pbyte(y, k));
        lemma_first_diff(xs, ys, k - 1);
    }
}

/// A smaller number: a smaller text.
proof fn lemma_pack_lt(x: Seq<u8>, y: Seq<u8>, m: nat)
    requires pack(x, m) < pack(y, m),
    ensures lex_cmp(x, y) < 0,
    decreases m,
{
    if m > 0 {
        let (a, b) = (pack(x, (m - 1) as nat), pack(y, (m - 1) as nat));
        let (c, e) = (pbyte(x, m - 1), pbyte(y, m - 1));
        assert(0 <= c < 256 && 0 <= e < 256);
        if a < b {
            lemma_pack_lt(x, y, (m - 1) as nat);
        } else {
            assert(a == b) by (nonlinear_arith) requires a * 256 + c < b * 256 + e, a >= b, 0 <= c < 256, 0 <= e < 256;
            lemma_pack_eq(x, y, (m - 1) as nat);
            lemma_first_diff(x, y, m - 1);
        }
    }
}

/// Every name of the `n` rows has at least `l` bytes, and the first `l` bytes of all names are equal.
pub open spec fn lcp_ok(b: Seq<u8>, o: Seq<usize>, n: int, l: int) -> bool {
    &&& 0 <= l
    &&& forall|u: int| 0 <= u < n ==> l <= #[trigger] nm(b, o, u).len()
    &&& forall|u: int, d: int| 0 <= u < n && 0 <= d < l ==> #[trigger] nm(b, o, u)[d] == nm(b, o, 0)[d]
}

/// The key of row `u`: the 8 bytes of its name after the common prefix `l`.
pub open spec fn nkey(b: Seq<u8>, o: Seq<usize>, l: int, u: int) -> int {
    pack(nm(b, o, u).subrange(l, nm(b, o, u).len() as int), 8)
}

/// `ky` holds the key of each of the `n` rows.
pub open spec fn keys_ok(b: Seq<u8>, o: Seq<usize>, n: int, l: int, ky: Seq<u64>) -> bool {
    &&& ky.len() == n
    &&& lcp_ok(b, o, n, l)
    &&& forall|u: int| 0 <= u < n ==> #[trigger] ky[u] as int == nkey(b, o, l, u)
}

/// A smaller key: a smaller name.
proof fn lemma_key_lt(b: Seq<u8>, o: Seq<usize>, n: int, l: int, u: int, v: int)
    requires lcp_ok(b, o, n, l), 0 <= u < n, 0 <= v < n, nkey(b, o, l, u) < nkey(b, o, l, v),
    ensures nle(b, o, u, v), !nle(b, o, v, u),
{
    let (x, y) = (nm(b, o, u), nm(b, o, v));
    assert(l <= x.len() && l <= y.len());
    assert forall|d: int| 0 <= d < l implies #[trigger] x[0 + d] == y[0 + d] by {
        assert(x[d] == nm(b, o, 0)[d]);
        assert(y[d] == nm(b, o, 0)[d]);
    }
    lemma_lex_skip(x, y, 0, l);
    assert(x.subrange(0, x.len() as int) =~= x);
    assert(y.subrange(0, y.len() as int) =~= y);
    lemma_pack_lt(x.subrange(l, x.len() as int), y.subrange(l, y.len() as int), 8);
    crate::bridge::order::lemma_lex_cmp_antisym(x, y);
}

/// The longest prefix that the names of all `n` rows share.
pub fn name_lcp(b: &Vec<u8>, o: &Vec<usize>, n: usize) -> (l: usize)
    requires offs_ok(b@, o@, n as int), n >= 1,
    ensures lcp_ok(b@, o@, n as int, l as int),
{
    proof { assert(rng(o@, b@.len() as int, 0)); }
    let s0 = o[0];
    let e0 = o[1];
    let mut l: usize = e0 - s0;
    let mut u: usize = 0;
    while u < n
        invariant
            offs_ok(b@, o@, n as int), n >= 1, s0 == o@[0], e0 == o@[1], s0 <= e0 <= b@.len(), l <= e0 - s0, u <= n,
            nm(b@, o@, 0) == b@.subrange(s0 as int, e0 as int),
            forall|w: int| 0 <= w < u ==> l <= #[trigger] nm(b@, o@, w).len(),
            forall|w: int, d: int| 0 <= w < u && 0 <= d < l ==> #[trigger] nm(b@, o@, w)[d] == nm(b@, o@, 0)[d],
        decreases n - u,
    {
        proof { assert(rng(o@, b@.len() as int, u as int)); }
        let s = o[u];
        let e = o[u + 1];
        let mut j: usize = 0;
        while j < l && j < e - s && b[s + j] == b[s0 + j]
            invariant
                s <= e <= b@.len(), s0 <= e0 <= b@.len(), l <= e0 - s0, j <= l, j <= e - s,
                forall|d: int| 0 <= d < j ==> #[trigger] b@[s + d] == b@[s0 + d],
            decreases l - j,
        {
            j = j + 1;
        }
        proof {
            assert(nm(b@, o@, u as int) == b@.subrange(s as int, e as int));
            assert forall|w: int, d: int| 0 <= w < u + 1 && 0 <= d < j implies #[trigger] nm(b@, o@, w)[d] == nm(b@, o@, 0)[d] by {
                if w == u {
                    assert(b@[s + d] == b@[s0 + d]);
                }
            }
        }
        l = j;
        u = u + 1;
    }
    l
}

/// The key of row `u`.
pub fn name_key(b: &Vec<u8>, o: &Vec<usize>, n: usize, l: usize, u: usize) -> (k: u64)
    requires offs_ok(b@, o@, n as int), lcp_ok(b@, o@, n as int, l as int), u < n,
    ensures k as int == nkey(b@, o@, l as int, u as int),
{
    proof { assert(rng(o@, b@.len() as int, u as int)); }
    let s = o[u];
    let e = o[u + 1];
    let ghost t = nm(b@, o@, u as int);
    let ghost x = t.subrange(l as int, t.len() as int);
    proof {
        assert(t == b@.subrange(s as int, e as int));
        assert(l <= t.len());
        assert(p256(7) == 0x0100_0000_0000_0000) by (compute);
    }
    let mut k: u64 = 0;
    let mut d: usize = 0;
    while d < 8
        invariant
            s <= e <= b@.len(), t == b@.subrange(s as int, e as int), l <= e - s, x == t.subrange(l as int, t.len() as int),
            d <= 8, k as int == pack(x, d as nat), p256(7) == 0x0100_0000_0000_0000,
        decreases 8 - d,
    {
        proof {
            lemma_pack_bound(x, d as nat);
            lemma_p256_mono(d as nat, 7);
        }
        let c: u64 = if d < e - s - l { b[s + l + d] as u64 } else { 0 };
        proof {
            if d < e - s - l {
                assert(x[d as int] == b@[s + l + d]);
            }
            assert(c as int == pbyte(x, d as int));
            let (ki, ci) = (k as int, c as int);
            assert(ki * 256 + ci < 0x1_0000_0000_0000_0000) by (nonlinear_arith)
                requires ki < 0x0100_0000_0000_0000, ci < 256;
        }
        k = k * 256 + c;
        d = d + 1;
    }
    k
}

/// The keys of all `n` rows.
pub fn name_keys(b: &Vec<u8>, o: &Vec<usize>, n: usize, l: usize) -> (ky: Vec<u64>)
    requires offs_ok(b@, o@, n as int), lcp_ok(b@, o@, n as int, l as int),
    ensures keys_ok(b@, o@, n as int, l as int, ky@),
{
    let mut ky: Vec<u64> = Vec::with_capacity(n);
    let mut u: usize = 0;
    while u < n
        invariant
            offs_ok(b@, o@, n as int), lcp_ok(b@, o@, n as int, l as int), u <= n, ky@.len() == u,
            forall|w: int| 0 <= w < u ==> #[trigger] ky@[w] as int == nkey(b@, o@, l as int, w),
        decreases n - u,
    {
        let k = name_key(b, o, n, l, u);
        ky.push(k);
        u = u + 1;
    }
    ky
}

/// `nle(u, v)` from the keys `ku`, `kv` of the rows; the names are compared only when the keys tie.
#[inline(always)]
pub fn key_le(b: &Vec<u8>, o: &Vec<usize>, n: usize, Ghost(l): Ghost<int>, Ghost(ky): Ghost<Seq<u64>>, u: usize, v: usize,
    ku: u64, kv: u64) -> (r: bool)
    requires offs_ok(b@, o@, n as int), keys_ok(b@, o@, n as int, l, ky), u < n, v < n, ku == ky[u as int], kv == ky[v as int],
    ensures r == nle(b@, o@, u as int, v as int),
{
    if ku < kv {
        proof { lemma_key_lt(b@, o@, n as int, l, u as int, v as int); }
        true
    } else if kv < ku {
        proof { lemma_key_lt(b@, o@, n as int, l, v as int, u as int); }
        false
    } else {
        name_le(b, o, n, u, v)
    }
}

} // verus!
