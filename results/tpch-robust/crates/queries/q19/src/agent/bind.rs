//! The parameters as the scan uses them (`Bind`): per branch `k`, the brand bytes `pb(ps, k)` with their length, and
//! the quantity window `[100 pv, 100 (pv + 10)]` on scale-2 coefficients. `pv + 10` is int4 arithmetic in the
//! statement: when it leaves int4 for some branch (`!adds_ok`), `make_bind` reports it, and the WHERE condition
//! fails with `NumericValueOutOfRange` on every joined row. Brand parameters of exactly 8 bytes are
//! also kept as little-endian words (`pack8_spec`), so the part pass compares a stored brand of 8 bytes with one
//! word comparison (`load8`, `lemma_pack8_eq`).
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::int::*;
use crate::gendb_params::Params;
use crate::query::param_domain;
use crate::agent::line::*;

verus! {

/// The bound parameters.
#[derive(Clone, Copy)]
pub struct Bind {
    pub b0: &'static [u8],
    pub n0: usize,
    pub b1: &'static [u8],
    pub n1: usize,
    pub b2: &'static [u8],
    pub n2: usize,
    pub lo0: i128,
    pub hi0: i128,
    pub lo1: i128,
    pub hi1: i128,
    pub lo2: i128,
    pub hi2: i128,
    /// The brand parameters of length 8 as little-endian words (`pack8_spec`), with `e_k`: brand `k` has length 8.
    pub k0: u64,
    pub k1: u64,
    pub k2: u64,
    pub e0: bool,
    pub e1: bool,
    pub e2: bool,
    /// `g`: every brand parameter has at most 8 bytes; then `pk_k` is brand `k`'s bytes and zeros as a word (`pad8`).
    pub pk0: u64,
    pub pk1: u64,
    pub pk2: u64,
    pub g: bool,
}

/// `pv + 10` stays inside int4 for every branch.
pub open spec fn adds_ok(ps: Seq<Literal>) -> bool {
    pv(ps, 0) + 10 <= 0x7fff_ffff && pv(ps, 1) + 10 <= 0x7fff_ffff && pv(ps, 2) + 10 <= 0x7fff_ffff
}

/// The bound parameters are the statement's.
pub open spec fn bind_ok(x: Bind, ps: Seq<Literal>) -> bool {
    &&& x.b0@ == pb(ps, 0) && x.n0 == x.b0@.len()
    &&& x.b1@ == pb(ps, 1) && x.n1 == x.b1@.len()
    &&& x.b2@ == pb(ps, 2) && x.n2 == x.b2@.len()
    &&& x.lo0 as int == 100 * pv(ps, 0) && x.hi0 as int == 100 * (pv(ps, 0) + 10)
    &&& x.lo1 as int == 100 * pv(ps, 1) && x.hi1 as int == 100 * (pv(ps, 1) + 10)
    &&& x.lo2 as int == 100 * pv(ps, 2) && x.hi2 as int == 100 * (pv(ps, 2) + 10)
    &&& x.e0 == (pb(ps, 0).len() == 8) && (x.e0 ==> x.k0 == pack8_spec(pb(ps, 0)))
    &&& x.e1 == (pb(ps, 1).len() == 8) && (x.e1 ==> x.k1 == pack8_spec(pb(ps, 1)))
    &&& x.e2 == (pb(ps, 2).len() == 8) && (x.e2 ==> x.k2 == pack8_spec(pb(ps, 2)))
    &&& x.g == (pb(ps, 0).len() <= 8 && pb(ps, 1).len() <= 8 && pb(ps, 2).len() <= 8)
    &&& x.pk0 == pack8_spec(pad8(pb(ps, 0), min8(pb(ps, 0).len() as int)))
    &&& x.pk1 == pack8_spec(pad8(pb(ps, 1), min8(pb(ps, 1).len() as int)))
    &&& x.pk2 == pack8_spec(pad8(pb(ps, 2), min8(pb(ps, 2).len() as int)))
}

/// `n`, at most 8.
pub open spec fn min8(n: int) -> int { if n > 8 { 8 } else { n } }

/// The first `n` bytes of `b`, then zeros, as 8 bytes.
pub open spec fn pad8(b: Seq<u8>, n: int) -> Seq<u8> { Seq::new(8, |i: int| if i < n { b[i] } else { 0u8 }) }

/// The low `n` bytes of a word (all of them from 8 on).
pub open spec fn mask_spec(n: int) -> u64 {
    if n >= 8 { 0xffff_ffff_ffff_ffffu64 } else { ((1u64 << (8 * n) as u64) - 1) as u64 }
}

/// Byte strings of length `n <= 8` are equal exactly when their padded words are.
pub proof fn lemma_pad_eq(a: Seq<u8>, b: Seq<u8>, n: int)
    requires a.len() == n, b.len() == n, 0 <= n <= 8,
    ensures (pack8_spec(pad8(a, n)) == pack8_spec(pad8(b, n))) == (a == b),
{
    lemma_pack8_eq(pad8(a, n), pad8(b, n));
    if pad8(a, n) == pad8(b, n) {
        assert forall|i: int| 0 <= i < n implies a[i] == b[i] by {
            assert(pad8(a, n)[i] == a[i] && pad8(b, n)[i] == b[i]);
        }
        assert(a =~= b);
    }
}

/// An 8-byte window masked to its low `n` bytes is the padded word of its first `n` bytes.
pub proof fn lemma_mask_pad(x: Seq<u8>, n: int)
    requires x.len() == 8, 0 <= n <= 8,
    ensures pack8_spec(x) & mask_spec(n) == pack8_spec(pad8(x, n)),
{
    let (x0, x1, x2, x3, x4, x5, x6, x7) = (x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7]);
    let p = pad8(x, n);
    assert(p[0] == (if 0 < n { x0 } else { 0u8 }) && p[1] == (if 1 < n { x1 } else { 0u8 })
        && p[2] == (if 2 < n { x2 } else { 0u8 }) && p[3] == (if 3 < n { x3 } else { 0u8 })
        && p[4] == (if 4 < n { x4 } else { 0u8 }) && p[5] == (if 5 < n { x5 } else { 0u8 })
        && p[6] == (if 6 < n { x6 } else { 0u8 }) && p[7] == (if 7 < n { x7 } else { 0u8 }));
    let w = (x0 as u64) | ((x1 as u64) << 8u64) | ((x2 as u64) << 16u64) | ((x3 as u64) << 24u64)
        | ((x4 as u64) << 32u64) | ((x5 as u64) << 40u64) | ((x6 as u64) << 48u64) | ((x7 as u64) << 56u64);
    assert(pack8_spec(x) == w);
    let (p0, p1, p2, p3, p4, p5, p6, p7) = (p[0], p[1], p[2], p[3], p[4], p[5], p[6], p[7]);
    assert(pack8_spec(p) == ((p0 as u64) | ((p1 as u64) << 8u64) | ((p2 as u64) << 16u64) | ((p3 as u64) << 24u64) | ((p4 as u64) << 32u64) | ((p5 as u64) << 40u64) | ((p6 as u64) << 48u64) | ((p7 as u64) << 56u64)));
    if n == 0 {
        assert(((1u64 << 0u64) - 1) as u64 == 0x0u64) by (bit_vector);
        assert(((x0 as u64) | ((x1 as u64) << 8u64) | ((x2 as u64) << 16u64) | ((x3 as u64) << 24u64) | ((x4 as u64) << 32u64) | ((x5 as u64) << 40u64) | ((x6 as u64) << 48u64) | ((x7 as u64) << 56u64)) & 0x0u64 == (0u64)) by (bit_vector);
        assert(((p0 as u64) | ((p1 as u64) << 8u64) | ((p2 as u64) << 16u64) | ((p3 as u64) << 24u64) | ((p4 as u64) << 32u64) | ((p5 as u64) << 40u64) | ((p6 as u64) << 48u64) | ((p7 as u64) << 56u64)) == (0u64)) by (bit_vector) requires p0 == 0u8, p1 == 0u8, p2 == 0u8, p3 == 0u8, p4 == 0u8, p5 == 0u8, p6 == 0u8, p7 == 0u8;
    } else if n == 1 {
        assert(((1u64 << 8u64) - 1) as u64 == 0xffu64) by (bit_vector);
        assert(((x0 as u64) | ((x1 as u64) << 8u64) | ((x2 as u64) << 16u64) | ((x3 as u64) << 24u64) | ((x4 as u64) << 32u64) | ((x5 as u64) << 40u64) | ((x6 as u64) << 48u64) | ((x7 as u64) << 56u64)) & 0xffu64 == ((x0 as u64))) by (bit_vector);
        assert(((p0 as u64) | ((p1 as u64) << 8u64) | ((p2 as u64) << 16u64) | ((p3 as u64) << 24u64) | ((p4 as u64) << 32u64) | ((p5 as u64) << 40u64) | ((p6 as u64) << 48u64) | ((p7 as u64) << 56u64)) == ((x0 as u64))) by (bit_vector) requires p0 == x0, p1 == 0u8, p2 == 0u8, p3 == 0u8, p4 == 0u8, p5 == 0u8, p6 == 0u8, p7 == 0u8;
    } else if n == 2 {
        assert(((1u64 << 16u64) - 1) as u64 == 0xffffu64) by (bit_vector);
        assert(((x0 as u64) | ((x1 as u64) << 8u64) | ((x2 as u64) << 16u64) | ((x3 as u64) << 24u64) | ((x4 as u64) << 32u64) | ((x5 as u64) << 40u64) | ((x6 as u64) << 48u64) | ((x7 as u64) << 56u64)) & 0xffffu64 == ((x0 as u64) | ((x1 as u64) << 8u64))) by (bit_vector);
        assert(((p0 as u64) | ((p1 as u64) << 8u64) | ((p2 as u64) << 16u64) | ((p3 as u64) << 24u64) | ((p4 as u64) << 32u64) | ((p5 as u64) << 40u64) | ((p6 as u64) << 48u64) | ((p7 as u64) << 56u64)) == ((x0 as u64) | ((x1 as u64) << 8u64))) by (bit_vector) requires p0 == x0, p1 == x1, p2 == 0u8, p3 == 0u8, p4 == 0u8, p5 == 0u8, p6 == 0u8, p7 == 0u8;
    } else if n == 3 {
        assert(((1u64 << 24u64) - 1) as u64 == 0xffffffu64) by (bit_vector);
        assert(((x0 as u64) | ((x1 as u64) << 8u64) | ((x2 as u64) << 16u64) | ((x3 as u64) << 24u64) | ((x4 as u64) << 32u64) | ((x5 as u64) << 40u64) | ((x6 as u64) << 48u64) | ((x7 as u64) << 56u64)) & 0xffffffu64 == ((x0 as u64) | ((x1 as u64) << 8u64) | ((x2 as u64) << 16u64))) by (bit_vector);
        assert(((p0 as u64) | ((p1 as u64) << 8u64) | ((p2 as u64) << 16u64) | ((p3 as u64) << 24u64) | ((p4 as u64) << 32u64) | ((p5 as u64) << 40u64) | ((p6 as u64) << 48u64) | ((p7 as u64) << 56u64)) == ((x0 as u64) | ((x1 as u64) << 8u64) | ((x2 as u64) << 16u64))) by (bit_vector) requires p0 == x0, p1 == x1, p2 == x2, p3 == 0u8, p4 == 0u8, p5 == 0u8, p6 == 0u8, p7 == 0u8;
    } else if n == 4 {
        assert(((1u64 << 32u64) - 1) as u64 == 0xffffffffu64) by (bit_vector);
        assert(((x0 as u64) | ((x1 as u64) << 8u64) | ((x2 as u64) << 16u64) | ((x3 as u64) << 24u64) | ((x4 as u64) << 32u64) | ((x5 as u64) << 40u64) | ((x6 as u64) << 48u64) | ((x7 as u64) << 56u64)) & 0xffffffffu64 == ((x0 as u64) | ((x1 as u64) << 8u64) | ((x2 as u64) << 16u64) | ((x3 as u64) << 24u64))) by (bit_vector);
        assert(((p0 as u64) | ((p1 as u64) << 8u64) | ((p2 as u64) << 16u64) | ((p3 as u64) << 24u64) | ((p4 as u64) << 32u64) | ((p5 as u64) << 40u64) | ((p6 as u64) << 48u64) | ((p7 as u64) << 56u64)) == ((x0 as u64) | ((x1 as u64) << 8u64) | ((x2 as u64) << 16u64) | ((x3 as u64) << 24u64))) by (bit_vector) requires p0 == x0, p1 == x1, p2 == x2, p3 == x3, p4 == 0u8, p5 == 0u8, p6 == 0u8, p7 == 0u8;
    } else if n == 5 {
        assert(((1u64 << 40u64) - 1) as u64 == 0xffffffffffu64) by (bit_vector);
        assert(((x0 as u64) | ((x1 as u64) << 8u64) | ((x2 as u64) << 16u64) | ((x3 as u64) << 24u64) | ((x4 as u64) << 32u64) | ((x5 as u64) << 40u64) | ((x6 as u64) << 48u64) | ((x7 as u64) << 56u64)) & 0xffffffffffu64 == ((x0 as u64) | ((x1 as u64) << 8u64) | ((x2 as u64) << 16u64) | ((x3 as u64) << 24u64) | ((x4 as u64) << 32u64))) by (bit_vector);
        assert(((p0 as u64) | ((p1 as u64) << 8u64) | ((p2 as u64) << 16u64) | ((p3 as u64) << 24u64) | ((p4 as u64) << 32u64) | ((p5 as u64) << 40u64) | ((p6 as u64) << 48u64) | ((p7 as u64) << 56u64)) == ((x0 as u64) | ((x1 as u64) << 8u64) | ((x2 as u64) << 16u64) | ((x3 as u64) << 24u64) | ((x4 as u64) << 32u64))) by (bit_vector) requires p0 == x0, p1 == x1, p2 == x2, p3 == x3, p4 == x4, p5 == 0u8, p6 == 0u8, p7 == 0u8;
    } else if n == 6 {
        assert(((1u64 << 48u64) - 1) as u64 == 0xffffffffffffu64) by (bit_vector);
        assert(((x0 as u64) | ((x1 as u64) << 8u64) | ((x2 as u64) << 16u64) | ((x3 as u64) << 24u64) | ((x4 as u64) << 32u64) | ((x5 as u64) << 40u64) | ((x6 as u64) << 48u64) | ((x7 as u64) << 56u64)) & 0xffffffffffffu64 == ((x0 as u64) | ((x1 as u64) << 8u64) | ((x2 as u64) << 16u64) | ((x3 as u64) << 24u64) | ((x4 as u64) << 32u64) | ((x5 as u64) << 40u64))) by (bit_vector);
        assert(((p0 as u64) | ((p1 as u64) << 8u64) | ((p2 as u64) << 16u64) | ((p3 as u64) << 24u64) | ((p4 as u64) << 32u64) | ((p5 as u64) << 40u64) | ((p6 as u64) << 48u64) | ((p7 as u64) << 56u64)) == ((x0 as u64) | ((x1 as u64) << 8u64) | ((x2 as u64) << 16u64) | ((x3 as u64) << 24u64) | ((x4 as u64) << 32u64) | ((x5 as u64) << 40u64))) by (bit_vector) requires p0 == x0, p1 == x1, p2 == x2, p3 == x3, p4 == x4, p5 == x5, p6 == 0u8, p7 == 0u8;
    } else if n == 7 {
        assert(((1u64 << 56u64) - 1) as u64 == 0xffffffffffffffu64) by (bit_vector);
        assert(((x0 as u64) | ((x1 as u64) << 8u64) | ((x2 as u64) << 16u64) | ((x3 as u64) << 24u64) | ((x4 as u64) << 32u64) | ((x5 as u64) << 40u64) | ((x6 as u64) << 48u64) | ((x7 as u64) << 56u64)) & 0xffffffffffffffu64 == ((x0 as u64) | ((x1 as u64) << 8u64) | ((x2 as u64) << 16u64) | ((x3 as u64) << 24u64) | ((x4 as u64) << 32u64) | ((x5 as u64) << 40u64) | ((x6 as u64) << 48u64))) by (bit_vector);
        assert(((p0 as u64) | ((p1 as u64) << 8u64) | ((p2 as u64) << 16u64) | ((p3 as u64) << 24u64) | ((p4 as u64) << 32u64) | ((p5 as u64) << 40u64) | ((p6 as u64) << 48u64) | ((p7 as u64) << 56u64)) == ((x0 as u64) | ((x1 as u64) << 8u64) | ((x2 as u64) << 16u64) | ((x3 as u64) << 24u64) | ((x4 as u64) << 32u64) | ((x5 as u64) << 40u64) | ((x6 as u64) << 48u64))) by (bit_vector) requires p0 == x0, p1 == x1, p2 == x2, p3 == x3, p4 == x4, p5 == x5, p6 == x6, p7 == 0u8;
    } else {
        assert(((x0 as u64) | ((x1 as u64) << 8u64) | ((x2 as u64) << 16u64) | ((x3 as u64) << 24u64) | ((x4 as u64) << 32u64) | ((x5 as u64) << 40u64) | ((x6 as u64) << 48u64) | ((x7 as u64) << 56u64)) & 0xffff_ffff_ffff_ffffu64 == ((x0 as u64) | ((x1 as u64) << 8u64) | ((x2 as u64) << 16u64) | ((x3 as u64) << 24u64) | ((x4 as u64) << 32u64) | ((x5 as u64) << 40u64) | ((x6 as u64) << 48u64) | ((x7 as u64) << 56u64))) by (bit_vector);
        assert(((p0 as u64) | ((p1 as u64) << 8u64) | ((p2 as u64) << 16u64) | ((p3 as u64) << 24u64) | ((p4 as u64) << 32u64) | ((p5 as u64) << 40u64) | ((p6 as u64) << 48u64) | ((p7 as u64) << 56u64)) == ((x0 as u64) | ((x1 as u64) << 8u64) | ((x2 as u64) << 16u64) | ((x3 as u64) << 24u64) | ((x4 as u64) << 32u64) | ((x5 as u64) << 40u64) | ((x6 as u64) << 48u64) | ((x7 as u64) << 56u64))) by (bit_vector) requires p0 == x0, p1 == x1, p2 == x2, p3 == x3, p4 == x4, p5 == x5, p6 == x6, p7 == x7;
    }
}

/// The mask of the low `n` bytes, as the part pass computes it.
#[inline(always)]
pub fn mask_exec(n: usize) -> (m: u64)
    requires n <= 8,
    ensures m == mask_spec(n as int),
    no_unwind
{
    if n >= 8 { 0xffff_ffff_ffff_ffffu64 } else {
        proof { assert(n < 8 ==> (1u64 << (8 * n) as u64) >= 1u64) by (bit_vector); }
        (1u64 << (8 * n) as u64) - 1
    }
}

/// The first (at most 8) bytes of a brand parameter as a padded word, and whether it has at most 8 bytes.
fn pad_param(b: &[u8]) -> (r: (u64, bool))
    ensures r.1 == (b@.len() <= 8), r.0 == pack8_spec(pad8(b@, min8(b@.len() as int))),
{
    let n = if b.len() > 8 { 8 } else { b.len() };
    let mut a: Vec<u8> = vec![0u8; 8];
    let mut i: usize = 0;
    while i < n
        invariant n == min8(b@.len() as int), n <= 8, i <= n, a@.len() == 8,
            forall|j: int| 0 <= j < 8 ==> #[trigger] a@[j] == (if j < i { b@[j] } else { 0u8 }),
        decreases n - i,
    {
        a[i] = b[i];
        i = i + 1;
    }
    let v = load8(a.as_slice(), 0);
    proof {
        assert(a@.subrange(0, 8) =~= pad8(b@, n as int));
    }
    (v, b.len() <= 8)
}

/// Eight bytes as a little-endian word.
pub open spec fn pack8_spec(b: Seq<u8>) -> u64 {
    (b[0] as u64) | ((b[1] as u64) << 8u64) | ((b[2] as u64) << 16u64) | ((b[3] as u64) << 24u64)
        | ((b[4] as u64) << 32u64) | ((b[5] as u64) << 40u64) | ((b[6] as u64) << 48u64) | ((b[7] as u64) << 56u64)
}

/// The eight bytes `b[s..s + 8]` as a little-endian word (one bounds check: the bytes are read from an 8-byte
/// subslice, so the compiler can merge them into one load).
#[inline(always)]
pub fn load8(b: &[u8], s: usize) -> (v: u64)
    requires s + 8 <= b@.len(),
    ensures v == pack8_spec(b@.subrange(s as int, s + 8)),
    no_unwind
{
    let (_, tail) = b.split_at(s);
    let (w, _) = tail.split_at(8);
    proof {
        assert(w@ =~= b@.subrange(s as int, s + 8));
    }
    (w[0] as u64) | ((w[1] as u64) << 8u64) | ((w[2] as u64) << 16u64) | ((w[3] as u64) << 24u64)
        | ((w[4] as u64) << 32u64) | ((w[5] as u64) << 40u64) | ((w[6] as u64) << 48u64)
        | ((w[7] as u64) << 56u64)
}

/// Words of eight bytes are equal exactly when the bytes are.
pub proof fn lemma_pack8_eq(a: Seq<u8>, b: Seq<u8>)
    requires a.len() == 8, b.len() == 8,
    ensures (pack8_spec(a) == pack8_spec(b)) == (a == b),
{
    let (a0, a1, a2, a3, a4, a5, a6, a7) = (a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7]);
    let (b0, b1, b2, b3, b4, b5, b6, b7) = (b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]);
    assert(((a0 as u64) | ((a1 as u64) << 8u64) | ((a2 as u64) << 16u64) | ((a3 as u64) << 24u64)
        | ((a4 as u64) << 32u64) | ((a5 as u64) << 40u64) | ((a6 as u64) << 48u64) | ((a7 as u64) << 56u64)
        == (b0 as u64) | ((b1 as u64) << 8u64) | ((b2 as u64) << 16u64) | ((b3 as u64) << 24u64)
        | ((b4 as u64) << 32u64) | ((b5 as u64) << 40u64) | ((b6 as u64) << 48u64) | ((b7 as u64) << 56u64))
        == (a0 == b0 && a1 == b1 && a2 == b2 && a3 == b3 && a4 == b4 && a5 == b5 && a6 == b6 && a7 == b7))
        by (bit_vector);
    if a0 == b0 && a1 == b1 && a2 == b2 && a3 == b3 && a4 == b4 && a5 == b5 && a6 == b6 && a7 == b7 {
        assert(a =~= b);
    }
}

/// The parameters of the domain: three texts and three int4 values.
pub proof fn lemma_params(ps: Seq<Literal>)
    requires param_domain(ps),
    ensures
        ps.len() == 6,
        ps[0] == Literal::Text(pb(ps, 0)), ps[2] == Literal::Text(pb(ps, 1)), ps[4] == Literal::Text(pb(ps, 2)),
        ps[1] == (Literal::Int { v: pv(ps, 0), kind: IntKind::Int4 }),
        ps[3] == (Literal::Int { v: pv(ps, 1), kind: IntKind::Int4 }),
        ps[5] == (Literal::Int { v: pv(ps, 2), kind: IntKind::Int4 }),
        -0x8000_0000 <= pv(ps, 0) <= 0x7fff_ffff,
        -0x8000_0000 <= pv(ps, 1) <= 0x7fff_ffff,
        -0x8000_0000 <= pv(ps, 2) <= 0x7fff_ffff,
{
    assert(2 * 0 == 0 && 2 * 0 + 1 == 1 && 2 * 1 == 2 && 2 * 1 + 1 == 3 && 2 * 2 == 4 && 2 * 2 + 1 == 5);
}

/// A brand parameter as a word (0 unless it has 8 bytes) and whether it has 8 bytes.
fn pack_param(b: &[u8]) -> (r: (u64, bool))
    ensures r.1 == (b@.len() == 8), r.1 ==> r.0 == pack8_spec(b@),
{
    if b.len() != 8 {
        return (0, false);
    }
    let v = load8(b, 0);
    proof {
        assert(b@.subrange(0, 8) =~= b@);
    }
    (v, true)
}

/// The bound parameters, or `None` when some `pv + 10` leaves int4.
pub fn make_bind(params: &Params) -> (r: Option<Bind>)
    requires param_domain(params@),
    ensures
        r matches Some(x) ==> adds_ok(params@) && bind_ok(x, params@),
        r is None ==> !adds_ok(params@),
{
    let ghost ps = params@;
    proof { lemma_params(ps); }
    if params.p1 > 0x7fff_fff5 || params.p3 > 0x7fff_fff5 || params.p5 > 0x7fff_fff5 {
        return None;
    }
    let x = Bind {
        b0: params.p0, n0: params.p0.len(),
        b1: params.p2, n1: params.p2.len(),
        b2: params.p4, n2: params.p4.len(),
        lo0: params.p1 as i128 * 100, hi0: (params.p1 as i128 + 10) * 100,
        lo1: params.p3 as i128 * 100, hi1: (params.p3 as i128 + 10) * 100,
        lo2: params.p5 as i128 * 100, hi2: (params.p5 as i128 + 10) * 100,
        k0: 0, k1: 0, k2: 0, e0: false, e1: false, e2: false, pk0: 0, pk1: 0, pk2: 0, g: false,
    };
    let (k0, e0) = pack_param(params.p0);
    let (k1, e1) = pack_param(params.p2);
    let (k2, e2) = pack_param(params.p4);
    let (pk0, g0) = pad_param(params.p0);
    let (pk1, g1) = pad_param(params.p2);
    let (pk2, g2) = pad_param(params.p4);
    let x = Bind { k0, k1, k2, e0, e1, e2, pk0, pk1, pk2, g: g0 && g1 && g2, ..x };
    Some(x)
}

} // verus!
