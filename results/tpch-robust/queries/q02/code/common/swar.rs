//! Byte tests on eight bytes at once in one 64-bit word: whether none of `tb[x..x + 8]` is a given byte
//! (`lacks8`: no byte of `w ^ (c in every byte)` is zero, by an OR-fold inside each byte, `nzfold`), and whether
//! all of them are ASCII (`ascii8`).
use vstd::prelude::*;

verus! {

pub open spec fn word8(b0: u64, b1: u64, b2: u64, b3: u64, b4: u64, b5: u64, b6: u64, b7: u64) -> u64 {
    b0 | (b1 << 8u64) | (b2 << 16u64) | (b3 << 24u64) | (b4 << 32u64) | (b5 << 40u64) | (b6 << 48u64) | (b7 << 56u64)
}

pub open spec fn rep8(c: u64) -> u64 {
    word8(c, c, c, c, c, c, c, c)
}

/// Low bit of each byte of the result: whether that byte of `v` is nonzero (an OR-fold inside each byte; the
/// masks keep bits from crossing bytes).
pub open spec fn nzfold(v: u64) -> u64 {
    let t1 = v | ((v >> 4u64) & 0x0F0F0F0F0F0F0F0Fu64);
    let t2 = t1 | ((t1 >> 2u64) & 0x3333333333333333u64);
    let t3 = t2 | ((t2 >> 1u64) & 0x5555555555555555u64);
    t3 & 0x0101010101010101u64
}

proof fn lemma_lacks(b0: u64, b1: u64, b2: u64, b3: u64, b4: u64, b5: u64, b6: u64, b7: u64, c: u64)
    requires
        b0 < 256, b1 < 256, b2 < 256, b3 < 256, b4 < 256, b5 < 256, b6 < 256, b7 < 256, c < 256,
        nzfold(word8(b0, b1, b2, b3, b4, b5, b6, b7) ^ rep8(c)) == 0x0101010101010101u64,
    ensures
        b0 != c && b1 != c && b2 != c && b3 != c && b4 != c && b5 != c && b6 != c && b7 != c,
{
    let w = word8(b0, b1, b2, b3, b4, b5, b6, b7);
    let r = rep8(c);
    let v = w ^ r;
    let t1 = v | ((v >> 4u64) & 0x0F0F0F0F0F0F0F0Fu64);
    let t2 = t1 | ((t1 >> 2u64) & 0x3333333333333333u64);
    let t3 = t2 | ((t2 >> 1u64) & 0x5555555555555555u64);
    assert(t3 & 0x0101010101010101u64 == 0x0101010101010101u64);
    assert(b0 != c && b1 != c && b2 != c && b3 != c && b4 != c && b5 != c && b6 != c && b7 != c) by (bit_vector)
        requires
            b0 < 256, b1 < 256, b2 < 256, b3 < 256, b4 < 256, b5 < 256, b6 < 256, b7 < 256, c < 256,
            w == b0 | (b1 << 8u64) | (b2 << 16u64) | (b3 << 24u64) | (b4 << 32u64) | (b5 << 40u64) | (b6 << 48u64) | (b7 << 56u64),
            r == c | (c << 8u64) | (c << 16u64) | (c << 24u64) | (c << 32u64) | (c << 40u64) | (c << 48u64) | (c << 56u64),
            v == w ^ r,
            t1 == v | ((v >> 4u64) & 0x0F0F0F0F0F0F0F0Fu64),
            t2 == t1 | ((t1 >> 2u64) & 0x3333333333333333u64),
            t3 == t2 | ((t2 >> 1u64) & 0x5555555555555555u64),
            t3 & 0x0101010101010101u64 == 0x0101010101010101u64;
}

proof fn lemma_ascii(b0: u64, b1: u64, b2: u64, b3: u64, b4: u64, b5: u64, b6: u64, b7: u64)
    requires
        b0 < 256, b1 < 256, b2 < 256, b3 < 256, b4 < 256, b5 < 256, b6 < 256, b7 < 256,
        word8(b0, b1, b2, b3, b4, b5, b6, b7) & 0x8080808080808080u64 == 0,
    ensures
        b0 < 128 && b1 < 128 && b2 < 128 && b3 < 128 && b4 < 128 && b5 < 128 && b6 < 128 && b7 < 128,
{
    let w = word8(b0, b1, b2, b3, b4, b5, b6, b7);
    assert(b0 < 128 && b1 < 128 && b2 < 128 && b3 < 128 && b4 < 128 && b5 < 128 && b6 < 128 && b7 < 128) by (bit_vector)
        requires
            b0 < 256, b1 < 256, b2 < 256, b3 < 256, b4 < 256, b5 < 256, b6 < 256, b7 < 256,
            w == b0 | (b1 << 8u64) | (b2 << 16u64) | (b3 << 24u64) | (b4 << 32u64) | (b5 << 40u64) | (b6 << 48u64) | (b7 << 56u64),
            w & 0x8080808080808080u64 == 0u64;
}

proof fn lemma_pair(b0: u64, b1: u64, b2: u64, b3: u64, b4: u64, b5: u64, b6: u64, b7: u64, b8: u64, c: u64, d: u64)
    requires
        b0 < 256, b1 < 256, b2 < 256, b3 < 256, b4 < 256, b5 < 256, b6 < 256, b7 < 256, b8 < 256, c < 256, d < 256,
        nzfold(word8(b0, b1, b2, b3, b4, b5, b6, b7) ^ rep8(c)) | nzfold(word8(b1, b2, b3, b4, b5, b6, b7, b8) ^ rep8(d))
            == 0x0101010101010101u64,
    ensures
        !(b0 == c && b1 == d), !(b1 == c && b2 == d), !(b2 == c && b3 == d), !(b3 == c && b4 == d),
        !(b4 == c && b5 == d), !(b5 == c && b6 == d), !(b6 == c && b7 == d), !(b7 == c && b8 == d),
{
    let w = word8(b0, b1, b2, b3, b4, b5, b6, b7);
    let u = word8(b1, b2, b3, b4, b5, b6, b7, b8);
    let r = rep8(c);
    let q = rep8(d);
    let v = w ^ r;
    let t1 = v | ((v >> 4u64) & 0x0F0F0F0F0F0F0F0Fu64);
    let t2 = t1 | ((t1 >> 2u64) & 0x3333333333333333u64);
    let t3 = t2 | ((t2 >> 1u64) & 0x5555555555555555u64);
    let y = u ^ q;
    let s1 = y | ((y >> 4u64) & 0x0F0F0F0F0F0F0F0Fu64);
    let s2 = s1 | ((s1 >> 2u64) & 0x3333333333333333u64);
    let s3 = s2 | ((s2 >> 1u64) & 0x5555555555555555u64);
    assert((t3 & 0x0101010101010101u64) | (s3 & 0x0101010101010101u64) == 0x0101010101010101u64);
    assert(!(b0 == c && b1 == d) && !(b1 == c && b2 == d) && !(b2 == c && b3 == d) && !(b3 == c && b4 == d)
        && !(b4 == c && b5 == d) && !(b5 == c && b6 == d) && !(b6 == c && b7 == d) && !(b7 == c && b8 == d)) by (bit_vector)
        requires
            b0 < 256, b1 < 256, b2 < 256, b3 < 256, b4 < 256, b5 < 256, b6 < 256, b7 < 256, b8 < 256, c < 256, d < 256,
            w == b0 | (b1 << 8u64) | (b2 << 16u64) | (b3 << 24u64) | (b4 << 32u64) | (b5 << 40u64) | (b6 << 48u64) | (b7 << 56u64),
            u == b1 | (b2 << 8u64) | (b3 << 16u64) | (b4 << 24u64) | (b5 << 32u64) | (b6 << 40u64) | (b7 << 48u64) | (b8 << 56u64),
            r == c | (c << 8u64) | (c << 16u64) | (c << 24u64) | (c << 32u64) | (c << 40u64) | (c << 48u64) | (c << 56u64),
            q == d | (d << 8u64) | (d << 16u64) | (d << 24u64) | (d << 32u64) | (d << 40u64) | (d << 48u64) | (d << 56u64),
            v == w ^ r, y == u ^ q,
            t1 == v | ((v >> 4u64) & 0x0F0F0F0F0F0F0F0Fu64),
            t2 == t1 | ((t1 >> 2u64) & 0x3333333333333333u64),
            t3 == t2 | ((t2 >> 1u64) & 0x5555555555555555u64),
            s1 == y | ((y >> 4u64) & 0x0F0F0F0F0F0F0F0Fu64),
            s2 == s1 | ((s1 >> 2u64) & 0x3333333333333333u64),
            s3 == s2 | ((s2 >> 1u64) & 0x5555555555555555u64),
            (t3 & 0x0101010101010101u64) | (s3 & 0x0101010101010101u64) == 0x0101010101010101u64;
}

/// The bytes `tb[x..x + 8]` as words.
pub open spec fn byte_at(tb: Seq<u8>, y: int) -> u64 {
    tb[y] as u64
}

/// The word of `tb[x..x + 8]` (little-endian).
#[inline(always)]
fn load8(tb: &[u8], x: usize) -> (r: u64)
    requires x + 8 <= tb@.len(),
    ensures
        r == word8(byte_at(tb@, x as int), byte_at(tb@, x + 1), byte_at(tb@, x + 2), byte_at(tb@, x + 3),
            byte_at(tb@, x + 4), byte_at(tb@, x + 5), byte_at(tb@, x + 6), byte_at(tb@, x + 7)),
    no_unwind
{
    // A sub-slice of constant length: one bounds check for the eight reads.
    let (_, tail) = tb.split_at(x);
    let (p, _) = tail.split_at(8);
    assert(forall|q: int| 0 <= q < 8 ==> #[trigger] p@[q] == tb@[x + q]);
    let b0 = p[0] as u64;
    let b1 = p[1] as u64;
    let b2 = p[2] as u64;
    let b3 = p[3] as u64;
    let b4 = p[4] as u64;
    let b5 = p[5] as u64;
    let b6 = p[6] as u64;
    let b7 = p[7] as u64;
    b0 | (b1 << 8u64) | (b2 << 16u64) | (b3 << 24u64) | (b4 << 32u64) | (b5 << 40u64) | (b6 << 48u64) | (b7 << 56u64)
}

/// `c` in every byte of a word.
pub fn rep_byte(c: u8) -> (r: u64)
    ensures r == rep8(c as u64),
    no_unwind
{
    let x = c as u64;
    x | (x << 8u64) | (x << 16u64) | (x << 24u64) | (x << 32u64) | (x << 40u64) | (x << 48u64) | (x << 56u64)
}

/// When true, none of `tb[x..x + 8]` is `c` (`rep == rep8(c)`).
#[inline(always)]
pub fn lacks8(tb: &[u8], x: usize, c: u8, rep: u64) -> (r: bool)
    requires x + 8 <= tb@.len(), rep == rep8(c as u64),
    ensures r ==> forall|y: int| x <= y < x + 8 ==> #[trigger] tb@[y] != c,
    no_unwind
{
    let w = load8(tb, x);
    let v = w ^ rep;
    let t1 = v | ((v >> 4u64) & 0x0F0F0F0F0F0F0F0Fu64);
    let t2 = t1 | ((t1 >> 2u64) & 0x3333333333333333u64);
    let t3 = t2 | ((t2 >> 1u64) & 0x5555555555555555u64);
    if t3 & 0x0101010101010101u64 == 0x0101010101010101u64 {
        proof {
            let ghost t = tb@;
            lemma_lacks(byte_at(t, x as int), byte_at(t, x + 1), byte_at(t, x + 2), byte_at(t, x + 3),
                byte_at(t, x + 4), byte_at(t, x + 5), byte_at(t, x + 6), byte_at(t, x + 7), c as u64);
            assert forall|y: int| x <= y < x + 8 implies #[trigger] tb@[y] != c by {
                assert(byte_at(t, y) != c as u64);
            }
        }
        true
    } else {
        false
    }
}

/// When true, all of `tb[x..x + 8]` are below 0x80.
#[inline(always)]
pub fn ascii8(tb: &[u8], x: usize) -> (r: bool)
    requires x + 8 <= tb@.len(),
    ensures r ==> forall|y: int| x <= y < x + 8 ==> #[trigger] tb@[y] < 0x80u8,
    no_unwind
{
    let w = load8(tb, x);
    if w & 0x8080808080808080u64 == 0 {
        proof {
            let ghost t = tb@;
            lemma_ascii(byte_at(t, x as int), byte_at(t, x + 1), byte_at(t, x + 2), byte_at(t, x + 3),
                byte_at(t, x + 4), byte_at(t, x + 5), byte_at(t, x + 6), byte_at(t, x + 7));
            assert forall|y: int| x <= y < x + 8 implies #[trigger] tb@[y] < 0x80u8 by {
                assert(byte_at(t, y) < 128);
            }
        }
        true
    } else {
        false
    }
}

proof fn lemma_or4(a: u64, b: u64, c: u64, d: u64)
    requires (a | b | c | d) & 0x8080808080808080u64 == 0,
    ensures
        a & 0x8080808080808080u64 == 0, b & 0x8080808080808080u64 == 0,
        c & 0x8080808080808080u64 == 0, d & 0x8080808080808080u64 == 0,
{
    assert(a & 0x8080808080808080u64 == 0 && b & 0x8080808080808080u64 == 0 && c & 0x8080808080808080u64 == 0 && d & 0x8080808080808080u64 == 0) by (bit_vector)
        requires (a | b | c | d) & 0x8080808080808080u64 == 0;
}

/// The high-bit test of eight bytes as a word: all of `tb[x..x + 8]` are ASCII when it is zero.
proof fn lemma_word_ascii(tb: Seq<u8>, x: int, w: u64)
    requires
        0 <= x, x + 8 <= tb.len(),
        w == word8(byte_at(tb, x), byte_at(tb, x + 1), byte_at(tb, x + 2), byte_at(tb, x + 3),
            byte_at(tb, x + 4), byte_at(tb, x + 5), byte_at(tb, x + 6), byte_at(tb, x + 7)),
        w & 0x8080808080808080u64 == 0,
    ensures forall|y: int| x <= y < x + 8 ==> #[trigger] tb[y] < 0x80u8,
{
    lemma_ascii(byte_at(tb, x), byte_at(tb, x + 1), byte_at(tb, x + 2), byte_at(tb, x + 3),
        byte_at(tb, x + 4), byte_at(tb, x + 5), byte_at(tb, x + 6), byte_at(tb, x + 7));
    assert forall|y: int| x <= y < x + 8 implies #[trigger] tb[y] < 0x80u8 by {
        assert(byte_at(tb, y) < 128);
    }
}

/// Whether all of `tb[x..x + 32]` are ASCII (four words, one test).
pub fn ascii32(tb: &[u8], x: usize) -> (r: bool)
    requires x + 32 <= tb@.len(), x + 32 <= usize::MAX,
    ensures r ==> forall|y: int| x <= y < x + 32 ==> #[trigger] tb@[y] < 0x80u8,
    no_unwind
{
    let a = load8(tb, x);
    let b = load8(tb, x + 8);
    let c = load8(tb, x + 16);
    let d = load8(tb, x + 24);
    if (a | b | c | d) & 0x8080808080808080u64 == 0 {
        proof {
            lemma_or4(a, b, c, d);
            lemma_word_ascii(tb@, x as int, a);
            lemma_word_ascii(tb@, x + 8, b);
            lemma_word_ascii(tb@, x + 16, c);
            lemma_word_ascii(tb@, x + 24, d);
            assert forall|y: int| x <= y < x + 32 implies #[trigger] tb@[y] < 0x80u8 by {
                if y < x + 8 { assert(tb@[y] < 0x80u8); }
                else if y < x + 16 { assert(tb@[y] < 0x80u8); }
                else if y < x + 24 { assert(tb@[y] < 0x80u8); }
                else { assert(tb@[y] < 0x80u8); }
            }
        }
        true
    } else {
        false
    }
}

/// The zero-byte flags of `w ^ rep` (low bit of a byte: that byte of `w` is not the repeated byte).
#[inline(always)]
fn nz_flags(w: u64, rep: u64) -> (r: u64)
    ensures r == nzfold(w ^ rep),
    no_unwind
{
    let v = w ^ rep;
    let t1 = v | ((v >> 4u64) & 0x0F0F0F0F0F0F0F0Fu64);
    let t2 = t1 | ((t1 >> 2u64) & 0x3333333333333333u64);
    let t3 = t2 | ((t2 >> 1u64) & 0x5555555555555555u64);
    t3 & 0x0101010101010101u64
}

/// When true, no `y` in `[x, x + 8)` has `tb[y] == c && tb[y + 1] == d` (`rc == rep8(c)`, `rd == rep8(d)`).
#[inline(always)]
pub fn lacks_pair8(tb: &[u8], x: usize, x1: usize, c: u8, d: u8, rc: u64, rd: u64) -> (r: bool)
    requires x + 9 <= tb@.len(), x1 == x + 1, rc == rep8(c as u64), rd == rep8(d as u64),
    ensures r ==> forall|y: int| x <= y < x + 8 ==> !(#[trigger] tb@[y] == c && tb@[y + 1] == d),
    no_unwind
{
    let w = load8(tb, x);
    let u = load8(tb, x1);
    let f = nz_flags(w, rc) | nz_flags(u, rd);
    if f == 0x0101010101010101u64 {
        proof {
            let ghost t = tb@;
            lemma_pair(byte_at(t, x as int), byte_at(t, x + 1), byte_at(t, x + 2), byte_at(t, x + 3), byte_at(t, x + 4),
                byte_at(t, x + 5), byte_at(t, x + 6), byte_at(t, x + 7), byte_at(t, x + 8), c as u64, d as u64);
            assert forall|y: int| x <= y < x + 8 implies !(#[trigger] tb@[y] == c && tb@[y + 1] == d) by {
                assert(byte_at(t, y) == tb@[y] as u64);
                assert(byte_at(t, y + 1) == tb@[y + 1] as u64);
            }
        }
        true
    } else {
        false
    }
}

/// A flag word is a subset of the low bits of the bytes.
proof fn lemma_flags_sub(t3: u64)
    ensures (t3 & 0x0101010101010101u64) & 0x0101010101010101u64 == t3 & 0x0101010101010101u64,
{
    assert((t3 & 0x0101010101010101u64) & 0x0101010101010101u64 == t3 & 0x0101010101010101u64) by (bit_vector);
}

proof fn lemma_or_sub(a: u64, b: u64)
    requires a & 0x0101010101010101u64 == a, b & 0x0101010101010101u64 == b,
    ensures (a | b) & 0x0101010101010101u64 == (a | b),
{
    assert((a | b) & 0x0101010101010101u64 == (a | b)) by (bit_vector)
        requires a & 0x0101010101010101u64 == a, b & 0x0101010101010101u64 == b;
}

/// Four flag words whose AND has every flag: each has every flag.
proof fn lemma_and4(a: u64, b: u64, c: u64, d: u64)
    requires
        a & 0x0101010101010101u64 == a, b & 0x0101010101010101u64 == b,
        c & 0x0101010101010101u64 == c, d & 0x0101010101010101u64 == d,
        a & b & c & d == 0x0101010101010101u64,
    ensures
        a == 0x0101010101010101u64, b == 0x0101010101010101u64,
        c == 0x0101010101010101u64, d == 0x0101010101010101u64,
{
    assert(a == 0x0101010101010101u64 && b == 0x0101010101010101u64 && c == 0x0101010101010101u64 && d == 0x0101010101010101u64) by (bit_vector)
        requires
            a & 0x0101010101010101u64 == a, b & 0x0101010101010101u64 == b,
            c & 0x0101010101010101u64 == c, d & 0x0101010101010101u64 == d,
            a & b & c & d == 0x0101010101010101u64;
}

/// The flags of `tb[x..x + 8]` against `c`: every flag set means no byte there is `c`.
#[inline(always)]
fn lacks_flags(tb: &[u8], x: usize, c: u8, rep: u64) -> (f: u64)
    requires x + 8 <= tb@.len(), rep == rep8(c as u64),
    ensures
        f & 0x0101010101010101u64 == f,
        f == 0x0101010101010101u64 ==> forall|y: int| x <= y < x + 8 ==> #[trigger] tb@[y] != c,
    no_unwind
{
    let w = load8(tb, x);
    let f = nz_flags(w, rep);
    proof {
        let v = w ^ rep;
        let t1 = v | ((v >> 4u64) & 0x0F0F0F0F0F0F0F0Fu64);
        let t2 = t1 | ((t1 >> 2u64) & 0x3333333333333333u64);
        let t3 = t2 | ((t2 >> 1u64) & 0x5555555555555555u64);
        lemma_flags_sub(t3);
        if f == 0x0101010101010101u64 {
            let ghost t = tb@;
            lemma_lacks(byte_at(t, x as int), byte_at(t, x + 1), byte_at(t, x + 2), byte_at(t, x + 3),
                byte_at(t, x + 4), byte_at(t, x + 5), byte_at(t, x + 6), byte_at(t, x + 7), c as u64);
            assert forall|y: int| x <= y < x + 8 implies #[trigger] tb@[y] != c by {
                assert(byte_at(t, y) != c as u64);
            }
        }
    }
    f
}

/// When true, none of `tb[x..x + 32]` is `c` (`rep == rep8(c)`): four words, one test.
#[inline(always)]
pub fn lacks32(tb: &[u8], x: usize, c: u8, rep: u64) -> (r: bool)
    requires x + 32 <= tb@.len(), x + 32 <= usize::MAX, rep == rep8(c as u64),
    ensures r ==> forall|y: int| x <= y < x + 32 ==> #[trigger] tb@[y] != c,
    no_unwind
{
    let a = lacks_flags(tb, x, c, rep);
    let b = lacks_flags(tb, x + 8, c, rep);
    let d = lacks_flags(tb, x + 16, c, rep);
    let e = lacks_flags(tb, x + 24, c, rep);
    if a & b & d & e == 0x0101010101010101u64 {
        proof {
            lemma_and4(a, b, d, e);
            assert forall|y: int| x <= y < x + 32 implies #[trigger] tb@[y] != c by {
                if y < x + 8 { assert(tb@[y] != c); }
                else if y < x + 16 { assert(tb@[y] != c); }
                else if y < x + 24 { assert(tb@[y] != c); }
                else { assert(tb@[y] != c); }
            }
        }
        true
    } else {
        false
    }
}

/// The flags of `tb[x..x + 9]` against the pair `c d`: every flag set means no `y` in `[x, x + 8)` has
/// `tb[y] == c && tb[y + 1] == d`.
#[inline(always)]
fn pair_flags(tb: &[u8], x: usize, x1: usize, c: u8, d: u8, rc: u64, rd: u64) -> (f: u64)
    requires x + 9 <= tb@.len(), x1 == x + 1, rc == rep8(c as u64), rd == rep8(d as u64),
    ensures
        f & 0x0101010101010101u64 == f,
        f == 0x0101010101010101u64 ==> forall|y: int| x <= y < x + 8 ==> !(#[trigger] tb@[y] == c && tb@[y + 1] == d),
    no_unwind
{
    let w = load8(tb, x);
    let u = load8(tb, x1);
    let fw = nz_flags(w, rc);
    let fu = nz_flags(u, rd);
    let f = fw | fu;
    proof {
        let v = w ^ rc;
        let t1 = v | ((v >> 4u64) & 0x0F0F0F0F0F0F0F0Fu64);
        let t2 = t1 | ((t1 >> 2u64) & 0x3333333333333333u64);
        let t3 = t2 | ((t2 >> 1u64) & 0x5555555555555555u64);
        lemma_flags_sub(t3);
        let y = u ^ rd;
        let s1 = y | ((y >> 4u64) & 0x0F0F0F0F0F0F0F0Fu64);
        let s2 = s1 | ((s1 >> 2u64) & 0x3333333333333333u64);
        let s3 = s2 | ((s2 >> 1u64) & 0x5555555555555555u64);
        lemma_flags_sub(s3);
        lemma_or_sub(fw, fu);
        if f == 0x0101010101010101u64 {
            let ghost t = tb@;
            lemma_pair(byte_at(t, x as int), byte_at(t, x + 1), byte_at(t, x + 2), byte_at(t, x + 3), byte_at(t, x + 4),
                byte_at(t, x + 5), byte_at(t, x + 6), byte_at(t, x + 7), byte_at(t, x + 8), c as u64, d as u64);
            assert forall|y: int| x <= y < x + 8 implies !(#[trigger] tb@[y] == c && tb@[y + 1] == d) by {
                assert(byte_at(t, y) == tb@[y] as u64);
                assert(byte_at(t, y + 1) == tb@[y + 1] as u64);
            }
        }
    }
    f
}

/// When true, no `y` in `[x, x + 32)` has `tb[y] == c && tb[y + 1] == d`: four word pairs, one test.
#[inline(always)]
pub fn lacks_pair32(tb: &[u8], x: usize, c: u8, d: u8, rc: u64, rd: u64) -> (r: bool)
    requires x + 33 <= tb@.len(), x + 33 <= usize::MAX, rc == rep8(c as u64), rd == rep8(d as u64),
    ensures r ==> forall|y: int| x <= y < x + 32 ==> !(#[trigger] tb@[y] == c && tb@[y + 1] == d),
    no_unwind
{
    let a = pair_flags(tb, x, x + 1, c, d, rc, rd);
    let b = pair_flags(tb, x + 8, x + 9, c, d, rc, rd);
    let g = pair_flags(tb, x + 16, x + 17, c, d, rc, rd);
    let h = pair_flags(tb, x + 24, x + 25, c, d, rc, rd);
    if a & b & g & h == 0x0101010101010101u64 {
        proof {
            lemma_and4(a, b, g, h);
            assert forall|y: int| x <= y < x + 32 implies !(#[trigger] tb@[y] == c && tb@[y + 1] == d) by {
                if y < x + 8 { assert(!(tb@[y] == c && tb@[y + 1] == d)); }
                else if y < x + 16 { assert(!(tb@[y] == c && tb@[y + 1] == d)); }
                else if y < x + 24 { assert(!(tb@[y] == c && tb@[y + 1] == d)); }
                else { assert(!(tb@[y] == c && tb@[y + 1] == d)); }
            }
        }
        true
    } else {
        false
    }
}

} // verus!
