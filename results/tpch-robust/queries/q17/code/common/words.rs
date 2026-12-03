//! Byte strings compared eight bytes at a time: `word_at` reads 8 bytes of a byte slice as one little-endian `u64`
//! (the compiler turns it into one load when the bounds are known), `lit_word` packs the first (up to 8) bytes of a
//! literal, and `lemma_mask_eq` states that two words agree on their first `k` bytes exactly when their XOR under
//! `low_mask(k)` is zero. No property of the text values is assumed: any length, any byte.
use vstd::prelude::*;

verus! {

/// Byte `j` (`0..8`) of the little-endian word `w`.
pub open spec fn byte_of(w: u64, j: u64) -> u64 { (w >> ((8 * j) as u64)) & 255u64 }

/// The first `k` bytes (`k <= 8`) of a word: the mask of its low `8k` bits.
pub open spec fn low_mask(k: u64) -> u64 {
    if k == 0 { 0u64 } else if k == 1 { 0xFFu64 } else if k == 2 { 0xFFFFu64 } else if k == 3 { 0xFF_FFFFu64 }
    else if k == 4 { 0xFFFF_FFFFu64 } else if k == 5 { 0xFF_FFFF_FFFFu64 } else if k == 6 { 0xFFFF_FFFF_FFFFu64 }
    else if k == 7 { 0xFF_FFFF_FFFF_FFFFu64 } else { 0xFFFF_FFFF_FFFF_FFFFu64 }
}

/// `low_mask(k)` computed.
#[inline(always)]
pub fn low_mask_exec(k: u64) -> (m: u64)
    ensures m == low_mask(k),
{
    if k == 0 { 0u64 } else if k == 1 { 0xFFu64 } else if k == 2 { 0xFFFFu64 } else if k == 3 { 0xFF_FFFFu64 }
    else if k == 4 { 0xFFFF_FFFFu64 } else if k == 5 { 0xFF_FFFF_FFFFu64 } else if k == 6 { 0xFFFF_FFFF_FFFFu64 }
    else if k == 7 { 0xFF_FFFF_FFFF_FFFFu64 } else { 0xFFFF_FFFF_FFFF_FFFFu64 }
}

/// Words `x` and `y` agree on their first `k` bytes.
pub open spec fn bytes_agree(x: u64, y: u64, k: u64) -> bool {
    forall|j: u64| j < k ==> #[trigger] byte_of(x, j) == byte_of(y, j)
}

/// Word `w` holds the bytes `b[s..s + k]` as its first `k` bytes.
pub open spec fn word_holds(w: u64, b: Seq<u8>, s: int, k: u64) -> bool {
    forall|j: u64| j < k ==> #[trigger] byte_of(w, j) == b[s + j] as u64
}

/// Agreement under the mask is agreement of the first `k` bytes.
pub proof fn lemma_mask_eq(x: u64, y: u64, k: u64)
    requires k <= 8,
    ensures ((x ^ y) & low_mask(k) == 0) == bytes_agree(x, y, k),
{
    let d = x ^ y;
    assert forall|j: u64| j < 8 implies (#[trigger] byte_of(x, j) == byte_of(y, j)) == (byte_of(d, j) == 0) by {
        let s = (8 * j) as u64;
        assert(s < 64);
        assert((((x >> s) & 255u64) == ((y >> s) & 255u64)) == ((((x ^ y) >> s) & 255u64) == 0u64)) by (bit_vector);
    }
    let b0 = byte_of(d, 0) == 0;
    let b1 = byte_of(d, 1) == 0;
    let b2 = byte_of(d, 2) == 0;
    let b3 = byte_of(d, 3) == 0;
    let b4 = byte_of(d, 4) == 0;
    let b5 = byte_of(d, 5) == 0;
    let b6 = byte_of(d, 6) == 0;
    let b7 = byte_of(d, 7) == 0;
    assert(b0 == ((d >> 0u64) & 255u64 == 0u64));
    assert(b1 == ((d >> 8u64) & 255u64 == 0u64));
    assert(b2 == ((d >> 16u64) & 255u64 == 0u64));
    assert(b3 == ((d >> 24u64) & 255u64 == 0u64));
    assert(b4 == ((d >> 32u64) & 255u64 == 0u64));
    assert(b5 == ((d >> 40u64) & 255u64 == 0u64));
    assert(b6 == ((d >> 48u64) & 255u64 == 0u64));
    assert(b7 == ((d >> 56u64) & 255u64 == 0u64));
    let m = low_mask(k);
    let all = (d & m == 0);
    if k == 0 {
        assert(d & 0u64 == 0u64) by (bit_vector);
    } else if k == 1 {
        assert((d & 0xFFu64 == 0u64) == ((d >> 0u64) & 255u64 == 0u64)) by (bit_vector);
    } else if k == 2 {
        assert((d & 0xFFFFu64 == 0u64) == ((d >> 0u64) & 255u64 == 0u64 && (d >> 8u64) & 255u64 == 0u64)) by (bit_vector);
    } else if k == 3 {
        assert((d & 0xFF_FFFFu64 == 0u64) == ((d >> 0u64) & 255u64 == 0u64 && (d >> 8u64) & 255u64 == 0u64
            && (d >> 16u64) & 255u64 == 0u64)) by (bit_vector);
    } else if k == 4 {
        assert((d & 0xFFFF_FFFFu64 == 0u64) == ((d >> 0u64) & 255u64 == 0u64 && (d >> 8u64) & 255u64 == 0u64
            && (d >> 16u64) & 255u64 == 0u64 && (d >> 24u64) & 255u64 == 0u64)) by (bit_vector);
    } else if k == 5 {
        assert((d & 0xFF_FFFF_FFFFu64 == 0u64) == ((d >> 0u64) & 255u64 == 0u64 && (d >> 8u64) & 255u64 == 0u64
            && (d >> 16u64) & 255u64 == 0u64 && (d >> 24u64) & 255u64 == 0u64 && (d >> 32u64) & 255u64 == 0u64)) by (bit_vector);
    } else if k == 6 {
        assert((d & 0xFFFF_FFFF_FFFFu64 == 0u64) == ((d >> 0u64) & 255u64 == 0u64 && (d >> 8u64) & 255u64 == 0u64
            && (d >> 16u64) & 255u64 == 0u64 && (d >> 24u64) & 255u64 == 0u64 && (d >> 32u64) & 255u64 == 0u64
            && (d >> 40u64) & 255u64 == 0u64)) by (bit_vector);
    } else if k == 7 {
        assert((d & 0xFF_FFFF_FFFF_FFFFu64 == 0u64) == ((d >> 0u64) & 255u64 == 0u64 && (d >> 8u64) & 255u64 == 0u64
            && (d >> 16u64) & 255u64 == 0u64 && (d >> 24u64) & 255u64 == 0u64 && (d >> 32u64) & 255u64 == 0u64
            && (d >> 40u64) & 255u64 == 0u64 && (d >> 48u64) & 255u64 == 0u64)) by (bit_vector);
    } else {
        assert(m == 0xFFFF_FFFF_FFFF_FFFFu64);
        assert((d & 0xFFFF_FFFF_FFFF_FFFFu64 == 0u64) == ((d >> 0u64) & 255u64 == 0u64 && (d >> 8u64) & 255u64 == 0u64
            && (d >> 16u64) & 255u64 == 0u64 && (d >> 24u64) & 255u64 == 0u64 && (d >> 32u64) & 255u64 == 0u64
            && (d >> 40u64) & 255u64 == 0u64 && (d >> 48u64) & 255u64 == 0u64 && (d >> 56u64) & 255u64 == 0u64)) by (bit_vector);
    }
    // each byte j < k is one of the eight named above
    if all {
        assert forall|j: u64| j < k implies #[trigger] byte_of(x, j) == byte_of(y, j) by {
            assert(byte_of(d, j) == 0);
        }
    } else if bytes_agree(x, y, k) {
        assert(byte_of(x, 0) == byte_of(y, 0) || k < 1);
        assert(k > 1 ==> byte_of(x, 1) == byte_of(y, 1));
        assert(k > 2 ==> byte_of(x, 2) == byte_of(y, 2));
        assert(k > 3 ==> byte_of(x, 3) == byte_of(y, 3));
        assert(k > 4 ==> byte_of(x, 4) == byte_of(y, 4));
        assert(k > 5 ==> byte_of(x, 5) == byte_of(y, 5));
        assert(k > 6 ==> byte_of(x, 6) == byte_of(y, 6));
        assert(k > 7 ==> byte_of(x, 7) == byte_of(y, 7));
    }
}

/// Eight bytes packed little-endian: each byte comes back out.
proof fn lemma_pack8(a0: u64, a1: u64, a2: u64, a3: u64, a4: u64, a5: u64, a6: u64, a7: u64, w: u64)
    requires
        a0 < 256, a1 < 256, a2 < 256, a3 < 256, a4 < 256, a5 < 256, a6 < 256, a7 < 256,
        w == a0 | (a1 << 8u64) | (a2 << 16u64) | (a3 << 24u64) | (a4 << 32u64) | (a5 << 40u64) | (a6 << 48u64) | (a7 << 56u64),
    ensures
        (w >> 0u64) & 255u64 == a0, (w >> 8u64) & 255u64 == a1, (w >> 16u64) & 255u64 == a2, (w >> 24u64) & 255u64 == a3,
        (w >> 32u64) & 255u64 == a4, (w >> 40u64) & 255u64 == a5, (w >> 48u64) & 255u64 == a6, (w >> 56u64) & 255u64 == a7,
{
    assert((a0 < 256u64 && a1 < 256u64 && a2 < 256u64 && a3 < 256u64 && a4 < 256u64 && a5 < 256u64 && a6 < 256u64
        && a7 < 256u64 && w == a0 | (a1 << 8u64) | (a2 << 16u64) | (a3 << 24u64) | (a4 << 32u64) | (a5 << 40u64)
        | (a6 << 48u64) | (a7 << 56u64)) ==>
        ((w >> 0u64) & 255u64 == a0 && (w >> 8u64) & 255u64 == a1 && (w >> 16u64) & 255u64 == a2
        && (w >> 24u64) & 255u64 == a3 && (w >> 32u64) & 255u64 == a4 && (w >> 40u64) & 255u64 == a5
        && (w >> 48u64) & 255u64 == a6 && (w >> 56u64) & 255u64 == a7)) by (bit_vector);
}

/// Bytes `b[s..s + 8]` as one little-endian word (the caller has checked `s <= b.len() - 8` against `b.len()`
/// itself, so the compiler drops the eight bounds checks and loads the word at once).
#[inline(always)]
pub fn word_at(b: &[u8], s: usize) -> (w: u64)
    requires s + 8 <= b@.len(),
    ensures word_holds(w, b@, s as int, 8),
    no_unwind
{
    let a0 = b[s] as u64;
    let a1 = b[s + 1] as u64;
    let a2 = b[s + 2] as u64;
    let a3 = b[s + 3] as u64;
    let a4 = b[s + 4] as u64;
    let a5 = b[s + 5] as u64;
    let a6 = b[s + 6] as u64;
    let a7 = b[s + 7] as u64;
    let w = a0 | (a1 << 8u64) | (a2 << 16u64) | (a3 << 24u64) | (a4 << 32u64) | (a5 << 40u64) | (a6 << 48u64) | (a7 << 56u64);
    proof {
        lemma_pack8(a0, a1, a2, a3, a4, a5, a6, a7, w);
        assert forall|j: u64| j < 8 implies #[trigger] byte_of(w, j) == b@[s + j] as u64 by {
            if j == 0 { assert(b@[s + j] == b@[s as int]); }
            else if j == 1 { assert(b@[s + j] == b@[s + 1]); }
            else if j == 2 { assert(b@[s + j] == b@[s + 2]); }
            else if j == 3 { assert(b@[s + j] == b@[s + 3]); }
            else if j == 4 { assert(b@[s + j] == b@[s + 4]); }
            else if j == 5 { assert(b@[s + j] == b@[s + 5]); }
            else if j == 6 { assert(b@[s + j] == b@[s + 6]); }
            else { assert(b@[s + j] == b@[s + 7]); }
        }
    }
    w
}

/// The first `k = min(n, 8)` bytes of the literal `lit` (`n` bytes) packed into a word (the other bytes zero), and
/// the mask of those `k` bytes.
pub fn lit_word(lit: &[u8]) -> (r: (u64, u64))
    ensures
        r.1 == low_mask(if lit@.len() < 8 { lit@.len() as u64 } else { 8u64 }),
        word_holds(r.0, lit@, 0, if lit@.len() < 8 { lit@.len() as u64 } else { 8u64 }),
{
    let n = lit.len();
    let k: u64 = if n < 8 { n as u64 } else { 8 };
    let mut w: u64 = 0;
    let mut j: u64 = 0;
    proof {
        assert forall|i: u64| i < 8 implies #[trigger] byte_of(0u64, i) == 0 by {
            let t = (8 * i) as u64;
            assert((0u64 >> t) & 255u64 == 0u64) by (bit_vector);
        }
    }
    while j < k
        invariant
            k <= 8, k as int <= lit@.len(), j <= k, n == lit@.len(),
            forall|i: u64| i < j ==> #[trigger] byte_of(w, i) == lit@[0 + i] as u64,
            forall|i: u64| j <= i < 8 ==> #[trigger] byte_of(w, i) == 0,
        decreases k - j,
    {
        let a = lit[j as usize] as u64;
        let s = 8 * j;
        let w1 = w | (a << s);
        proof {
            assert(byte_of(w, j) == 0);
            assert(s % 8 == 0);
            assert forall|i: u64| i < 8 implies #[trigger] byte_of(w1, i) == if i == j { a } else { byte_of(w, i) } by {
                let t = (8 * i) as u64;
                assert(t < 64 && t % 8 == 0 && (i == j) == (t == s));
                assert(((w >> s) & 255u64 == 0u64 && a < 256u64 && s < 64u64 && t < 64u64 && (s % 8u64 == 0u64) && (t % 8u64 == 0u64)) ==>
                    (((w | (a << s)) >> t) & 255u64 == if t == s { a } else { (w >> t) & 255u64 })) by (bit_vector);
            }
        }
        w = w1;
        j = j + 1;
    }
    let m = low_mask_exec(k);
    (w, m)
}

} // verus!
