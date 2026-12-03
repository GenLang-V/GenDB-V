//! Bit `y` of an array of 64-bit words, and the bit-vector facts of setting and reading one bit.
use vstd::prelude::*;

verus! {

pub open spec fn bit(seen: Seq<u64>, y: int) -> bool {
    (seen[y / 64] >> ((y % 64) as u64)) & 1u64 == 1u64
}

pub proof fn lemma_bit_set(w: u64, i: u64, j: u64)
    requires i < 64, j < 64,
    ensures ((w | (1u64 << i)) >> j) & 1u64 == (if i == j { 1u64 } else { (w >> j) & 1u64 }),
{
    assert(((w | (1u64 << i)) >> j) & 1u64 == (if i == j { 1u64 } else { (w >> j) & 1u64 })) by (bit_vector)
        requires i < 64, j < 64;
}

pub proof fn lemma_bit_zero(j: u64)
    requires j < 64,
    ensures (0u64 >> j) & 1u64 == 0u64,
{
    assert((0u64 >> j) & 1u64 == 0u64) by (bit_vector) requires j < 64;
}

pub proof fn lemma_word_bit(y: int, z: int)
    requires 0 <= y, 0 <= z, y / 64 == z / 64, y % 64 == z % 64,
    ensures y == z,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(y, 64);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(z, 64);
}

pub open spec fn mbit(m: u64, q: int) -> bool {
    (m >> (q as u64)) & 1u64 == 1u64
}

pub proof fn lemma_mbit_or(x: u64, b: u64, c: u64)
    requires b < 64, c < 64,
    ensures mbit(x | (1u64 << b), c as int) == (mbit(x, c as int) || b == c),
{
    assert((((x | (1u64 << b)) >> c) & 1u64 == 1u64) == (((x >> c) & 1u64 == 1u64) || b == c)) by (bit_vector)
        requires b < 64, c < 64;
}

pub proof fn lemma_mbit_and(x: u64, y: u64, c: u64)
    requires c < 64,
    ensures mbit(x & y, c as int) == (mbit(x, c as int) && mbit(y, c as int)),
{
    assert((((x & y) >> c) & 1u64 == 1u64) == (((x >> c) & 1u64 == 1u64) && ((y >> c) & 1u64 == 1u64))) by (bit_vector)
        requires c < 64;
}

pub proof fn lemma_mbit_xor(x: u64, y: u64, c: u64)
    requires c < 64,
    ensures mbit(x ^ y, c as int) == (mbit(x, c as int) != mbit(y, c as int)),
{
    assert((((x ^ y) >> c) & 1u64 == 1u64) == (((x >> c) & 1u64 == 1u64) != ((y >> c) & 1u64 == 1u64))) by (bit_vector)
        requires c < 64;
}

pub proof fn lemma_mbit_zero(c: u64)
    requires c < 64,
    ensures !mbit(0u64, c as int),
{
    assert((0u64 >> c) & 1u64 == 0u64) by (bit_vector);
}

pub fn low_bits(len: usize) -> (m: u64)
    requires len <= 64,
    ensures forall|q: int| 0 <= q < 64 ==> #[trigger] mbit(m, q) == (q < len),
    no_unwind
{
    if len == 64 {
        proof {
            assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(0xffff_ffff_ffff_ffffu64, q) == (q < len) by {
                let c = q as u64;
                assert(((0xffff_ffff_ffff_ffffu64 >> c) & 1u64 == 1u64)) by (bit_vector) requires c < 64;
            }
        }
        0xffff_ffff_ffff_ffffu64
    } else {
        let l = len as u64;
        assert((1u64 << l) >= 1u64) by (bit_vector) requires l < 64;
        let m = (1u64 << l) - 1;
        proof {
            assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(m, q) == (q < len) by {
                let c = q as u64;
                assert(((sub(1u64 << l, 1u64) >> c) & 1u64 == 1u64) == (c < l)) by (bit_vector) requires c < 64, l < 64;
            }
        }
        m
    }
}

} // verus!
