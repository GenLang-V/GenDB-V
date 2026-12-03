//! Bytes eight at a time: the little-endian word of 8 bytes (`w8`), the fact that equal words have equal bytes
//! (`lemma_w8_inj`), and a hash of a byte range that takes one multiplication per word (`whash`). The text
//! comparisons step over equal words and compare bytes only in the word that differs and after the last whole word.
use vstd::prelude::*;
use crate::spec::text::lex_cmp;

verus! {

/// The word of the bytes `b[i..i + 8]`, the first byte lowest.
pub open spec fn w8(b: Seq<u8>, i: int) -> u64 {
    (b[i] as u64) | ((b[i + 1] as u64) << 8u64) | ((b[i + 2] as u64) << 16u64) | ((b[i + 3] as u64) << 24u64)
        | ((b[i + 4] as u64) << 32u64) | ((b[i + 5] as u64) << 40u64) | ((b[i + 6] as u64) << 48u64)
        | ((b[i + 7] as u64) << 56u64)
}

/// The word of `b[i..i + 8]`.
#[inline(always)]
pub fn word_at(b: &[u8], i: usize) -> (w: u64)
    requires i + 8 <= b@.len(),
    ensures w == w8(b@, i as int),
    no_unwind
{
    let (_, r) = b.split_at(i);
    let (s, _) = r.split_at(8);
    proof {
        assert(s@ =~= b@.subrange(i as int, i + 8));
    }
    (s[0] as u64) | ((s[1] as u64) << 8u64) | ((s[2] as u64) << 16u64) | ((s[3] as u64) << 24u64)
        | ((s[4] as u64) << 32u64) | ((s[5] as u64) << 40u64) | ((s[6] as u64) << 48u64) | ((s[7] as u64) << 56u64)
}

/// The bytes of a word are its eight bytes back.
proof fn lemma_w8_bytes(a0: u64, a1: u64, a2: u64, a3: u64, a4: u64, a5: u64, a6: u64, a7: u64, w: u64)
    requires
        a0 < 256, a1 < 256, a2 < 256, a3 < 256, a4 < 256, a5 < 256, a6 < 256, a7 < 256,
        w == a0 | (a1 << 8u64) | (a2 << 16u64) | (a3 << 24u64) | (a4 << 32u64) | (a5 << 40u64) | (a6 << 48u64) | (a7 << 56u64),
    ensures
        w & 0xffu64 == a0, (w >> 8u64) & 0xffu64 == a1, (w >> 16u64) & 0xffu64 == a2, (w >> 24u64) & 0xffu64 == a3,
        (w >> 32u64) & 0xffu64 == a4, (w >> 40u64) & 0xffu64 == a5, (w >> 48u64) & 0xffu64 == a6, (w >> 56u64) & 0xffu64 == a7,
{
    assert(w & 0xffu64 == a0 && (w >> 8u64) & 0xffu64 == a1 && (w >> 16u64) & 0xffu64 == a2 && (w >> 24u64) & 0xffu64 == a3
        && (w >> 32u64) & 0xffu64 == a4 && (w >> 40u64) & 0xffu64 == a5 && (w >> 48u64) & 0xffu64 == a6
        && (w >> 56u64) & 0xffu64 == a7) by (bit_vector)
        requires
            a0 < 256, a1 < 256, a2 < 256, a3 < 256, a4 < 256, a5 < 256, a6 < 256, a7 < 256,
            w == a0 | (a1 << 8u64) | (a2 << 16u64) | (a3 << 24u64) | (a4 << 32u64) | (a5 << 40u64) | (a6 << 48u64) | (a7 << 56u64);
}

/// Equal words have equal bytes.
pub proof fn lemma_w8_inj(a: Seq<u8>, i: int, b: Seq<u8>, j: int)
    requires 0 <= i, i + 8 <= a.len(), 0 <= j, j + 8 <= b.len(), w8(a, i) == w8(b, j),
    ensures forall|k: int| 0 <= k < 8 ==> #[trigger] a[i + k] == b[j + k],
{
    lemma_w8_bytes(a[i] as u64, a[i + 1] as u64, a[i + 2] as u64, a[i + 3] as u64, a[i + 4] as u64, a[i + 5] as u64,
        a[i + 6] as u64, a[i + 7] as u64, w8(a, i));
    lemma_w8_bytes(b[j] as u64, b[j + 1] as u64, b[j + 2] as u64, b[j + 3] as u64, b[j + 4] as u64, b[j + 5] as u64,
        b[j + 6] as u64, b[j + 7] as u64, w8(b, j));
    assert forall|k: int| 0 <= k < 8 implies #[trigger] a[i + k] == b[j + k] by {
        assert(a[i + k] as u64 == b[j + k] as u64);
    }
}

/// The multipliers of the word hash (odd; any values are correct, these spread words well).
pub const WK1: u64 = 0x9e37_79b9_7f4a_7c15;
pub const WK2: u64 = 0xff51_afd7_ed55_8ccd;
pub const WK3: u64 = 0xc4ce_b9fe_1a85_ec53;

/// The 128-bit product of `x` and `k`, its high half folded into its low half.
pub open spec fn mix(x: u64, k: u64) -> u64 {
    let p = (x as u128).wrapping_mul(k as u128);
    (p as u64) ^ ((p >> 64u128) as u64)
}

/// `mix`.
#[inline(always)]
pub fn mix_exec(x: u64, k: u64) -> (r: u64)
    ensures r == mix(x, k),
{
    let p = (x as u128).wrapping_mul(k as u128);
    (p as u64) ^ ((p >> 64u128) as u64)
}

/// One step of the word hash with the word `w` on the state of two 64-bit lanes (a 128-bit state, so that two inputs
/// reach one state only by chance, about one pair in 2^64, and not by solving for a word): each lane mixes itself with
/// the word and takes the other lane in.
pub open spec fn wstep(h: (u64, u64), w: u64) -> (u64, u64) {
    (mix(h.0 ^ w, WK1) ^ h.1, mix(h.1 ^ w, WK2) ^ ((h.0 << 32u64) | (h.0 >> 32u64)))
}

/// The hash state after the bytes `b[i..]` from state `h`: a step per whole word, then a step per byte.
pub open spec fn whash_from(h: (u64, u64), b: Seq<u8>, i: int) -> (u64, u64)
    decreases b.len() - i,
{
    if i < 0 || i >= b.len() {
        h
    } else if i + 8 <= b.len() {
        whash_from(wstep(h, w8(b, i)), b, i + 8)
    } else {
        whash_from(wstep(h, b[i] as u64), b, i + 1)
    }
}

/// The start state of a hash of `n` bytes.
pub open spec fn len_seed(n: int) -> (u64, u64) { (0xcbf2_9ce4_8422_2325u64 ^ (n as u64), 0x2545_f491_4f6c_dd1du64) }

/// The hash of the bytes `b`: the two lanes of the final state mixed into one word.
pub open spec fn whash(b: Seq<u8>) -> u64 {
    let h = whash_from(len_seed(b.len() as int), b, 0);
    mix(h.0, WK3) ^ h.1
}

/// The hash of `bytes[a..a + len]` (`whash`).
pub fn hash_range(bytes: &[u8], a: usize, len: usize) -> (h: u64)
    requires a + len <= bytes@.len(),
    ensures h == whash(bytes@.subrange(a as int, a + len)),
{
    let ghost nm = bytes@.subrange(a as int, a + len);
    let blen = bytes.len();
    let mut x: u64 = 0xcbf2_9ce4_8422_2325u64 ^ (len as u64);
    let mut y: u64 = 0x2545_f491_4f6c_dd1du64;
    let mut i: usize = 0;
    while len - i >= 8
        invariant
            blen == bytes@.len(), a + len <= bytes@.len(), nm == bytes@.subrange(a as int, a + len), nm.len() == len, i <= len,
            whash_from((x, y), nm, i as int) == whash_from(len_seed(len as int), nm, 0),
        decreases len - i,
    {
        let w = word_at(bytes, a + i);
        proof {
            assert(w8(bytes@, a + i) == w8(nm, i as int)) by {
                assert(nm[i as int] == bytes@[a + i]);
                assert(nm[i + 1] == bytes@[a + i + 1]);
                assert(nm[i + 2] == bytes@[a + i + 2]);
                assert(nm[i + 3] == bytes@[a + i + 3]);
                assert(nm[i + 4] == bytes@[a + i + 4]);
                assert(nm[i + 5] == bytes@[a + i + 5]);
                assert(nm[i + 6] == bytes@[a + i + 6]);
                assert(nm[i + 7] == bytes@[a + i + 7]);
            }
        }
        let nx = mix_exec(x ^ w, WK1) ^ y;
        let ny = mix_exec(y ^ w, WK2) ^ ((x << 32u64) | (x >> 32u64));
        x = nx;
        y = ny;
        i = i + 8;
    }
    while i < len
        invariant
            blen == bytes@.len(), a + len <= bytes@.len(), nm == bytes@.subrange(a as int, a + len), nm.len() == len, i <= len, len < i + 8,
            whash_from((x, y), nm, i as int) == whash_from(len_seed(len as int), nm, 0),
        decreases len - i,
    {
        let w = bytes[a + i] as u64;
        proof { assert(nm[i as int] as u64 == w); }
        let nx = mix_exec(x ^ w, WK1) ^ y;
        let ny = mix_exec(y ^ w, WK2) ^ ((x << 32u64) | (x >> 32u64));
        x = nx;
        y = ny;
        i = i + 1;
    }
    proof { assert(whash_from((x, y), nm, i as int) == (x, y)); }
    mix_exec(x, WK3) ^ y
}

/// Whether `a[ia..ia + len]` and `b[ib..ib + len]` are the same bytes: equal words are stepped over.
pub fn range_eq(a: &[u8], ia: usize, b: &[u8], ib: usize, len: usize) -> (r: bool)
    requires ia + len <= a@.len(), ib + len <= b@.len(),
    ensures r == (a@.subrange(ia as int, ia + len) == b@.subrange(ib as int, ib + len)),
{
    let ghost x = a@.subrange(ia as int, ia + len);
    let ghost y = b@.subrange(ib as int, ib + len);
    let alen = a.len();
    let blen = b.len();
    let mut i: usize = 0;
    // whole words while they are equal; a word that differs is left to the bytes
    while len - i >= 8
        invariant
            alen == a@.len(), blen == b@.len(),
            ia + len <= a@.len(), ib + len <= b@.len(), x == a@.subrange(ia as int, ia + len), y == b@.subrange(ib as int, ib + len),
            i <= len, forall|k: int| 0 <= k < i ==> #[trigger] x[k] == y[k],
        decreases len - i,
    {
        let wa = word_at(a, ia + i);
        let wb = word_at(b, ib + i);
        if wa != wb {
            break;
        }
        proof {
            lemma_w8_inj(a@, ia + i, b@, ib + i);
            assert forall|k: int| 0 <= k < i + 8 implies #[trigger] x[k] == y[k] by {
                if k >= i {
                    let d = k - i;
                    assert(a@[ia + i + d] == b@[ib + i + d]);
                }
            }
        }
        i = i + 8;
    }
    while i < len
        invariant
            alen == a@.len(), blen == b@.len(),
            ia + len <= a@.len(), ib + len <= b@.len(), x == a@.subrange(ia as int, ia + len), y == b@.subrange(ib as int, ib + len),
            i <= len, forall|k: int| 0 <= k < i ==> #[trigger] x[k] == y[k],
        decreases len - i,
    {
        if a[ia + i] != b[ib + i] {
            proof { assert(x[i as int] == a@[ia + i] && y[i as int] == b@[ib + i]); }
            return false;
        }
        i = i + 1;
    }
    proof { assert(x =~= y); }
    true
}

/// Equal first `k` bytes: the order is the order of the rest.
pub proof fn lemma_lex_skip(x: Seq<u8>, y: Seq<u8>, k: int)
    requires 0 <= k <= x.len(), k <= y.len(), forall|j: int| 0 <= j < k ==> #[trigger] x[j] == y[j],
    ensures lex_cmp(x, y) == lex_cmp(x.subrange(k, x.len() as int), y.subrange(k, y.len() as int)),
    decreases k,
{
    if k > 0 {
        assert(x.len() > 0 && y.len() > 0 && x[0] == y[0]);
        let x1 = x.drop_first();
        let y1 = y.drop_first();
        assert forall|j: int| 0 <= j < k - 1 implies #[trigger] x1[j] == y1[j] by { assert(x[j + 1] == y[j + 1]); }
        lemma_lex_skip(x1, y1, k - 1);
        assert(x1.subrange(k - 1, x1.len() as int) =~= x.subrange(k, x.len() as int));
        assert(y1.subrange(k - 1, y1.len() as int) =~= y.subrange(k, y.len() as int));
    } else {
        assert(x.subrange(0, x.len() as int) =~= x);
        assert(y.subrange(0, y.len() as int) =~= y);
    }
}

/// `lex_cmp` of `a[ia..ia + la]` and `b[ib..ib + lb]`: equal words are stepped over, then bytes are compared.
pub fn range_cmp(a: &[u8], ia: usize, la: usize, b: &[u8], ib: usize, lb: usize) -> (r: i8)
    requires ia + la <= a@.len(), ib + lb <= b@.len(),
    ensures r as int == lex_cmp(a@.subrange(ia as int, ia + la), b@.subrange(ib as int, ib + lb)),
{
    let ghost x = a@.subrange(ia as int, ia + la);
    let ghost y = b@.subrange(ib as int, ib + lb);
    proof {
        assert(x.subrange(0, la as int) =~= x);
        assert(y.subrange(0, lb as int) =~= y);
    }
    let alen = a.len();
    let blen = b.len();
    let mut i: usize = 0;
    while la - i >= 8 && lb - i >= 8
        invariant
            alen == a@.len(), blen == b@.len(),
            ia + la <= a@.len(), ib + lb <= b@.len(), x == a@.subrange(ia as int, ia + la), y == b@.subrange(ib as int, ib + lb),
            i <= la, i <= lb,
            lex_cmp(x.subrange(i as int, la as int), y.subrange(i as int, lb as int)) == lex_cmp(x, y),
        decreases la - i,
    {
        let wa = word_at(a, ia + i);
        let wb = word_at(b, ib + i);
        if wa != wb {
            break;
        }
        proof {
            lemma_w8_inj(a@, ia + i, b@, ib + i);
            let xs = x.subrange(i as int, la as int);
            let ys = y.subrange(i as int, lb as int);
            assert forall|j: int| 0 <= j < 8 implies #[trigger] xs[j] == ys[j] by {
                assert(xs[j] == a@[ia + i + j] && ys[j] == b@[ib + i + j]);
            }
            lemma_lex_skip(xs, ys, 8);
            assert(xs.subrange(8, xs.len() as int) =~= x.subrange(i + 8, la as int));
            assert(ys.subrange(8, ys.len() as int) =~= y.subrange(i + 8, lb as int));
        }
        i = i + 8;
    }
    while i < la && i < lb
        invariant
            alen == a@.len(), blen == b@.len(),
            ia + la <= a@.len(), ib + lb <= b@.len(), x == a@.subrange(ia as int, ia + la), y == b@.subrange(ib as int, ib + lb),
            i <= la, i <= lb,
            lex_cmp(x.subrange(i as int, la as int), y.subrange(i as int, lb as int)) == lex_cmp(x, y),
        decreases la - i,
    {
        let ghost xs = x.subrange(i as int, la as int);
        let ghost ys = y.subrange(i as int, lb as int);
        let u = a[ia + i];
        let v = b[ib + i];
        proof {
            assert(xs[0] == u);
            assert(ys[0] == v);
        }
        if u < v {
            return -1;
        } else if u > v {
            return 1;
        }
        proof {
            assert(xs.drop_first() =~= x.subrange(i + 1, la as int));
            assert(ys.drop_first() =~= y.subrange(i + 1, lb as int));
        }
        i = i + 1;
    }
    proof {
        let xs = x.subrange(i as int, la as int);
        let ys = y.subrange(i as int, lb as int);
        assert(xs.len() == la - i && ys.len() == lb - i);
    }
    if i < la { 1 } else if i < lb { -1 } else { 0 }
}

} // verus!
