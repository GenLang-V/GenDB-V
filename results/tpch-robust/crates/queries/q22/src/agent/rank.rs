//! Ranks of set bits: a bit set `fw` with prefix counts `fr` (`rank_wf`: `fr[w]` is the number of set bits in
//! words `0..w`) numbers its set bits `0..fr[nw]` in order: bit `b` of word `w` gets `fr[w]` plus the set bits of
//! the word below `b` (`lemma_rank_order`). The counts use a table of the set bits of every 16-bit value
//! (`pc_lut`, `popcnt`). The ranked slot map (`slots`) gives a key whose bit is set its bit's rank.
use vstd::prelude::*;
use vstd::arithmetic::power2::*;

verus! {

/// Set bits of `x`.
pub open spec fn pcnt(x: nat) -> nat
    decreases x,
{
    if x == 0 { 0 } else { pcnt(x / 2) + x % 2 }
}

/// Set bits of `x` below bit `b`.
pub open spec fn below(x: u64, b: int) -> nat {
    pcnt((x as nat) % pow2(b as nat))
}

/// Bit `b` of `x` is set.
pub open spec fn bit_on(x: u64, b: int) -> bool {
    ((x as nat) / pow2(b as nat)) % 2 == 1
}

/// The table of the set bits of every 16-bit value.
pub open spec fn pc_lut_ok(l: Seq<u8>) -> bool {
    &&& l.len() == 65536
    &&& forall|i: int| 0 <= i < 65536 ==> #[trigger] l[i] as nat == pcnt(i as nat)
}

/// `fr` holds the prefix counts of the set bits of `fw`, `n` in all.
pub open spec fn rank_wf(fw: Seq<u64>, fr: Seq<u32>, n: int) -> bool {
    &&& fr.len() == fw.len() + 1
    &&& fr[0] == 0
    &&& forall|w: int| 0 <= w < fw.len() ==> #[trigger] fr[w + 1] as int == fr[w] as int + pcnt(fw[w] as nat)
    &&& fr[fw.len() as int] == n
}

/// Set bits of a number below `2^k`: at most `k`.
pub proof fn lemma_pcnt_bound(x: nat, k: nat)
    requires x < pow2(k),
    ensures pcnt(x) <= k,
    decreases k,
{
    if k == 0 {
        lemma2_to64();
        assert(x == 0);
    } else {
        lemma_pow2_unfold(k);
        if x > 0 {
            lemma_pcnt_bound(x / 2, (k - 1) as nat);
        }
    }
}

/// The set bits of `a + 2^k * c` (`a < 2^k`): those of `a` and those of `c`.
pub proof fn lemma_pcnt_concat(a: nat, c: nat, k: nat)
    requires a < pow2(k),
    ensures pcnt(a + pow2(k) * c) == pcnt(a) + pcnt(c),
    decreases k,
{
    if k == 0 {
        lemma2_to64();
        assert(a == 0);
        assert(pow2(k) * c == c);
    } else {
        lemma_pow2_unfold(k);
        let p = pow2((k - 1) as nat);
        let m = p * c;
        assert(pow2(k) * c == 2 * m) by (nonlinear_arith) requires pow2(k) == 2 * p, m == p * c;
        let y = a + 2 * m;
        assert(a / 2 < p);
        lemma_pcnt_concat(a / 2, c, (k - 1) as nat);
        assert(y / 2 == a / 2 + m);
        assert(y % 2 == a % 2);
        if y == 0 {
            assert(a == 0);
            assert(m == 0);
            if c > 0 {
                assert(p * c >= p) by (nonlinear_arith) requires c > 0, p > 0;
                lemma_pow2_pos((k - 1) as nat);
            }
            assert(c == 0) by {
                lemma_pow2_pos((k - 1) as nat);
                if c > 0 {
                    assert(p * c >= p) by (nonlinear_arith) requires c > 0, p > 0;
                }
            }
        } else {
            assert(pcnt(y) == pcnt(y / 2) + y % 2);
            if a > 0 {
                assert(pcnt(a) == pcnt(a / 2) + a % 2);
            } else {
                assert(a / 2 == 0);
            }
        }
    }
}

/// The set bits below `b + 1`: those below `b` and bit `b`.
pub proof fn lemma_below_step(x: u64, b: nat)
    ensures
        pcnt((x as nat) % pow2(b + 1)) == pcnt((x as nat) % pow2(b)) + ((x as nat) / pow2(b)) % 2,
{
    let xn = x as nat;
    let p = pow2(b);
    lemma_pow2_pos(b);
    lemma_pow2_adds(b, 1);
    lemma2_to64();
    assert(pow2(b + 1) == p * 2);
    vstd::arithmetic::div_mod::lemma_mod_breakdown(xn as int, p as int, 2);
    let c = (xn / p) % 2;
    assert(xn % pow2(b + 1) == xn % p + p * c);
    assert(xn % p < p) by {
        vstd::arithmetic::div_mod::lemma_mod_pos_bound(xn as int, p as int);
    }
    lemma_pcnt_concat(xn % p, c, b);
    assert(pcnt(c) == c) by {
        if c == 1 {
            assert(pcnt(1) == pcnt(0) + 1);
        }
    }
}

/// The set bits below `j` are at most those below `k` (`j <= k`).
pub proof fn lemma_below_mono(x: u64, j: nat, k: nat)
    requires j <= k,
    ensures pcnt((x as nat) % pow2(j)) <= pcnt((x as nat) % pow2(k)),
    decreases k - j,
{
    if j < k {
        lemma_below_step(x, (k - 1) as nat);
        lemma_below_mono(x, j, (k - 1) as nat);
    }
}

/// A set bit `b` of a word lies below the word's count: `below(x, b) < pcnt(x)`.
pub proof fn lemma_below_lt(x: u64, b: int)
    requires 0 <= b < 64, bit_on(x, b),
    ensures below(x, b) + 1 <= pcnt(x as nat),
{
    lemma_below_step(x, b as nat);
    lemma_below_mono(x, (b + 1) as nat, 64);
    lemma2_to64();
    vstd::arithmetic::div_mod::lemma_small_mod(x as nat, pow2(64));
}

/// Two set bits `b1 < b2` of a word: the first has fewer set bits below it.
pub proof fn lemma_below_strict(x: u64, b1: int, b2: int)
    requires 0 <= b1 < b2 <= 64, bit_on(x, b1),
    ensures below(x, b1) < below(x, b2),
{
    lemma_below_step(x, b1 as nat);
    lemma_below_mono(x, (b1 + 1) as nat, b2 as nat);
}

/// The prefix counts do not decrease.
pub proof fn lemma_fr_mono(fw: Seq<u64>, fr: Seq<u32>, n: int, i: int, j: int)
    requires rank_wf(fw, fr, n), 0 <= i <= j <= fw.len(),
    ensures fr[i] <= fr[j],
    decreases j - i,
{
    if i < j {
        assert(fr[j - 1 + 1] as int == fr[j - 1] as int + pcnt(fw[j - 1] as nat));
        lemma_fr_mono(fw, fr, n, i, j - 1);
    }
}

/// The rank of set bit `d` (bit `d % 64` of word `d / 64`).
pub open spec fn rank_of(fw: Seq<u64>, fr: Seq<u32>, d: int) -> int {
    fr[d / 64] as int + below(fw[d / 64], d % 64) as int
}

/// Set bit `d` of the bit set.
pub open spec fn set_at(fw: Seq<u64>, d: int) -> bool {
    0 <= d && d / 64 < fw.len() && bit_on(fw[d / 64], d % 64)
}

/// Set bits have ranks below `n`, in their order.
pub proof fn lemma_rank_order(fw: Seq<u64>, fr: Seq<u32>, n: int, d1: int, d2: int)
    requires rank_wf(fw, fr, n), set_at(fw, d1),
    ensures
        0 <= rank_of(fw, fr, d1) < n,
        set_at(fw, d2) && d1 < d2 ==> rank_of(fw, fr, d1) < rank_of(fw, fr, d2),
{
    let w1 = d1 / 64;
    let b1 = d1 % 64;
    lemma_below_lt(fw[w1], b1);
    assert(fr[w1 + 1] as int == fr[w1] as int + pcnt(fw[w1] as nat));
    lemma_fr_mono(fw, fr, n, w1 + 1, fw.len() as int);
    if set_at(fw, d2) && d1 < d2 {
        let w2 = d2 / 64;
        let b2 = d2 % 64;
        if w1 == w2 {
            assert(b1 < b2);
            lemma_below_strict(fw[w1], b1, b2);
        } else {
            assert(w1 < w2);
            lemma_fr_mono(fw, fr, n, w1 + 1, w2);
        }
    }
}

/// The table of the set bits of every 16-bit value.
pub fn pc_lut() -> (r: Vec<u8>)
    ensures pc_lut_ok(r@),
{
    let mut v: Vec<u8> = Vec::with_capacity(65536);
    v.push(0u8);
    let mut i: usize = 1;
    while i < 65536
        invariant
            1 <= i <= 65536, v@.len() == i,
            forall|j: int| 0 <= j < i ==> #[trigger] v@[j] as nat == pcnt(j as nat),
        decreases 65536 - i,
    {
        let h = v[i / 2];
        proof {
            lemma2_to64();
            lemma_pcnt_bound((i / 2) as nat, 15);
            assert(pcnt(i as nat) == pcnt((i / 2) as nat) + (i as nat) % 2);
        }
        v.push(h + (i % 2) as u8);
        i = i + 1;
    }
    v
}

/// The set bits of `x`.
#[inline]
pub fn popcnt(lut: &Vec<u8>, x: u64) -> (r: u64)
    requires pc_lut_ok(lut@),
    ensures r as nat == pcnt(x as nat),
    no_unwind
{
    let x1 = x / 65536;
    let x2 = x1 / 65536;
    let x3 = x2 / 65536;
    let a = lut[(x % 65536) as usize] as u64;
    let b = lut[(x1 % 65536) as usize] as u64;
    let c = lut[(x2 % 65536) as usize] as u64;
    let d = lut[x3 as usize] as u64;
    proof {
        lemma2_to64();
        assert(x3 < 65536);
        lemma_pcnt_concat((x2 % 65536) as nat, x3 as nat, 16);
        lemma_pcnt_concat((x1 % 65536) as nat, x2 as nat, 16);
        lemma_pcnt_concat((x % 65536) as nat, x1 as nat, 16);
        assert(x2 as nat == (x2 % 65536) as nat + pow2(16) * (x3 as nat));
        assert(x1 as nat == (x1 % 65536) as nat + pow2(16) * (x2 as nat));
        assert(x as nat == (x % 65536) as nat + pow2(16) * (x1 as nat));
    }
    a + b + c + d
}

/// Bit `b` of `x` is set.
#[inline]
pub fn bit_set(x: u64, b: u64) -> (r: bool)
    requires b < 64,
    ensures r == bit_on(x, b as int),
    no_unwind
{
    let y = x >> b;
    proof {
        vstd::bits::lemma_u64_shr_is_div(x, b);
        assert(y & 1 == y % 2) by (bit_vector);
    }
    (y & 1) == 1
}

/// The bits of `x` below bit `b`.
#[inline]
pub fn low_bits(x: u64, b: u64) -> (r: u64)
    requires b < 64,
    ensures r as nat == (x as nat) % pow2(b as nat),
    no_unwind
{
    proof {
        lemma2_to64();
        lemma2_to64_rest();
        lemma_pow2_pos(b as nat);
        if b < 63 {
            lemma_pow2_strictly_increases(b as nat, 63);
        }
        assert(pow2(b as nat) <= 0x8000_0000_0000_0000);
        vstd::bits::lemma_u64_shl_is_mul(1, b);
        vstd::bits::lemma_u64_low_bits_mask_is_mod(x, b as nat);
    }
    let m = (1u64 << b) - 1;
    proof {
        assert(m as nat == vstd::bits::low_bits_mask(b as nat));
    }
    x & m
}

} // verus!
