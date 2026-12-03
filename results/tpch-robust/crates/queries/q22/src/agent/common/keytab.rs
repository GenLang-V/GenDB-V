//! A static hash table of `i64` keys in one part: `2^ls` slots with linear probing (an occupancy bit per slot) and a
//! one-hash filter of `2^lf` bits. A key's 64-bit hash `khash`, without the part bits (`g`), picks its first slot
//! (the top `ls` bits) and its filter bit (the top `lf` bits). `find_in` is the slot of a key: none when its filter
//! bit is clear, else the first slot holding it on its probe path before a free slot (at most `2^ls` steps). It is a
//! function of the table, and a slot it finds holds the key (`lemma_find_in`). The build inserts each key on its
//! probe path and sets its filter bit; a lookup never needs the build to be complete to be sound.
use vstd::prelude::*;
use crate::agent::common::bitset::*;

verus! {

/// Multiplier of the hash (an odd constant: multiplication by it is a bijection of 64-bit words).
pub const HASH_MUL: u64 = 0x9E37_79B9_7F4A_7C15;

/// The 64-bit hash of a key.
pub open spec fn khash(k: i64) -> u64 {
    ((k as u64) as nat * HASH_MUL as nat % 0x1_0000_0000_0000_0000nat) as u64
}

/// The hash of a key.
pub fn hash_key(k: i64) -> (h: u64)
    ensures h == khash(k),
    no_unwind
{
    (k as u64).wrapping_mul(HASH_MUL)
}

/// One part of the table.
pub struct KeyPart {
    /// The slots' keys (`2^ls`).
    pub keys: Vec<i64>,
    /// Occupancy bits of the slots (`2^ls / 64 + 1` words).
    pub occ: Vec<u64>,
    /// Filter bits (`2^lf` bits).
    pub filt: Vec<u64>,
    /// Log2 of the slot count, `1..=30`.
    pub ls: u64,
    /// Log2 of the filter bits, `6..=36`.
    pub lf: u64,
}

/// The first slot of the in-part hash `g`.
pub open spec fn start_of(g: u64, ls: u64) -> int { (g >> ((64 - ls) as u64)) as int }

/// The filter bit of the in-part hash `g`.
pub open spec fn fbit_of(g: u64, lf: u64) -> int { (g >> ((64 - lf) as u64)) as int }

/// `2^e`.
pub open spec fn pow2n(e: u64) -> int { vstd::arithmetic::power2::pow2(e as nat) as int }

/// The part is well formed.
pub open spec fn part_wf(t: KeyPart) -> bool {
    &&& 1 <= t.ls <= 30 && 6 <= t.lf <= 36
    &&& t.keys@.len() == pow2n(t.ls)
    &&& t.occ@.len() == pow2n(t.ls) / 64 + 1
    &&& t.filt@.len() * 64 == pow2n(t.lf)
}

/// The next slot of a probe path (wrapping at `n` slots).
pub open spec fn next_slot(j: int, n: int) -> int { if j + 1 == n { 0 } else { j + 1 } }

/// The slot of `k` on the probe path from slot `j`, within `fuel` steps.
pub open spec fn probe_from(t: KeyPart, j: int, k: i64, fuel: nat) -> Option<int>
    decreases fuel,
{
    if fuel == 0 || !bit_at(t.occ@, j) {
        None
    } else if t.keys@[j] == k {
        Some(j)
    } else {
        probe_from(t, next_slot(j, t.keys@.len() as int), k, (fuel - 1) as nat)
    }
}

/// The slot of `k` (with in-part hash `g`) in the part.
pub open spec fn find_in(t: KeyPart, g: u64, k: i64) -> Option<int> {
    if !bit_at(t.filt@, fbit_of(g, t.lf)) {
        None
    } else {
        probe_from(t, start_of(g, t.ls), k, t.keys@.len() as nat)
    }
}

/// A slot found on a probe path holds the key.
pub proof fn lemma_probe_from(t: KeyPart, j: int, k: i64, fuel: nat)
    requires 0 <= j < t.keys@.len(),
    ensures probe_from(t, j, k, fuel) matches Some(x) ==> 0 <= x < t.keys@.len() && t.keys@[x] == k,
    decreases fuel,
{
    if fuel > 0 && bit_at(t.occ@, j) && t.keys@[j] != k {
        lemma_probe_from(t, next_slot(j, t.keys@.len() as int), k, (fuel - 1) as nat);
    }
}

/// A found slot lies in the part and holds the key.
pub proof fn lemma_find_in(t: KeyPart, g: u64, k: i64)
    requires part_wf(t),
    ensures find_in(t, g, k) matches Some(j) ==> 0 <= j < t.keys@.len() && t.keys@[j] == k,
{
    lemma_shr_bound(g, t.ls);
    lemma_probe_from(t, start_of(g, t.ls), k, t.keys@.len() as nat);
}

/// The bucket and the filter bit are in range.
pub proof fn lemma_shift_ranges(g: u64, ls: u64, lf: u64)
    requires 1 <= ls <= 63, 6 <= lf <= 63,
    ensures 0 <= start_of(g, ls) < pow2n(ls), 0 <= fbit_of(g, lf) < pow2n(lf),
{
    lemma_shr_bound(g, ls);
    lemma_shr_bound(g, lf);
}

/// `g >> (64 - e) < 2^e`.
pub proof fn lemma_shr_bound(g: u64, e: u64)
    requires 1 <= e <= 63,
    ensures ((g >> ((64 - e) as u64)) as int) < pow2n(e),
{
    let s = (64 - e) as u64;
    vstd::bits::lemma_u64_shr_is_div(g, s);
    vstd::arithmetic::power2::lemma_pow2_adds(e as nat, s as nat);
    vstd::arithmetic::power2::lemma2_to64_rest();
    vstd::arithmetic::power2::lemma_pow2_pos(s as nat);
    assert(vstd::arithmetic::power2::pow2(64) == 0x1_0000_0000_0000_0000nat) by {
        vstd::arithmetic::power2::lemma2_to64_rest();
    }
    let p = vstd::arithmetic::power2::pow2(s as nat) as int;
    let q = vstd::arithmetic::power2::pow2(e as nat) as int;
    assert(e as nat + s as nat == 64);
    assert(q * p == 0x1_0000_0000_0000_0000int);
    assert(p * q == 0x1_0000_0000_0000_0000int) by (nonlinear_arith) requires q * p == 0x1_0000_0000_0000_0000int;
    assert((g as int) / p < q) by (nonlinear_arith) requires 0 <= g < p * q, p > 0;
}

/// A filter bit below `64 * words` lies in the filter.
pub proof fn lemma_in_filter(f: int, words: int)
    requires 0 <= f < 64 * words,
    ensures f / 64 < words,
{
    assert(f / 64 < words) by (nonlinear_arith) requires 0 <= f < 64 * words;
}

/// Whether the filter bit of `g` is set.
#[verifier::spinoff_prover]
pub fn filter_has(t: &KeyPart, g: u64) -> (r: bool)
    requires part_wf(*t),
    ensures r == bit_at(t.filt@, fbit_of(g, t.lf)),
    no_unwind
{
    proof {
        lemma_shr_bound(g, t.lf);
        lemma_in_filter(fbit_of(g, t.lf), t.filt@.len() as int);
    }
    test_bit(&t.filt, g >> (64 - t.lf))
}

/// Every position below `n` lies in a bit set of `n / 64 + 1` words.
pub proof fn lemma_bits_below(words: Seq<u64>, n: int)
    requires words.len() == n / 64 + 1, n >= 0,
    ensures forall|j: int| 0 <= j < n ==> in_bits(words, j),
{
    assert forall|j: int| 0 <= j < n implies in_bits(words, j) by {
        vstd::arithmetic::div_mod::lemma_div_is_ordered(j, n, 64);
    }
}

/// Every slot has its occupancy bit.
pub proof fn lemma_occ_bits(t: KeyPart)
    requires part_wf(t),
    ensures forall|j: int| 0 <= j < t.keys@.len() ==> in_bits(t.occ@, j),
{
    lemma_bits_below(t.occ@, pow2n(t.ls));
}

/// The slot of `k` on the probe path from slot `j0`.
#[verifier::spinoff_prover]
fn probe(t: &KeyPart, j0: usize, k: i64) -> (r: Option<usize>)
    requires part_wf(*t), j0 < t.keys@.len(),
    ensures
        r matches Some(j) ==> probe_from(*t, j0 as int, k, t.keys@.len() as nat) == Some(j as int),
        r is None ==> probe_from(*t, j0 as int, k, t.keys@.len() as nat) is None,
    no_unwind
{
    let n = t.keys.len();
    proof { lemma_occ_bits(*t); }
    let mut j = j0;
    let mut fuel = n;
    while fuel > 0
        invariant
            part_wf(*t), n == t.keys@.len(), j < n, fuel <= n,
            forall|x: int| 0 <= x < t.keys@.len() ==> in_bits(t.occ@, x),
            probe_from(*t, j0 as int, k, n as nat) == probe_from(*t, j as int, k, fuel as nat),
        decreases fuel,
    {
        if !test_bit(&t.occ, j as u64) {
            return None;
        }
        if t.keys[j] == k {
            return Some(j);
        }
        j = if j + 1 == n { 0 } else { j + 1 };
        fuel = fuel - 1;
    }
    None
}

/// The slot of `k` in the part.
#[verifier::spinoff_prover]
pub fn part_find(t: &KeyPart, g: u64, k: i64) -> (r: Option<usize>)
    requires part_wf(*t),
    ensures
        r matches Some(j) ==> find_in(*t, g, k) == Some(j as int),
        r is None ==> find_in(*t, g, k) is None,
    no_unwind
{
    if !filter_has(t, g) {
        return None;
    }
    proof { lemma_shr_bound(g, t.ls); }
    let n = t.keys.len();
    let j0 = g >> (64 - t.ls);
    proof { assert(j0 as int == start_of(g, t.ls)); assert((j0 as int) < n as int); }
    probe(t, j0 as usize, k)
}

/// Smallest `e` in `lo..=hi` with `2^e >= n` (or `hi`), and `2^e`.
pub fn pow2_ceil(n: u64, lo: u64, hi: u64) -> (r: (u64, usize))
    requires lo <= hi <= 30,
    ensures lo <= r.0 <= hi, r.1 as int == pow2n(r.0), r.1 as int >= n || r.0 == hi,
{
    let mut e: u64 = 0;
    let mut v: usize = 1;
    proof { vstd::arithmetic::power2::lemma2_to64(); }
    while e < lo || (e < hi && (v as u64) < n)
        invariant
            lo <= hi, e <= hi, hi <= 30, v as int == pow2n(e),
            v < 0x8000_0000,
        decreases hi - e,
    {
        proof {
            vstd::arithmetic::power2::lemma_pow2_unfold((e + 1) as nat);
            vstd::arithmetic::power2::lemma_pow2_strictly_increases((e + 1) as nat, 31);
            vstd::arithmetic::power2::lemma2_to64();
        }
        v = v * 2;
        e = e + 1;
    }
    (e, v)
}

/// `2^e` for `e <= 30`.
pub fn pow2_exec(e: u64) -> (v: usize)
    requires e <= 30,
    ensures v as int == pow2n(e),
{
    let r = pow2_ceil(0, e, e);
    r.1
}

/// Builds a part from the keys of `lists[t][p]` for every `t`: `g` of a key is `khash(key) << lp`. The slots are at
/// least twice the keys (load at most one half).
#[verifier::spinoff_prover]
pub fn build_part(lists: &Vec<Vec<Vec<i64>>>, p: usize, lp: u64, bits_per_key: u64) -> (t: KeyPart)
    requires
        lp < 64, 1 <= bits_per_key <= 64,
        forall|i: int| 0 <= i < lists@.len() ==> p < (#[trigger] lists@[i])@.len(),
    ensures part_wf(t),
{
    // the key count (saturating)
    let mut n: u64 = 0;
    let mut i: usize = 0;
    while i < lists.len()
        invariant
            i <= lists@.len(), n <= 0x1_0000_0000_0000,
            forall|i2: int| 0 <= i2 < lists@.len() ==> p < (#[trigger] lists@[i2])@.len(),
        decreases lists@.len() - i,
    {
        let l = lists[i][p].len() as u64;
        n = if l < 0x1_0000_0000_0000 - n { n + l } else { 0x1_0000_0000_0000 };
        i = i + 1;
    }
    let (ls, ns) = pow2_ceil(2 * n, 1, 30);
    proof { assert(n * bits_per_key <= 0x1_0000_0000_0000 * 64) by (nonlinear_arith) requires n <= 0x1_0000_0000_0000, bits_per_key <= 64; }
    let (lfw, nfw) = pow2_ceil(n * bits_per_key / 64, 0, 30);
    let lf = lfw + 6;
    proof {
        vstd::arithmetic::power2::lemma_pow2_adds(lfw as nat, 6);
        vstd::arithmetic::power2::lemma2_to64();
        assert(pow2n(lf) == nfw * 64);
    }
    let mut keys: Vec<i64> = vec![0i64; ns];
    let mut occ: Vec<u64> = vec![0u64; ns / 64 + 1];
    let mut filt: Vec<u64> = vec![0u64; nfw];
    proof { lemma_bits_below(occ@, ns as int); }
    let mut i: usize = 0;
    while i < lists.len()
        invariant
            i <= lists@.len(), keys@.len() == ns, occ@.len() == ns / 64 + 1, filt@.len() == nfw,
            ns as int == pow2n(ls), 1 <= ls <= 30, 6 <= lf <= 36, pow2n(lf) == nfw * 64, lp < 64,
            forall|j: int| 0 <= j < ns ==> in_bits(occ@, j),
            forall|i2: int| 0 <= i2 < lists@.len() ==> p < (#[trigger] lists@[i2])@.len(),
        decreases lists@.len() - i,
    {
        let l = &lists[i][p];
        let mut x: usize = 0;
        while x < l.len()
            invariant
                x <= l@.len(), keys@.len() == ns, occ@.len() == ns / 64 + 1, filt@.len() == nfw,
                ns as int == pow2n(ls), 1 <= ls <= 30, 6 <= lf <= 36, pow2n(lf) == nfw * 64, lp < 64,
                forall|j: int| 0 <= j < ns ==> in_bits(occ@, j),
            decreases l@.len() - x,
        {
            let k = l[x];
            let g = hash_key(k) << lp;
            proof { lemma_shift_ranges(g, ls, lf); }
            let f = g >> (64 - lf);
            proof { lemma_in_filter(f as int, nfw as int); }
            test_set(&mut filt, f);
            // the first free slot (or the key's slot) on its probe path
            let mut j = (g >> (64 - ls)) as usize;
            let mut fuel = ns;
            while fuel > 0
                invariant
                    j < ns, keys@.len() == ns, occ@.len() == ns / 64 + 1,
                    forall|j2: int| 0 <= j2 < ns ==> in_bits(occ@, j2),
                decreases fuel,
            {
                if !test_bit(&occ, j as u64) {
                    let ghost before = occ@;
                    test_set(&mut occ, j as u64);
                    proof {
                        assert forall|j2: int| 0 <= j2 < ns implies in_bits(occ@, j2) by { assert(in_bits(before, j2)); }
                    }
                    keys.set(j, k);
                    break;
                }
                if keys[j] == k {
                    break;
                }
                j = if j + 1 == ns { 0 } else { j + 1 };
                fuel = fuel - 1;
            }
            x = x + 1;
        }
        i = i + 1;
    }
    KeyPart { keys, occ, filt, ls, lf }
}

} // verus!
