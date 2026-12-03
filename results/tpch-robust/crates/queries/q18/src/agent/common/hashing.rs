//! Hashing of `i64` keys onto `0..n`: a multiplicative hash (`k * c mod 2^64`), whose high 32 bits are mapped onto
//! `0..n` by multiply-shift (`fold(k, c, n) = (hi32(k * c) * n) >> 32`, for `1 <= n <= 2^32`). The proofs use only
//! that the result is a function of the key and lies in `0..n`.
//!
//! No fixed multiplier is safe for every key set: the keys `j * c^-1 mod 2^64` all share the top bits under `c`.
//! So every user can change hash: the partition hashes (`part_mul`, `sub_mul`) are chosen by the partition count
//! (callers retry with another count when the counts come out skewed), and a key directory picks its multiplier
//! itself (`common::keydir`). General: no query, table or column is named.
use vstd::prelude::*;

verus! {

/// Multiplier of the partition hash over a multiple of 4 partitions (2^64 / golden ratio, odd).
pub const PART_MUL: u64 = 0x9E37_79B9_7F4A_7C15;

/// Multiplier of the first bucket hash of a key directory (another odd constant, so that buckets and partitions
/// are independent).
pub const BUCKET_MUL: u64 = 0xD6E8_FEB8_6659_FD93;

/// The largest range of `fold`.
pub const FOLD_MAX: u64 = 0x1_0000_0000;

/// `k` hashed with multiplier `c` onto `0..n` (opaque: the proofs use only `lemma_fold_range` and that it is a
/// function of its arguments).
#[verifier::opaque]
pub open spec fn fold(k: i64, c: u64, n: u64) -> int {
    (((k as u64).wrapping_mul(c) / 0x1_0000_0000) as int * n as int) / 0x1_0000_0000
}

/// `fold` lies in `0..n`.
pub proof fn lemma_fold_range(k: i64, c: u64, n: u64)
    requires 1 <= n <= FOLD_MAX,
    ensures 0 <= fold(k, c, n) < n,
{
    reveal(fold);
    let x = (k as u64).wrapping_mul(c) / 0x1_0000_0000;
    assert(x < 0x1_0000_0000);
    assert((x as int * n as int) / 0x1_0000_0000 < n) by (nonlinear_arith) requires 0 <= x < 0x1_0000_0000, n >= 1;
    assert((x as int * n as int) / 0x1_0000_0000 >= 0) by (nonlinear_arith) requires 0 <= x, n >= 1;
}

/// `fold(k, c, n)`, computed.
#[inline(always)]
pub fn fold_exec(k: i64, c: u64, n: u64) -> (r: usize)
    requires 1 <= n <= FOLD_MAX,
    ensures r as int == fold(k, c, n), r < n,
    no_unwind
{
    let h = (k as u64).wrapping_mul(c);
    let x = h / 0x1_0000_0000;
    assert(x < 0x1_0000_0000);
    assert(x * n < 0x1_0000_0000 * 0x1_0000_0000) by (nonlinear_arith) requires x < 0x1_0000_0000, n <= 0x1_0000_0000;
    let y = (x * n) / 0x1_0000_0000;
    assert(y < n) by (nonlinear_arith) requires y == (x * n) / 0x1_0000_0000, x < 0x1_0000_0000, n >= 1;
    proof { reveal(fold); }
    y as usize
}

/// Multiplier of the partition hash over `n` partitions: one of four odd constants, chosen by `n mod 4`, so that a
/// caller can partition again under another hash by changing the partition count by one (see `general_stage`).
pub open spec fn part_mul(n: u64) -> u64 {
    let r = n % 4;
    if r == 0 { PART_MUL } else if r == 1 { 0xE703_7ED1_A0B4_28DB } else if r == 2 { 0x8EBC_6AF0_9C88_C6E3 } else { 0x5899_65CC_7537_4CC3 }
}

/// Partition of `k` among `n` partitions.
pub open spec fn part_of(k: i64, n: u64) -> int { fold(k, part_mul(n), n) }

/// `part_of` lies in `0..n`.
pub proof fn lemma_part_range(k: i64, n: u64)
    requires 1 <= n <= FOLD_MAX,
    ensures 0 <= part_of(k, n) < n,
{
    lemma_fold_range(k, part_mul(n), n);
}

/// `part_of(k, n)`, computed.
#[inline(always)]
pub fn part_exec(k: i64, n: u64) -> (r: usize)
    requires 1 <= n <= FOLD_MAX,
    ensures r as int == part_of(k, n), r < n,
    no_unwind
{
    let r = n % 4;
    let m = if r == 0 { PART_MUL } else if r == 1 { 0xE703_7ED1_A0B4_28DB } else if r == 2 { 0x8EBC_6AF0_9C88_C6E3 } else { 0x5899_65CC_7537_4CC3 };
    fold_exec(k, m, n)
}

/// Multiplier of the partition-in-group hash over `n` partitions: one of four odd constants (unrelated to those of
/// `part_mul`), chosen by `n mod 4`, so that a caller can partition again under another hash by changing `n` by one.
pub open spec fn sub_mul(n: u64) -> u64 {
    let r = n % 4;
    if r == 0 { 0xA24B_AED4_963E_E407 } else if r == 1 { 0xD1B5_4A32_D192_ED03 } else if r == 2 { 0xAEF1_7502_108E_F2D9 } else { 0xF135_7AEA_2E62_A9C5 }
}

/// Partition-in-group of `k` among `n`.
pub open spec fn sub_part_of(k: i64, n: u64) -> int { fold(k, sub_mul(n), n) }

/// `sub_part_of` lies in `0..n`.
pub proof fn lemma_sub_range(k: i64, n: u64)
    requires 1 <= n <= FOLD_MAX,
    ensures 0 <= sub_part_of(k, n) < n,
{
    lemma_fold_range(k, sub_mul(n), n);
}

/// `sub_part_of(k, n)`, computed.
#[inline(always)]
pub fn sub_exec(k: i64, n: u64) -> (r: usize)
    requires 1 <= n <= FOLD_MAX,
    ensures r as int == sub_part_of(k, n), r < n,
    no_unwind
{
    let r = n % 4;
    let m = if r == 0 { 0xA24B_AED4_963E_E407 } else if r == 1 { 0xD1B5_4A32_D192_ED03 } else if r == 2 { 0xAEF1_7502_108E_F2D9 } else { 0xF135_7AEA_2E62_A9C5 };
    fold_exec(k, m, n)
}

/// Most buckets of a directory (a count every `usize` holds).
pub const BUCKETS_MAX: u64 = 0x8000_0000;

/// Bucket count for `n` entries: the smallest power of two at least `2 n` (at least 16), at most `BUCKETS_MAX`.
pub fn bucket_count(n: usize) -> (nb: u64)
    ensures 16 <= nb <= BUCKETS_MAX,
{
    let mut nb: u64 = 16;
    while nb <= BUCKETS_MAX / 2 && (nb / 2) < n as u64
        invariant 16 <= nb <= BUCKETS_MAX,
        decreases BUCKETS_MAX - nb,
    {
        nb = nb * 2;
    }
    nb
}

} // verus!
