//! The hash of a group key (returnflag bytes, linestatus bytes) and the bucket of a hash.
//!
//! `key_hash` is 64-bit FNV-1a over the returnflag bytes, a separator byte 0xff (never part of UTF-8 text), and the
//! linestatus bytes; `hash_key` computes it from the two byte ranges of a key. A bucket is the folded hash under
//! a mask (`bucket_of`), so a table of `mask + 1` buckets holds every key in bucket `bucket_of(hash, mask)`.
//! Only equal keys need equal hashes: collisions cost a byte comparison, never a wrong group.
use vstd::prelude::*;
use crate::link::query::*;
use crate::agent::columns::*;

verus! {

pub const FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
pub const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;

/// One FNV-1a step.
#[verifier::opaque]
pub open spec fn hstep(h: u64, b: u8) -> u64 {
    (h ^ (b as u64)).wrapping_mul(FNV_PRIME)
}

/// FNV-1a over the bytes `s`, starting from `h`.
#[verifier::opaque]
pub open spec fn hfold(h: u64, s: Seq<u8>) -> u64
    decreases s.len(),
{
    if s.len() == 0 { h } else { hstep(hfold(h, s.drop_last()), s.last()) }
}

/// The hash of a key (returnflag bytes `rf`, linestatus bytes `ls`).
#[verifier::opaque]
pub open spec fn key_hash(rf: Seq<u8>, ls: Seq<u8>) -> u64 {
    hfold(hstep(hfold(FNV_OFFSET, rf), 0xff), ls)
}

/// The hash of row `r`'s key.
pub open spec fn row_hash(c: Cols, r: int) -> u64 {
    key_hash(text_at(rf_view(c), r), text_at(ls_view(c), r))
}

/// The bucket of hash `h` among `mask + 1` buckets.
#[verifier::opaque]
pub open spec fn bucket_of(h: u64, mask: u64) -> u64 {
    (h ^ (h >> 32u64)) & mask
}

/// FNV-1a over `bytes[lo..hi)`, starting from `h`.
#[inline(always)]
pub fn hash_bytes(h: u64, bytes: &[u8], lo: usize, hi: usize) -> (r: u64)
    requires lo <= hi <= bytes@.len(),
    ensures r == hfold(h, bytes@.subrange(lo as int, hi as int)),
    no_unwind
{
    let mut x = h;
    let mut k = lo;
    proof {
        reveal(hfold);
        assert(bytes@.subrange(lo as int, lo as int) =~= Seq::<u8>::empty());
    }
    while k < hi
        invariant
            lo <= k <= hi <= bytes@.len(),
            x == hfold(h, bytes@.subrange(lo as int, k as int)),
        decreases hi - k,
    {
        proof {
            reveal(hfold);
            reveal(hstep);
            let s = bytes@.subrange(lo as int, k + 1);
            assert(s.drop_last() =~= bytes@.subrange(lo as int, k as int));
            assert(s.last() == bytes@[k as int]);
        }
        x = (x ^ (bytes[k] as u64)).wrapping_mul(FNV_PRIME);
        k = k + 1;
    }
    x
}

/// The hash of the key `(x[x0..x1), y[y0..y1))`.
#[inline(always)]
pub fn hash_key(x: &[u8], x0: usize, x1: usize, y: &[u8], y0: usize, y1: usize) -> (r: u64)
    requires x0 <= x1 <= x@.len(), y0 <= y1 <= y@.len(),
    ensures r == key_hash(x@.subrange(x0 as int, x1 as int), y@.subrange(y0 as int, y1 as int)),
    no_unwind
{
    let h = hash_bytes(FNV_OFFSET, x, x0, x1);
    let h = (h ^ 0xffu64).wrapping_mul(FNV_PRIME);
    proof {
        reveal(key_hash);
        reveal(hstep);
    }
    hash_bytes(h, y, y0, y1)
}

/// The partition of hash `h` among `np` partitions (high bits, independent of the bucket's low bits).
#[verifier::opaque]
pub open spec fn part_of(h: u64, np: u64) -> u64 {
    (h >> 40u64) % np
}

/// The partition of `h` (exec).
#[inline(always)]
pub fn part(h: u64, np: u64) -> (p: u64)
    requires np >= 1,
    ensures p == part_of(h, np), p < np,
    no_unwind
{
    proof {
        reveal(part_of);
    }
    (h >> 40u64) % np
}

/// A partition is below the partition count.
pub proof fn lemma_part_lt(h: u64, np: u64)
    requires np >= 1,
    ensures part_of(h, np) < np,
{
    reveal(part_of);
}

/// The bucket of `h` (exec), below `mask + 1`.
#[inline(always)]
pub fn bucket(h: u64, mask: u64) -> (b: u64)
    ensures b == bucket_of(h, mask), b <= mask,
    no_unwind
{
    let b = (h ^ (h >> 32u64)) & mask;
    proof {
        reveal(bucket_of);
        let x = h ^ (h >> 32u64);
        assert(x & mask <= mask) by (bit_vector);
    }
    b
}

/// Rows with the same key have the same hash.
pub proof fn lemma_same_key_hash(c: Cols, r1: int, r2: int)
    requires key_of(c, r1) == key_of(c, r2),
    ensures row_hash(c, r1) == row_hash(c, r2),
{
    lemma_crow(c, r1);
    lemma_crow(c, r2);
    assert(key_of(c, r1)[0] == key_of(c, r2)[0]);
    assert(key_of(c, r1)[1] == key_of(c, r2)[1]);
}

} // verus!
