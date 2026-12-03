//! Zeroed buffers, and when a buffer is allocated as a fresh mapping: glibc maps an allocation of at least its
//! largest dynamic mmap threshold (32 MiB) afresh, so its zeros are the kernel's untouched pages, faulted in by the
//! worker task that first writes them, and the calling thread clears nothing. Each threshold below is the one its
//! users were measured with: `FRESH_BYTES` is the threshold itself, the others add a margin.
use vstd::prelude::*;

verus! {

/// Bytes from which glibc always maps an allocation afresh (its largest dynamic mmap threshold): such a zeroed
/// buffer costs the calling thread no memset, its pages fault in (zeroed by the kernel) on the worker that first
/// writes them. A large per-task buffer is allocated at least that big, then cut to its length (the capacity stays).
pub const FRESH_BYTES: usize = 0x200_0000;

/// Smallest buffer (entries) allocated afresh.
pub const FRESH_MIN_ENTRIES: usize = 0x4000;

/// A buffer of `len` entries (contents unspecified), freshly mapped when large.
pub fn zv_u32(len: usize) -> (v: Vec<u32>)
    ensures v@.len() == len,
{
    let full = if len >= FRESH_MIN_ENTRIES && len < FRESH_BYTES / 4 { FRESH_BYTES / 4 } else { len };
    let mut v = vec![0u32; full];
    v.truncate(len);
    v
}

/// A buffer of `len` entries (contents unspecified), freshly mapped when large.
pub fn zv_u64(len: usize) -> (v: Vec<u64>)
    ensures v@.len() == len,
{
    let full = if len >= FRESH_MIN_ENTRIES && len < FRESH_BYTES / 8 { FRESH_BYTES / 8 } else { len };
    let mut v = vec![0u64; full];
    v.truncate(len);
    v
}

/// A buffer of `len` entries (contents unspecified), freshly mapped when large.
pub fn zv_i64(len: usize) -> (v: Vec<i64>)
    ensures v@.len() == len,
{
    let full = if len >= FRESH_MIN_ENTRIES && len < FRESH_BYTES / 8 { FRESH_BYTES / 8 } else { len };
    let mut v = vec![0i64; full];
    v.truncate(len);
    v
}

/// A buffer of `len` entries (contents unspecified), freshly mapped when large.
pub fn zv_i128(len: usize) -> (v: Vec<i128>)
    ensures v@.len() == len,
{
    let full = if len >= FRESH_MIN_ENTRIES && len < FRESH_BYTES / 16 { FRESH_BYTES / 16 } else { len };
    let mut v = vec![0i128; full];
    v.truncate(len);
    v
}

pub open spec fn zeros_i64(v: Seq<i64>) -> bool {
    forall|i: int| 0 <= i < v.len() ==> #[trigger] v[i] == 0
}

pub open spec fn zeros_i128(v: Seq<i128>) -> bool {
    forall|i: int| 0 <= i < v.len() ==> #[trigger] v[i] == 0
}

pub fn zero_i64(n: usize) -> (v: Vec<i64>)
    ensures v@.len() == n, zeros_i64(v@),
{
    let v: Vec<i64> = vec![0i64; n];
    proof {
        assert forall|i: int| 0 <= i < v@.len() implies #[trigger] v@[i] == 0 by {
            assert(vstd::pervasive::cloned::<i64>(0i64, v@[i]));
        }
    }
    v
}

pub fn zero_i128(n: usize) -> (v: Vec<i128>)
    ensures v@.len() == n, zeros_i128(v@),
{
    let v: Vec<i128> = vec![0i128; n];
    proof {
        assert forall|i: int| 0 <= i < v@.len() implies #[trigger] v@[i] == 0 by {
            assert(vstd::pervasive::cloned::<i128>(0i128, v@[i]));
        }
    }
    v
}

pub fn zero_usize(n: usize) -> (v: Vec<usize>)
    ensures v@.len() == n,
{
    vec![0usize; n]
}

pub fn zero_u32(n: usize) -> (v: Vec<u32>)
    ensures v@.len() == n,
{
    vec![0u32; n]
}

/// Bytes of a zeroed buffer at which the C allocator always takes a fresh mapping for it (above its largest dynamic
/// threshold): its zeros are the kernel's untouched pages, faulted in by whichever thread first writes them.
pub const FRESH_DENSE_BYTES: usize = 0x210_0000;

/// Bytes from which a long-lived task buffer is worth a fresh mapping (smaller ones keep their exact size).
pub const FRESH_DENSE_MIN_BYTES: usize = 0x4_0000;

/// Elements of `sz` bytes to allocate for `n` zeros of a fresh buffer: `n`, or for a mid-size buffer the count
/// filling `FRESH_DENSE_BYTES` (the buffer is then truncated to `n`; untouched pages never take memory).
pub fn fresh_len(n: usize, sz: usize) -> (m: usize)
    requires 1 <= sz <= 16,
    ensures m >= n,
{
    let lo = FRESH_DENSE_MIN_BYTES / sz;
    let hi = FRESH_DENSE_BYTES / sz;
    if n >= lo && n < hi { hi } else { n }
}

/// `n` zeros in fresh pages (`zero_i64` for a buffer the worker tasks fill: the calling thread writes no zeros; a
/// mid-size heap block would be cleared by the calling thread).
pub fn zero_i64_fresh(n: usize) -> (v: Vec<i64>)
    ensures v@.len() == n, zeros_i64(v@),
{
    let mut v: Vec<i64> = vec![0i64; fresh_len(n, 8)];
    v.truncate(n);
    proof {
        assert forall|i: int| 0 <= i < v@.len() implies #[trigger] v@[i] == 0 by {
            assert(vstd::pervasive::cloned::<i64>(0i64, v@[i]));
        }
    }
    v
}

/// `n` zeros in fresh pages (`zero_i128` for a buffer the worker tasks fill).
pub fn zero_i128_fresh(n: usize) -> (v: Vec<i128>)
    ensures v@.len() == n, zeros_i128(v@),
{
    let mut v: Vec<i128> = vec![0i128; fresh_len(n, 16)];
    v.truncate(n);
    proof {
        assert forall|i: int| 0 <= i < v@.len() implies #[trigger] v@[i] == 0 by {
            assert(vstd::pervasive::cloned::<i128>(0i128, v@[i]));
        }
    }
    v
}

/// `n` zero indices in fresh pages (`zero_usize` for a buffer the worker tasks fill).
pub fn zero_usize_fresh(n: usize) -> (v: Vec<usize>)
    ensures v@.len() == n,
{
    let mut v: Vec<usize> = vec![0usize; fresh_len(n, 8)];
    v.truncate(n);
    v
}

/// `n` zero ids in fresh pages (`zero_u32` for a buffer the worker tasks fill).
pub fn zero_u32_fresh(n: usize) -> (v: Vec<u32>)
    ensures v@.len() == n,
{
    let mut v: Vec<u32> = vec![0u32; fresh_len(n, 4)];
    v.truncate(n);
    v
}

/// `n` zero words in one zeroed allocation.
pub fn zeros_u64(n: usize) -> (v: Vec<u64>)
    ensures v@ == Seq::new(n as nat, |_i: int| 0u64),
{
    let v: Vec<u64> = vec![0u64; n];
    proof {
        assert forall|i: int| 0 <= i < n implies v@[i] == 0u64 by {
            assert(vstd::pervasive::cloned::<u64>(0u64, v@[i]));
        }
        assert(v@ =~= Seq::new(n as nat, |_i: int| 0u64));
    }
    v
}

/// Bytes from which an allocation is mapped fresh by the allocator (zero pages, touched first by the task that
/// fills them) instead of being taken from (and cleared on) the calling thread's heap.
pub const FRESH_ROW_INDEX_BYTES: usize = 0x2400000;

/// Smallest buffer of one task (entries over all slots): large enough to be mapped fresh by the allocator.
pub const FRESH_TUPLE_LIST_ENTRIES: usize = 0x0090_0000;

} // verus!
