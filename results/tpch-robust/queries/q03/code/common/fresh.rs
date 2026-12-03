//! Zeroed buffers (`vec![0; n]`). A task allocates the buffers it fills inside its `run`, so a buffer is allocated,
//! zeroed and first touched by the thread that fills it, never by the calling thread.
use vstd::prelude::*;

verus! {

/// `n` zeros (`usize`).
pub fn fresh_usize(n: usize) -> (v: Vec<usize>)
    ensures v@.len() == n,
{
    vec![0usize; n]
}

/// `n` zeros (`u64`).
pub fn fresh_u64(n: usize) -> (v: Vec<u64>)
    ensures v@.len() == n, forall|i: int| 0 <= i < n ==> #[trigger] v@[i] == 0u64,
{
    vec![0u64; n]
}

/// `n` zeros (`u32`).
pub fn fresh_u32(n: usize) -> (v: Vec<u32>)
    ensures v@.len() == n, forall|i: int| 0 <= i < n ==> #[trigger] v@[i] == 0u32,
{
    vec![0u32; n]
}

/// `n` zeros (`i64`).
pub fn fresh_i64(n: usize) -> (v: Vec<i64>)
    ensures v@.len() == n,
{
    vec![0i64; n]
}

/// `n` zeros (`i128`).
pub fn fresh_i128(n: usize) -> (v: Vec<i128>)
    ensures v@.len() == n,
{
    vec![0i128; n]
}

/// `n` free slots `(0, 0)` of a key map table.
pub fn fresh_slots(n: usize) -> (v: Vec<(i64, usize)>)
    ensures v@.len() == n,
{
    vec![(0i64, 0usize); n]
}

} // verus!
