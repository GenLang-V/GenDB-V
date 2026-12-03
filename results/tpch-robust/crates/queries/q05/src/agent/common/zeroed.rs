//! Zero-filled buffers of exactly `n` elements (`vec![0; n]`). A task calls them inside its `run`, so a task's
//! buffers are allocated and zeroed on the pool thread that fills them.
use vstd::prelude::*;

verus! {

pub fn zeroed_i64(n: usize) -> (v: Vec<i64>)
    ensures v@.len() >= n, forall|i: int| 0 <= i < v@.len() ==> v@[i] == 0,
{
    vec![0i64; n]
}

pub fn zeroed_u64(n: usize) -> (v: Vec<u64>)
    ensures v@.len() >= n, forall|i: int| 0 <= i < v@.len() ==> v@[i] == 0,
{
    vec![0u64; n]
}

pub fn zeroed_u32(n: usize) -> (v: Vec<u32>)
    ensures v@.len() >= n, forall|i: int| 0 <= i < v@.len() ==> v@[i] == 0,
{
    vec![0u32; n]
}

pub fn zeroed_u8(n: usize) -> (v: Vec<u8>)
    ensures v@.len() >= n, forall|i: int| 0 <= i < v@.len() ==> v@[i] == 0,
{
    vec![0u8; n]
}

pub fn zeroed_usize(n: usize) -> (v: Vec<usize>)
    ensures v@.len() >= n, forall|i: int| 0 <= i < v@.len() ==> v@[i] == 0,
{
    vec![0usize; n]
}

} // verus!
