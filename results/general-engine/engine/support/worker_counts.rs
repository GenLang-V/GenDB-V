//! How many workers a parallel pass runs on.
use vstd::prelude::*;

verus! {

/// Workers above which a small tuple list is grouped on fewer of them.
pub const HW_CAP: usize = 32;

/// Tuples below which the grouping uses at most `HW_CAP` workers: with two threads per core its passes are bound by
/// page faults and memory, so more workers only add partitions, buffers and thread starts.
pub const HW_SMALL: usize = 0x40_0000;

pub fn hg_workers(workers: usize, n: usize) -> (r: usize)
    requires 1 <= workers,
    ensures 1 <= r <= workers,
{
    if workers > HW_CAP && n < HW_SMALL { HW_CAP } else { workers }
}

} // verus!
