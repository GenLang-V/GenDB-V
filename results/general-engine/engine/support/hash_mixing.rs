//! The multiply-xor mixing step shared by the engine's hash functions (join keys and grouping keys).
use vstd::prelude::*;

verus! {

pub open spec fn mix64(h: u64, v: u64) -> u64 {
    (h ^ v).wrapping_mul(0x9e37_79b9_7f4a_7c15u64)
}

} // verus!
