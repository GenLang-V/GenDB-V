//! Bounds of the contiguous chunks that parallel tasks take: task `q` of `nt` over `n` rows starts at
//! `chunk_lo(q, size, nt, n)` (`q * size`; the last task ends at `n`), with the lemmas that the bounds increase
//! and stay inside `[0, n]`.
use vstd::prelude::*;

verus! {

/// Start of chunk `q` of `nt` chunks of `size` tuples over `n` tuples (the last chunk takes the rest).
pub open spec fn chunk_lo(q: int, size: int, nt: int, n: int) -> int {
    if q >= nt { n } else { q * size }
}

pub proof fn lemma_chunk(q: int, size: int, nt: int, n: int)
    requires 0 <= q < nt, 0 <= size, size * nt <= n,
    ensures 0 <= chunk_lo(q, size, nt, n) <= chunk_lo(q + 1, size, nt, n) <= n, chunk_lo(q, size, nt, n) == q * size,
{
    assert(q * size <= (q + 1) * size) by (nonlinear_arith) requires 0 <= q, 0 <= size;
    assert((q + 1) * size <= nt * size) by (nonlinear_arith) requires q + 1 <= nt, 0 <= size;
    assert(0 <= q * size) by (nonlinear_arith) requires 0 <= q, 0 <= size;
}

pub proof fn lemma_cbnd(q: int, size: int, nt: int, m: int)
    requires 0 <= q < nt, 0 <= size, size * nt <= m,
    ensures 0 <= chunk_lo(q, size, nt, m) <= chunk_lo(q + 1, size, nt, m) <= m,
{
    assert(q * size <= (q + 1) * size) by (nonlinear_arith) requires 0 <= q, 0 <= size;
    assert((q + 1) * size <= nt * size) by (nonlinear_arith) requires q + 1 <= nt, 0 <= size;
    assert(0 <= q * size) by (nonlinear_arith) requires 0 <= q, 0 <= size;
}

} // verus!
