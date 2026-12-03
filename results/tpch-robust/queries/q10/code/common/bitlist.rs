//! Row lists from 64-row bit masks: the rows of a range that satisfy a predicate, ascending, appended to a buffer
//! one set bit at a time (`extract_bits`, lowest bit first via `tz64`).
use vstd::prelude::*;
use crate::agent::common::bits::*;
use crate::agent::common::tz::tz64;

verus! {

/// `bi[0..m)` are exactly the rows `r` of `[i0, i1)` with `q(r)`, ascending.
pub open spec fn plist(q: spec_fn(int) -> bool, bi: Seq<usize>, m: int, i0: int, i1: int) -> bool {
    &&& 0 <= m <= bi.len()
    &&& forall|x: int| 0 <= x < m ==> i0 <= #[trigger] bi[x] < i1 && q(bi[x] as int)
    &&& forall|x: int, y: int| 0 <= x < y < m ==> #[trigger] bi[x] < #[trigger] bi[y]
    &&& forall|r: int| i0 <= r < i1 && #[trigger] q(r) ==> exists|x: int| 0 <= x < m && bi[x] == r
}

/// Appends `base + u` for every set bit `u` of `msk` (bit `u` set exactly when `u < wl` and `q(base + u)`), ascending.
#[inline(always)]
pub fn extract_bits(msk: u64, base: usize, wl: usize, bi: &mut Vec<usize>, m0: usize, tzt: &[u8; 64],
    Ghost(q): Ghost<spec_fn(int) -> bool>, Ghost(i0): Ghost<int>) -> (m: usize)
    requires
        1 <= wl <= 64, 0 <= i0 <= base, base + wl - i0 <= old(bi)@.len(), tzt@.len() == 64, base + wl <= usize::MAX,
        forall|u: u64| u < 64 ==> #[trigger] bit(msk, u) == ((u as int) < wl && q(base + u)),
        plist(q, old(bi)@, m0 as int, i0, base as int), m0 <= base - i0,
    ensures
        final(bi)@.len() == old(bi)@.len(), m <= base + wl - i0,
        plist(q, final(bi)@, m as int, i0, base + wl),
    no_unwind
{
    let mut cur = msk;
    let mut m = m0;
    while cur != 0
        invariant
            1 <= wl <= 64, 0 <= i0 <= base, base + wl - i0 <= bi@.len(), tzt@.len() == 64, bi@.len() == old(bi)@.len(),
            base + wl <= usize::MAX,
            forall|u: u64| u < 64 ==> #[trigger] bit(msk, u) == ((u as int) < wl && q(base + u)),
            m0 <= m, m0 <= base - i0, m <= base + wl - i0,
            plist(q, bi@, m0 as int, i0, base as int),
            forall|x: int| 0 <= x < m0 ==> #[trigger] bi@[x] == old(bi)@[x],
            forall|u: u64| u < 64 && #[trigger] bit(cur, u) ==> bit(msk, u),
            // the emitted rows: set bits of msk below every set bit of cur, ascending, one per cleared bit
            forall|x: int| m0 <= x < m ==> base + (x - m0) <= #[trigger] bi@[x] < base + wl && q(bi@[x] as int),
            forall|x: int, u: u64| m0 <= x < m && u < 64 && #[trigger] bit(cur, u) ==> #[trigger] bi@[x] < base + u,
            forall|x: int, y: int| m0 <= x < y < m ==> #[trigger] bi@[x] < #[trigger] bi@[y],
            forall|u: u64| u < 64 && #[trigger] bit(msk, u) && !bit(cur, u) ==> exists|x: int| m0 <= x < m && #[trigger] bi@[x] == base + u,
        decreases cur,
    {
        let t = tz64(cur, tzt);
        proof {
            lemma_first_bit(cur);
            assert(bit(cur, t as u64));
            assert(bit(msk, t as u64));
            assert((t as int) < wl);
            if m > m0 {
                assert(bi@[m - 1] < base + t);
                assert(base + (m - 1 - m0) <= bi@[m - 1]);
            }
            assert(m - m0 <= t);
        }
        let ghost b0 = bi@;
        let ghost c0 = cur;
        bi[m] = base + t as usize;
        let c1 = cur & (cur - 1);
        proof {
            assert(c0 != 0 ==> c0 & sub(c0, 1) < c0) by (bit_vector);
            assert(cur - 1 == sub(cur, 1));
            assert forall|u: u64| u < 64 implies #[trigger] bit(c1, u) == (bit(c0, u) && u != t as u64) by {
                lemma_clear_lowest(c0, t as u64, u);
            }
            assert forall|x: int| 0 <= x < m0 implies #[trigger] bi@[x] == old(bi)@[x] by { assert(bi@[x] == b0[x]); }
            assert forall|x: int| 0 <= x < m0 implies #[trigger] bi@[x] == b0[x] by {}
            assert(plist(q, bi@, m0 as int, i0, base as int)) by {
                assert forall|r: int| i0 <= r < base && #[trigger] q(r) implies exists|x: int| 0 <= x < m0 && bi@[x] == r by {
                    let x = choose|x: int| 0 <= x < m0 && b0[x] == r;
                    assert(bi@[x] == r);
                }
            }
            assert forall|x: int, u: u64| m0 <= x < m + 1 && u < 64 && #[trigger] bit(c1, u) implies #[trigger] bi@[x] < base + u by {
                assert(bit(c0, u) && u != t as u64);
                if x < m { assert(bi@[x] == b0[x]); } else {
                    assert(forall|v: u64| v < t ==> !#[trigger] bit(c0, v));
                    assert(u > t as u64);
                }
            }
            assert forall|x: int| m0 <= x < m + 1 implies base + (x - m0) <= #[trigger] bi@[x] < base + wl && q(bi@[x] as int) by {
                if x < m {
                    assert(bi@[x] == b0[x]);
                } else {
                    if m > m0 { assert(b0[m - 1] < base + t); assert(base + (m - 1 - m0) <= b0[m - 1]); }
                }
            }
            assert forall|x: int, y: int| m0 <= x < y < m + 1 implies #[trigger] bi@[x] < #[trigger] bi@[y] by {
                assert(bi@[x] == b0[x]);
                if y < m { assert(bi@[y] == b0[y]); } else { assert(b0[x] < base + t); }
            }
            assert forall|u: u64| u < 64 && #[trigger] bit(msk, u) && !bit(c1, u) implies exists|x: int| m0 <= x < m + 1 && #[trigger] bi@[x] == base + u by {
                if u == t as u64 {
                    assert(bi@[m as int] == base + u);
                } else {
                    assert(!bit(c0, u));
                    let x = choose|x: int| m0 <= x < m && #[trigger] b0[x] == base + u;
                    assert(bi@[x] == base + u);
                }
            }
        }
        cur = c1;
        assert(m + 1 <= base + wl - i0);
        m = m + 1;
    }
    proof {
        assert forall|u: u64| u < 64 implies !#[trigger] bit(cur, u) by {
            assert(cur == 0);
            lemma_bit_zero(u);
        }
        let bf = bi@;
        assert forall|x: int| 0 <= x < m implies (i0 <= #[trigger] bf[x] < base + wl && q(bf[x] as int)) by {}
        assert forall|x: int, y: int| 0 <= x < y < m implies #[trigger] bf[x] < #[trigger] bf[y] by {
            if y >= m0 && x < m0 {
                assert(bf[x] < base);
            }
        }
        assert forall|r: int| i0 <= r < base + wl && #[trigger] q(r) implies exists|x: int| 0 <= x < m && bf[x] == r by {
            if r < base {
                let x = choose|x: int| 0 <= x < m0 && bf[x] == r;
            } else {
                let u = (r - base) as u64;
                assert(bit(msk, u));
                let x = choose|x: int| m0 <= x < m && #[trigger] bf[x] == base + u;
            }
        }
        if m > m0 {
            assert(base + (m - 1 - m0) <= bf[m - 1] < base + wl);
        }
    }
    m
}

} // verus!
