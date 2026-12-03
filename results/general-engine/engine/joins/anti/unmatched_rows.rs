//! The rows an anti-join emits: a probing row is unmatched when its exact code (`dictionary_join_keys::pcode`) is
//! `NO_CODE` or no build row has it (`unm`); `anti_idx` lists the unmatched rows of a range in left order and
//! `emit_ids` their left ids, with the range and split lemmas the anti probes (`open_addressing_code_set`,
//! `scan_fused_anti_join`) use.
use vstd::prelude::*;
use crate::agent::joins::left::left_join::NO_CODE;
use crate::agent::joins::left::dictionary_join_keys::*;

verus! {

pub open spec fn unm(lc: Seq<u64>, rc: Seq<u64>, i: int) -> bool {
    lc[i] == NO_CODE || forall|j: int| 0 <= j < rc.len() ==> #[trigger] rc[j] != lc[i]
}

pub open spec fn anti_idx(lc: Seq<u64>, rc: Seq<u64>, lo: int, hi: int) -> Seq<int>
    decreases hi - lo,
{
    if hi <= lo {
        Seq::empty()
    } else {
        anti_idx(lc, rc, lo, hi - 1) + if unm(lc, rc, hi - 1) { seq![hi - 1] } else { Seq::<int>::empty() }
    }
}

pub open spec fn emit_ids(lids: Seq<u32>, a: Seq<int>) -> Seq<u32> {
    Seq::new(a.len(), |r: int| lids[a[r]])
}

pub open spec fn lcs(ks: Seq<PKey>, lids: Seq<u32>) -> Seq<u64> {
    Seq::new(lids.len(), |i: int| pcode(ks, lids[i]))
}

pub proof fn lemma_anti_range(lc: Seq<u64>, rc: Seq<u64>, lo: int, hi: int)
    requires lo <= hi,
    ensures
        anti_idx(lc, rc, lo, hi).len() <= hi - lo,
        forall|r: int| 0 <= r < anti_idx(lc, rc, lo, hi).len() ==> lo <= #[trigger] anti_idx(lc, rc, lo, hi)[r] < hi,
    decreases hi - lo,
{
    if hi > lo {
        lemma_anti_range(lc, rc, lo, hi - 1);
        let a = anti_idx(lc, rc, lo, hi - 1);
        let b = if unm(lc, rc, hi - 1) { seq![hi - 1] } else { Seq::<int>::empty() };
        assert forall|r: int| 0 <= r < (a + b).len() implies lo <= #[trigger] (a + b)[r] < hi by {
            if r < a.len() {
                assert((a + b)[r] == a[r]);
            } else {
                assert((a + b)[r] == b[r - a.len()]);
            }
        }
    }
}

pub proof fn lemma_anti_split(lc: Seq<u64>, rc: Seq<u64>, lo: int, mid: int, hi: int)
    requires lo <= mid <= hi,
    ensures anti_idx(lc, rc, lo, mid) + anti_idx(lc, rc, mid, hi) == anti_idx(lc, rc, lo, hi),
    decreases hi - mid,
{
    if mid < hi {
        lemma_anti_split(lc, rc, lo, mid, hi - 1);
        let a = anti_idx(lc, rc, lo, mid);
        let b = anti_idx(lc, rc, mid, hi - 1);
        let x = if unm(lc, rc, hi - 1) { seq![hi - 1] } else { Seq::<int>::empty() };
        assert((a + b) + x =~= a + (b + x));
    } else {
        assert(anti_idx(lc, rc, lo, mid) + Seq::<int>::empty() =~= anti_idx(lc, rc, lo, mid));
    }
}

pub proof fn lemma_emit_ids_add(lids: Seq<u32>, a: Seq<int>, b: Seq<int>)
    ensures emit_ids(lids, a + b) == emit_ids(lids, a) + emit_ids(lids, b),
{
    assert(emit_ids(lids, a + b) =~= emit_ids(lids, a) + emit_ids(lids, b));
}

} // verus!
