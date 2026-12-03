//! Range partitions of group tables: the facts of the groups picked for one partition (`lemma_split_result`), the
//! partition of a slot by a binary search of its key among the splitters (`find_part`), and the concatenation of the tables of
//! adjacent partitions (`lemma_rtable_concat`).
use vstd::prelude::*;
use crate::link::query::*;
use crate::agent::normal::*;
use crate::agent::columns::*;
use crate::agent::accum::*;
use crate::agent::scan::*;
use crate::agent::table::*;
use crate::agent::hash::*;
use crate::agent::merge::*;
use crate::agent::sort::*;
use crate::agent::chunk::*;

verus! {

/// Groups of partitions `[p0, p1)` over rows `[lo, hi)`, with their key copies, in mode `small`.
pub open spec fn part_ok(pd: int, c: Cols, lo: int, hi: int, g: Groups, pf: Seq<usize>, p0: u64, p1: u64, small: bool) -> bool {
    &&& rtable_ok(pd, c, lo, hi, g.slots@, pf, p0, p1)
    &&& groups_ok(c, g)
    &&& mode_ok(g.slots@, g.slots@.len() as int, small)
}

/// The groups picked from a table (slots `src` of `tv`, all of partition `p`) form the table of partition `p`.
pub proof fn lemma_split_result(pd: int, c: Cols, lo: int, hi: int, tv: Seq<Acc>, ov: Seq<Acc>, src: Seq<int>, pf: Seq<usize>, p: u64, small: bool)
    requires
        pf.len() < 64, p < pnum(pf),
        rtable_ok(pd, c, lo, hi, tv, pf, 0, pnum(pf)),
        mode_ok(tv, tv.len() as int, small),
        src.len() == ov.len(),
        forall|j: int| 0 <= j < src.len() ==> 0 <= #[trigger] src[j] < tv.len() && ov[j] == tv[src[j]]
            && key_part(c, tv[src[j]].rep as int, pf) == p,
        forall|j: int, k: int| 0 <= j < k < src.len() ==> #[trigger] src[j] < #[trigger] src[k],
        forall|u: int| 0 <= u < tv.len() && key_part(c, (#[trigger] tv[u]).rep as int, pf) == p ==>
            exists|j: int| 0 <= j < src.len() && src[j] == u,
    ensures
        rtable_ok(pd, c, lo, hi, ov, pf, p, (p + 1) as u64),
        mode_ok(ov, ov.len() as int, small),
{
    assert forall|s: int| 0 <= s < ov.len() implies lo <= (#[trigger] ov[s]).rep < hi && q1_qual(pd, crow(c, ov[s].rep as int))
        && p <= key_part(c, ov[s].rep as int, pf) < p + 1 by {
        assert(ov[s] == tv[src[s]]);
    }
    assert forall|s: int| 0 <= s < ov.len() implies acc_ok(pd, range_rows(c, lo, hi), slot_key(c, #[trigger] ov[s]), ov[s]) by {
        assert(ov[s] == tv[src[s]]);
    }
    assert forall|s: int| 0 <= s < ov.len() implies (#[trigger] ov[s]).cnt <= hi - lo by {
        assert(ov[s] == tv[src[s]]);
    }
    assert forall|s: int| 0 <= s < ov.len() implies (#[trigger] ov[s]).small == small by {
        assert(ov[s] == tv[src[s]]);
    }
    assert forall|s: int, t: int| 0 <= s < ov.len() && 0 <= t < ov.len() && s != t implies
        slot_key(c, #[trigger] ov[s]) != slot_key(c, #[trigger] ov[t]) by {
        assert(ov[s] == tv[src[s]] && ov[t] == tv[src[t]]);
        if s < t { assert(src[s] < src[t]); } else { assert(src[t] < src[s]); }
    }
    assert forall|r: int| lo <= r < hi && q1_qual(pd, #[trigger] crow(c, r)) && p <= key_part(c, r, pf) < p + 1 implies
        exists|s: int| 0 <= s < ov.len() && key_of(c, r) == slot_key(c, #[trigger] ov[s]) by {
        let u = choose|u: int| 0 <= u < tv.len() && key_of(c, r) == slot_key(c, #[trigger] tv[u]);
        lemma_same_part(c, r, tv[u].rep as int, pf);
        let j = choose|j: int| 0 <= j < src.len() && src[j] == u;
        assert(ov[j] == tv[u]);
    }
}

/// Splitter rows `pf` as groups (`spl`): slot `i`'s representative is splitter `i`, with its key copy.
pub open spec fn spl_ok(c: Cols, pf: Seq<usize>, spl: Groups) -> bool {
    &&& pf_ok(c, pf)
    &&& groups_ok(c, spl)
    &&& spl.slots@.len() == pf.len()
    &&& forall|i: int| 0 <= i < pf.len() ==> (#[trigger] spl.slots@[i]).rep == pf[i]
}

/// The partition of slot `s` of `t`: a binary search of its key among the splitters.
pub fn find_part(c: &Cols, Ghost(pf): Ghost<Seq<usize>>, spl: &Groups, t: &Groups, s: usize) -> (q: u64)
    requires cols_wf(*c), spl_ok(*c, pf, *spl), groups_ok(*c, *t), s < t.slots@.len(),
    ensures q == key_part(*c, t.slots@[s as int].rep as int, pf), q < pnum(pf),
{
    let ghost r = t.slots@[s as int].rep as int;
    let ghost x = text_at(rf_view(*c), r);
    let ghost y = text_at(ls_view(*c), r);
    let m = spl.slots.len();
    let mut lo: usize = 0;
    let mut hi: usize = m;
    while lo < hi
        invariant
            cols_wf(*c), groups_ok(*c, *spl), groups_ok(*c, *t), s < t.slots@.len(),
            r == t.slots@[s as int].rep as int, x == text_at(rf_view(*c), r), y == text_at(ls_view(*c), r),
            m == pf.len(), m == spl.slots@.len(), lo <= hi <= m,
            forall|i: int| 0 <= i < pf.len() ==> (#[trigger] spl.slots@[i]).rep == pf[i],
            lo == 0 || kcmp_row(*c, x, y, pf[lo - 1] as int) >= 0,
            hi == m || kcmp_row(*c, x, y, pf[hi as int] as int) < 0,
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        let o = cmp_cross(c, t, s, spl, mid);
        proof {
            assert(spl.slots@[mid as int].rep == pf[mid as int]);
            assert(o as int == kcmp_row(*c, x, y, pf[mid as int] as int));
        }
        if o < 0 {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    proof {
        assert(in_part(*c, pf, x, y, lo as int));
        lemma_kpart(*c, pf, x, y, lo as int);
    }
    lo as u64
}

/// Two tables of the same rows and adjacent partition ranges together form the table of both ranges.
pub proof fn lemma_rtable_concat(pd: int, c: Cols, lo: int, hi: int, a: Seq<Acc>, b: Seq<Acc>, pf: Seq<usize>, p0: u64, p1: u64, p2: u64)
    requires
        p0 <= p1 <= p2,
        rtable_ok(pd, c, lo, hi, a, pf, p0, p1),
        rtable_ok(pd, c, lo, hi, b, pf, p1, p2),
    ensures rtable_ok(pd, c, lo, hi, a + b, pf, p0, p2),
{
    lemma_concat_slots(pd, c, lo, hi, a, b, pf, p0, p1, p2);
    lemma_concat_distinct(pd, c, lo, hi, a, b, pf, p0, p1, p2);
    lemma_concat_cover(pd, c, lo, hi, a, b, pf, p0, p1, p2);
}

/// Each slot of `a + b` keeps its facts.
pub proof fn lemma_concat_slots(pd: int, c: Cols, lo: int, hi: int, a: Seq<Acc>, b: Seq<Acc>, pf: Seq<usize>, p0: u64, p1: u64, p2: u64)
    requires
        p0 <= p1 <= p2,
        rtable_ok(pd, c, lo, hi, a, pf, p0, p1),
        rtable_ok(pd, c, lo, hi, b, pf, p1, p2),
    ensures
        forall|s: int| 0 <= s < (a + b).len() ==> lo <= (#[trigger] (a + b)[s]).rep < hi && q1_qual(pd, crow(c, (a + b)[s].rep as int))
            && p0 <= key_part(c, (a + b)[s].rep as int, pf) < p2,
        forall|s: int| 0 <= s < (a + b).len() ==> acc_ok(pd, range_rows(c, lo, hi), slot_key(c, #[trigger] (a + b)[s]), (a + b)[s]),
        forall|s: int| 0 <= s < (a + b).len() ==> (#[trigger] (a + b)[s]).cnt <= hi - lo,
{
    hide(acc_ok);
    let ab = a + b;
    let na = a.len() as int;
    assert forall|s: int| 0 <= s < ab.len() implies lo <= (#[trigger] ab[s]).rep < hi && q1_qual(pd, crow(c, ab[s].rep as int))
        && p0 <= key_part(c, ab[s].rep as int, pf) < p2 by {
        if s < na { assert(ab[s] == a[s]); } else { assert(ab[s] == b[s - na]); }
    }
    assert forall|s: int| 0 <= s < ab.len() implies acc_ok(pd, range_rows(c, lo, hi), slot_key(c, #[trigger] ab[s]), ab[s]) by {
        if s < na { assert(ab[s] == a[s]); } else { assert(ab[s] == b[s - na]); }
    }
    assert forall|s: int| 0 <= s < ab.len() implies (#[trigger] ab[s]).cnt <= hi - lo by {
        if s < na { assert(ab[s] == a[s]); } else { assert(ab[s] == b[s - na]); }
    }
}

/// The keys of `a + b` are distinct: within each part, and across parts by their partitions.
pub proof fn lemma_concat_distinct(pd: int, c: Cols, lo: int, hi: int, a: Seq<Acc>, b: Seq<Acc>, pf: Seq<usize>, p0: u64, p1: u64, p2: u64)
    requires
        p0 <= p1 <= p2,
        rtable_ok(pd, c, lo, hi, a, pf, p0, p1),
        rtable_ok(pd, c, lo, hi, b, pf, p1, p2),
    ensures
        forall|s: int, t: int| 0 <= s < (a + b).len() && 0 <= t < (a + b).len() && s != t ==>
            slot_key(c, #[trigger] (a + b)[s]) != slot_key(c, #[trigger] (a + b)[t]),
{
    hide(acc_ok);
    let ab = a + b;
    let na = a.len() as int;
    assert forall|s: int, t: int| 0 <= s < ab.len() && 0 <= t < ab.len() && s != t implies
        slot_key(c, #[trigger] ab[s]) != slot_key(c, #[trigger] ab[t]) by {
        if s < na && t < na {
            assert(ab[s] == a[s] && ab[t] == a[t]);
        } else if s >= na && t >= na {
            assert(ab[s] == b[s - na] && ab[t] == b[t - na]);
        } else {
            let (x, y) = if s < na { (a[s], b[t - na]) } else { (a[t], b[s - na]) };
            assert(p0 <= key_part(c, x.rep as int, pf) < p1);
            assert(p1 <= key_part(c, y.rep as int, pf) < p2);
            if slot_key(c, x) == slot_key(c, y) {
                lemma_same_part(c, x.rep as int, y.rep as int, pf);
            }
            if s < na { assert(ab[s] == x && ab[t] == y); } else { assert(ab[s] == y && ab[t] == x); }
        }
    }
}

/// Every qualifying row of partitions `[p0, p2)` has its key in `a + b`.
pub proof fn lemma_concat_cover(pd: int, c: Cols, lo: int, hi: int, a: Seq<Acc>, b: Seq<Acc>, pf: Seq<usize>, p0: u64, p1: u64, p2: u64)
    requires
        p0 <= p1 <= p2,
        rtable_ok(pd, c, lo, hi, a, pf, p0, p1),
        rtable_ok(pd, c, lo, hi, b, pf, p1, p2),
    ensures
        forall|r: int| lo <= r < hi && q1_qual(pd, #[trigger] crow(c, r)) && p0 <= key_part(c, r, pf) < p2 ==>
            exists|s: int| 0 <= s < (a + b).len() && key_of(c, r) == slot_key(c, #[trigger] (a + b)[s]),
{
    hide(acc_ok);
    let ab = a + b;
    let na = a.len() as int;
    assert forall|r: int| lo <= r < hi && q1_qual(pd, #[trigger] crow(c, r)) && p0 <= key_part(c, r, pf) < p2 implies
        exists|s: int| 0 <= s < ab.len() && key_of(c, r) == slot_key(c, #[trigger] ab[s]) by {
        if key_part(c, r, pf) < p1 {
            let s = choose|s: int| 0 <= s < a.len() && key_of(c, r) == slot_key(c, #[trigger] a[s]);
            assert(ab[s] == a[s]);
        } else {
            let s = choose|s: int| 0 <= s < b.len() && key_of(c, r) == slot_key(c, #[trigger] b[s]);
            assert(ab[na + s] == b[s]);
        }
    }
}

} // verus!
