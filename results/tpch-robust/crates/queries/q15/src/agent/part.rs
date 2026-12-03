//! The fast path's two phases over row ranges and slot partitions (slots: `keymap`).
//!
//! Phase 1 (`PartTask`, one per planned row range `[bounds[t], bounds[t + 1])`) builds one of two outputs:
//! - dense (few slots): its own two-word SUM / flag table over all slots (`scan::scan_range`; the table and the map
//!   stay in the core's cache);
//! - lists: one growable list per route `p` (`keymap::route_spec`: the key's hash region, or its slot range for
//!   `Ident` keys) of `(key, term)` entries, one per qualifying row. No table is read: the rows are only routed.
//!   List `p` of a range holds, for every key routed to `p`, the SUM of its terms over the range (`lsum`) and
//!   whether it has a row there (`lcnt > 0`) (`lists_ok`).
//!
//! Phase 2 (`MergeTask`) builds the table of one slot range `[a, b)`: dense mode adds the ranges' tables; list mode
//! (one task per route, `[a, b)` its slots) looks every entry's key up in the map (inside one region, which stays in
//! the core's cache) and adds its term to the key's slot. A merged table holds the SUM and presence of each of its
//! slots over all rows as `i128` (`scan::mtable_ok` over `[0, n)`: `n` terms of `i64` cannot leave it), and in list
//! mode every key routed there that has a row has a slot (`routes_keyed`). An entry whose key has no slot in the
//! range fails the task.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::link::query::*;
use crate::gendb_entry::parallel::WorkerTask;
use crate::agent::common::selection::*;
use crate::agent::normal::*;
use crate::agent::cols::*;
use crate::agent::bounds::*;
use crate::agent::keymap::*;
use crate::agent::scan::*;

verus! {

/// Maps with at most this many slots take the dense phase-1 output.
pub const DENSE_MAX_SLOTS: usize = 65536;

/// Row range boundaries: `bounds[t] .. bounds[t + 1]` is range `t`; they start at 0, end at `n` and never decrease.
pub open spec fn cuts_ok(bounds: Seq<usize>, n: int) -> bool {
    &&& bounds.len() >= 2
    &&& bounds[0] == 0
    &&& bounds.last() == n
    &&& forall|t: int| 0 <= t < bounds.len() - 1 ==> #[trigger] bounds[t] <= bounds[t + 1]
}

// ------------------------------------------------------------------------------------------------ routes

/// The route of `key`, or `None` (`Ident`: a key outside the slots).
pub fn route(m: &KeyMap, pshift: u32, key: i64) -> (r: Option<usize>)
    requires 1 <= pshift <= 30, match *m { KeyMap::Hash { rbits, .. } => rbits <= 16, _ => true },
    ensures r matches Some(p) ==> p as int == route_spec(*m, pshift, key) && p < nparts(*m, pshift),
    no_unwind
{
    match m {
        KeyMap::Ident { base, ns } => {
            let d = key as i128 - *base as i128;
            if 0 <= d && d < *ns as i128 {
                let p = shr_u(d as usize, pshift);
                proof {
                    vstd::arithmetic::power2::lemma_pow2_pos(pshift as nat);
                    vstd::arithmetic::div_mod::lemma_div_is_ordered(d as int, *ns as int, pow2(pshift as nat));
                }
                Some(p)
            } else {
                None
            }
        },
        KeyMap::Direct { lo, span, .. } => {
            let d = key as i128 - *lo as i128;
            if 0 <= d && d < *span as i128 {
                proof {
                    vstd::arithmetic::power2::lemma_pow2_pos(pshift as nat);
                    vstd::arithmetic::div_mod::lemma_div_is_ordered(d as int, *span as int, pow2(pshift as nat));
                }
                Some(shr_u(d as usize, pshift))
            } else {
                None
            }
        },
        KeyMap::Hash { rbits, .. } => Some(region_of(mix(key), *rbits)),
    }
}

/// The terms of key `k` among the entries of `l`.
pub open spec fn lsum(l: Seq<(i64, i64)>, k: i64) -> int
    decreases l.len(),
{
    if l.len() == 0 { 0 } else { lsum(l.drop_last(), k) + if l.last().0 == k { l.last().1 as int } else { 0 } }
}

/// The entries of key `k` in `l`.
pub open spec fn lcnt(l: Seq<(i64, i64)>, k: i64) -> int
    decreases l.len(),
{
    if l.len() == 0 { 0 } else { lcnt(l.drop_last(), k) + if l.last().0 == k { 1int } else { 0int } }
}

pub proof fn lemma_lcnt_nonneg(l: Seq<(i64, i64)>, k: i64)
    ensures lcnt(l, k) >= 0,
    decreases l.len(),
{
    if l.len() > 0 {
        lemma_lcnt_nonneg(l.drop_last(), k);
    }
}

pub proof fn lemma_list_push(l: Seq<(i64, i64)>, e: (i64, i64), k: i64)
    ensures
        lsum(l.push(e), k) == lsum(l, k) + if e.0 == k { e.1 as int } else { 0 },
        lcnt(l.push(e), k) == lcnt(l, k) + if e.0 == k { 1int } else { 0int },
{
    assert(l.push(e).drop_last() =~= l);
}

pub proof fn lemma_list_take(l: Seq<(i64, i64)>, q: int, k: i64)
    requires 0 <= q < l.len(),
    ensures
        lsum(l.take(q + 1), k) == lsum(l.take(q), k) + if l[q].0 == k { l[q].1 as int } else { 0 },
        lcnt(l.take(q + 1), k) == lcnt(l.take(q), k) + if l[q].0 == k { 1int } else { 0int },
{
    assert(l.take(q + 1) =~= l.take(q).push(l[q]));
    lemma_list_push(l.take(q), l[q], k);
}

/// The lists of the rows `[lo, hi)`: list `p` holds the SUM and presence of every key routed to `p`; a key with a
/// row has a route.
pub open spec fn lists_ok(lists: Seq<Vec<(i64, i64)>>, c: Cols, w: DayWindow, m: KeyMap, pshift: u32, lo: int, hi: int) -> bool {
    &&& lists.len() == nparts(m, pshift)
    &&& forall|p: int, k: i64| 0 <= p < lists.len() ==> #[trigger] lsum(lists[p]@, k)
            == if route_spec(m, pshift, k) == p { gs(c, w, k as int, lo, hi) } else { 0 }
    &&& forall|p: int, k: i64| 0 <= p < lists.len() ==> (#[trigger] lcnt(lists[p]@, k) > 0)
            == (route_spec(m, pshift, k) == p && gc(c, w, k as int, lo, hi) > 0)
    &&& forall|k: i64| #[trigger] gc(c, w, k as int, lo, hi) > 0 ==> 0 <= route_spec(m, pshift, k) < nparts(m, pshift)
}

/// List-mode phase 1 of one block: appends the gathered `(key, term)` of every listed row (`kb[..k]`, `tb[..k]`, the
/// list `s1`, from `gather_terms`) to its route's list. `false` when a key has no route.
pub fn push_listed(Ghost(c): Ghost<Cols>, m: &KeyMap, pshift: u32, k: usize, kb: &Vec<i64>, tb: &Vec<i64>,
    Ghost(s1): Ghost<Seq<int>>, lists: &mut Vec<Vec<(i64, i64)>>) -> (ok: bool)
    requires
        1 <= pshift <= 30,
        match *m { KeyMap::Hash { rbits, .. } => rbits <= 16, _ => true },
        k == s1.len(),
        k <= kb@.len(),
        k <= tb@.len(),
        forall|t: int| 0 <= t < k ==> #[trigger] kt_ok(c, s1, kb@, tb@, t),
        old(lists)@.len() == nparts(*m, pshift),
    ensures
        final(lists)@.len() == old(lists)@.len(),
        ok ==> forall|p: int, kk: i64| 0 <= p < old(lists)@.len() ==> #[trigger] lsum(final(lists)@[p]@, kk)
            == lsum(old(lists)@[p]@, kk) + if route_spec(*m, pshift, kk) == p { seq_sum(s1, f_key(c, kk as int)) } else { 0 },
        ok ==> forall|p: int, kk: i64| 0 <= p < old(lists)@.len() ==> #[trigger] lcnt(final(lists)@[p]@, kk)
            == lcnt(old(lists)@[p]@, kk) + if route_spec(*m, pshift, kk) == p { seq_sum(s1, f_one(c, kk as int)) } else { 0 },
        ok ==> forall|t: int| 0 <= t < s1.len() ==> i64::MIN <= rev(c, #[trigger] s1[t]) <= i64::MAX
            && 0 <= route_spec(*m, pshift, c.supp@[s1[t]]) < nparts(*m, pshift),
{
    let ghost l0 = lists@;
    let mut j: usize = 0;
    proof {
        assert(s1.take(0) =~= Seq::<int>::empty());
    }
    while j < k
        invariant
            1 <= pshift <= 30,
            match *m { KeyMap::Hash { rbits, .. } => rbits <= 16, _ => true },
            k == s1.len(),
            k <= kb@.len(),
            k <= tb@.len(),
            forall|t: int| 0 <= t < k ==> #[trigger] kt_ok(c, s1, kb@, tb@, t),
            lists@.len() == l0.len(),
            l0 == old(lists)@,
            l0.len() == nparts(*m, pshift),
            j <= k,
            forall|p: int, kk: i64| 0 <= p < l0.len() ==> #[trigger] lsum(lists@[p]@, kk)
                == lsum(l0[p]@, kk) + if route_spec(*m, pshift, kk) == p { seq_sum(s1.take(j as int), f_key(c, kk as int)) } else { 0 },
            forall|p: int, kk: i64| 0 <= p < l0.len() ==> #[trigger] lcnt(lists@[p]@, kk)
                == lcnt(l0[p]@, kk) + if route_spec(*m, pshift, kk) == p { seq_sum(s1.take(j as int), f_one(c, kk as int)) } else { 0 },
            forall|t: int| 0 <= t < j ==> i64::MIN <= rev(c, #[trigger] s1[t]) <= i64::MAX
                && 0 <= route_spec(*m, pshift, c.supp@[s1[t]]) < nparts(*m, pshift),
        decreases k - j,
    {
        let ghost r = s1[j as int];
        let key = kb[j];
        let t = tb[j];
        proof {
            assert(kt_ok(c, s1, kb@, tb@, j as int));
        }
        let p = match route(m, pshift, key) {
            Some(p) => p,
            None => return false,
        };
        let ghost before = lists@;
        lists[p].push((key, t));
        proof {
            lemma_take_step(s1, j as int);
            assert forall|q: int, kk: i64| #![trigger lsum(lists@[q]@, kk)] #![trigger lcnt(lists@[q]@, kk)] 0 <= q < l0.len() implies {
                &&& lsum(lists@[q]@, kk) == lsum(l0[q]@, kk)
                    + if route_spec(*m, pshift, kk) == q { seq_sum(s1.take(j + 1), f_key(c, kk as int)) } else { 0 }
                &&& lcnt(lists@[q]@, kk) == lcnt(l0[q]@, kk)
                    + if route_spec(*m, pshift, kk) == q { seq_sum(s1.take(j + 1), f_one(c, kk as int)) } else { 0 }
            } by {
                lemma_seq_sum_push(s1.take(j as int), r, f_key(c, kk as int));
                lemma_seq_sum_push(s1.take(j as int), r, f_one(c, kk as int));
                if q == p as int {
                    lemma_list_push(before[q]@, (key, t), kk);
                } else {
                    assert(lists@[q] == before[q]);
                    if key == kk {
                        assert(route_spec(*m, pshift, kk) == p as int);
                    }
                }
            }
        }
        j = j + 1;
    }
    proof {
        assert(s1.take(k as int) =~= s1);
    }
    true
}

// ------------------------------------------------------------------------------------------------ combiner

/// Cells of the phase-1 combiner (`2^COMB_BITS`).
pub const COMB_BITS: u32 = 12;
pub const COMB_CELLS: usize = 4096;

/// Blocks whose entries go straight to the lists after a block in which fewer than 1 in `COMB_MIN_HIT` entries met
/// their key in the combiner.
pub const COMB_SKIP: usize = 16;
pub const COMB_MIN_HIT: usize = 4;

/// Cell `i`'s part of key `k`'s SUM in the combiner (`ck`: keys, `cs`: SUMs, `cu`: used).
pub open spec fn c_sumf(ck: Seq<i64>, cs: Seq<i64>, cu: Seq<bool>, k: i64) -> spec_fn(int) -> int {
    |i: int| if cu[i] && ck[i] == k { cs[i] as int } else { 0 }
}

/// Cell `i` holds key `k`.
pub open spec fn c_cntf(ck: Seq<i64>, cu: Seq<bool>, k: i64) -> spec_fn(int) -> int {
    |i: int| if cu[i] && ck[i] == k { 1int } else { 0int }
}

/// Key `k`'s SUM held by the combiner.
pub open spec fn csum(ck: Seq<i64>, cs: Seq<i64>, cu: Seq<bool>, k: i64) -> int {
    range_sum(0, ck.len() as int, c_sumf(ck, cs, cu, k))
}

/// The combiner cells holding key `k`.
pub open spec fn ccnt(ck: Seq<i64>, cu: Seq<bool>, k: i64) -> int {
    range_sum(0, ck.len() as int, c_cntf(ck, cu, k))
}

/// Key `k`'s SUM in the combiner, counted for route `p` only.
pub open spec fn cpart(ck: Seq<i64>, cs: Seq<i64>, cu: Seq<bool>, m: KeyMap, pshift: u32, p: int, k: i64) -> int {
    if route_spec(m, pshift, k) == p { csum(ck, cs, cu, k) } else { 0 }
}

/// Key `k`'s cells in the combiner, counted for route `p` only.
pub open spec fn cpcnt(ck: Seq<i64>, cu: Seq<bool>, m: KeyMap, pshift: u32, p: int, k: i64) -> int {
    if route_spec(m, pshift, k) == p { ccnt(ck, cu, k) } else { 0 }
}

/// The combiner's shape: `COMB_CELLS` cells; a used cell's key has a route.
pub open spec fn comb_wf(ck: Seq<i64>, cs: Seq<i64>, cu: Seq<bool>, m: KeyMap, pshift: u32) -> bool {
    &&& ck.len() == COMB_CELLS
    &&& cs.len() == COMB_CELLS
    &&& cu.len() == COMB_CELLS
    &&& forall|i: int| 0 <= i < COMB_CELLS && #[trigger] cu[i] ==> 0 <= route_spec(m, pshift, ck[i]) < nparts(m, pshift)
}

/// The lists and the combiner together hold the rows `[lo, hi)`: per route, the SUM and presence of every key routed
/// there; a key with a row has a route.
pub open spec fn lc_ok(lists: Seq<Vec<(i64, i64)>>, ck: Seq<i64>, cs: Seq<i64>, cu: Seq<bool>, c: Cols, w: DayWindow,
    m: KeyMap, pshift: u32, lo: int, hi: int) -> bool {
    &&& lists.len() == nparts(m, pshift)
    &&& comb_wf(ck, cs, cu, m, pshift)
    &&& forall|p: int, k: i64| 0 <= p < lists.len() ==> #[trigger] lsum(lists[p]@, k) + cpart(ck, cs, cu, m, pshift, p, k)
            == if route_spec(m, pshift, k) == p { gs(c, w, k as int, lo, hi) } else { 0 }
    &&& forall|p: int, k: i64| 0 <= p < lists.len() ==> (#[trigger] lcnt(lists[p]@, k) + cpcnt(ck, cu, m, pshift, p, k) > 0)
            == (route_spec(m, pshift, k) == p && gc(c, w, k as int, lo, hi) > 0)
    &&& forall|k: i64| #[trigger] gc(c, w, k as int, lo, hi) > 0 ==> 0 <= route_spec(m, pshift, k) < nparts(m, pshift)
}

/// The lists and the combiner after a block: SUMs grow by the block's terms, presence by the block's rows.
pub open spec fn lc_step(l1: Seq<Vec<(i64, i64)>>, ck1: Seq<i64>, cs1: Seq<i64>, cu1: Seq<bool>,
    l2: Seq<Vec<(i64, i64)>>, ck2: Seq<i64>, cs2: Seq<i64>, cu2: Seq<bool>, c: Cols, m: KeyMap, pshift: u32,
    s1: Seq<int>) -> bool {
    &&& l2.len() == l1.len()
    &&& forall|p: int, k: i64| 0 <= p < l1.len() ==> #[trigger] lsum(l2[p]@, k) + cpart(ck2, cs2, cu2, m, pshift, p, k)
            == lsum(l1[p]@, k) + cpart(ck1, cs1, cu1, m, pshift, p, k)
            + if route_spec(m, pshift, k) == p { seq_sum(s1, f_key(c, k as int)) } else { 0 }
    &&& forall|p: int, k: i64| 0 <= p < l1.len() ==> (#[trigger] lcnt(l2[p]@, k) + cpcnt(ck2, cu2, m, pshift, p, k) > 0)
            == (lcnt(l1[p]@, k) + cpcnt(ck1, cu1, m, pshift, p, k) > 0
                || (route_spec(m, pshift, k) == p && seq_sum(s1, f_one(c, k as int)) > 0))
}

/// One changed point changes a range sum by its difference.
pub proof fn lemma_range_sum_update(lo: int, hi: int, f: spec_fn(int) -> int, g: spec_fn(int) -> int, i: int)
    requires lo <= i < hi, forall|r: int| lo <= r < hi && r != i ==> #[trigger] f(r) == g(r),
    ensures range_sum(lo, hi, g) == range_sum(lo, hi, f) - f(i) + g(i),
    decreases hi - lo,
{
    if hi - 1 == i {
        lemma_range_sum_ext(lo, hi - 1, f, g);
    } else {
        lemma_range_sum_update(lo, hi - 1, f, g, i);
    }
}

/// A sum of zeros.
pub proof fn lemma_range_sum_zero(lo: int, hi: int, f: spec_fn(int) -> int)
    requires forall|r: int| lo <= r < hi ==> #[trigger] f(r) == 0,
    ensures range_sum(lo, hi, f) == 0,
    decreases hi - lo,
{
    if hi > lo {
        lemma_range_sum_zero(lo, hi - 1, f);
    }
}

/// The combiner's SUM and count of key `k` after cell `i` changed.
pub proof fn lemma_cell_update(ck: Seq<i64>, cs: Seq<i64>, cu: Seq<bool>, ck2: Seq<i64>, cs2: Seq<i64>, cu2: Seq<bool>,
    i: int, k: i64)
    requires
        ck.len() == COMB_CELLS, cs.len() == COMB_CELLS, cu.len() == COMB_CELLS,
        ck2.len() == COMB_CELLS, cs2.len() == COMB_CELLS, cu2.len() == COMB_CELLS,
        0 <= i < COMB_CELLS,
        forall|r: int| 0 <= r < COMB_CELLS && r != i ==> ck2[r] == ck[r] && cs2[r] == cs[r] && cu2[r] == cu[r],
    ensures
        csum(ck2, cs2, cu2, k) == csum(ck, cs, cu, k) - c_sumf(ck, cs, cu, k)(i) + c_sumf(ck2, cs2, cu2, k)(i),
        ccnt(ck2, cu2, k) == ccnt(ck, cu, k) - c_cntf(ck, cu, k)(i) + c_cntf(ck2, cu2, k)(i),
        ccnt(ck2, cu2, k) >= 0,
{
    let f = c_sumf(ck, cs, cu, k);
    let g = c_sumf(ck2, cs2, cu2, k);
    assert forall|r: int| 0 <= r < COMB_CELLS && r != i implies #[trigger] f(r) == g(r) by {}
    lemma_range_sum_update(0, COMB_CELLS as int, f, g, i);
    let f1 = c_cntf(ck, cu, k);
    let g1 = c_cntf(ck2, cu2, k);
    assert forall|r: int| 0 <= r < COMB_CELLS && r != i implies #[trigger] f1(r) == g1(r) by {}
    lemma_range_sum_update(0, COMB_CELLS as int, f1, g1, i);
    assert forall|r: int| 0 <= r < COMB_CELLS implies #[trigger] g1(r) >= 0 by {}
    lemma_range_sum_nonneg(0, COMB_CELLS as int, g1);
}

/// A cell holding key `k` makes its count positive.
pub proof fn lemma_ccnt_cell(ck: Seq<i64>, cu: Seq<bool>, k: i64, i: int)
    requires ck.len() == COMB_CELLS, cu.len() == COMB_CELLS, 0 <= i < COMB_CELLS, cu[i], ck[i] == k,
    ensures ccnt(ck, cu, k) >= 1,
{
    let f = c_cntf(ck, cu, k);
    let g = |r: int| if r == i { 0int } else { f(r) };
    assert forall|r: int| 0 <= r < COMB_CELLS && r != i implies #[trigger] g(r) == f(r) by {}
    lemma_range_sum_update(0, COMB_CELLS as int, g, f, i);
    assert forall|r: int| 0 <= r < COMB_CELLS implies #[trigger] g(r) >= 0 by {}
    lemma_range_sum_nonneg(0, COMB_CELLS as int, g);
}

/// Counts of combiner cells are not negative.
pub proof fn lemma_ccnt_nonneg(ck: Seq<i64>, cu: Seq<bool>, k: i64)
    ensures ccnt(ck, cu, k) >= 0,
{
    let f = c_cntf(ck, cu, k);
    assert forall|r: int| 0 <= r < ck.len() implies #[trigger] f(r) >= 0 by {}
    lemma_range_sum_nonneg(0, ck.len() as int, f);
}

/// The combiner cell of a key: the top `COMB_BITS` bits of its Fibonacci hash (consecutive keys land in distinct cells).
pub fn cell_of(key: i64) -> (i: usize)
    ensures i < COMB_CELLS,
    no_unwind
{
    let h = (key as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15u64);
    let x = h >> 52u64;
    assert(h >> 52u64 < 4096u64) by (bit_vector);
    x as usize
}

/// List-mode phase 1 of one block through the combiner: an entry whose key holds its cell adds its term there (a SUM
/// leaving `i64` first moves to the list); otherwise the cell's entry moves to its route's list and the cell takes the
/// new key. Returns success and the entries that met their key.
pub fn push_combined(Ghost(c): Ghost<Cols>, m: &KeyMap, pshift: u32, k: usize, kb: &Vec<i64>, tb: &Vec<i64>,
    Ghost(s1): Ghost<Seq<int>>, lists: &mut Vec<Vec<(i64, i64)>>, ck: &mut Vec<i64>, cs: &mut Vec<i64>,
    cu: &mut Vec<bool>) -> (r: (bool, usize))
    requires
        1 <= pshift <= 30,
        match *m { KeyMap::Hash { rbits, .. } => rbits <= 16, _ => true },
        k == s1.len(),
        k <= kb@.len(),
        k <= tb@.len(),
        forall|t: int| 0 <= t < k ==> #[trigger] kt_ok(c, s1, kb@, tb@, t),
        old(lists)@.len() == nparts(*m, pshift),
        comb_wf(old(ck)@, old(cs)@, old(cu)@, *m, pshift),
    ensures
        final(lists)@.len() == old(lists)@.len(),
        comb_wf(final(ck)@, final(cs)@, final(cu)@, *m, pshift),
        r.0 ==> lc_step(old(lists)@, old(ck)@, old(cs)@, old(cu)@, final(lists)@, final(ck)@, final(cs)@, final(cu)@, c,
            *m, pshift, s1),
        r.0 ==> forall|t: int| 0 <= t < s1.len() ==> i64::MIN <= rev(c, #[trigger] s1[t]) <= i64::MAX
            && 0 <= route_spec(*m, pshift, c.supp@[s1[t]]) < nparts(*m, pshift),
{
    let ghost l0 = lists@;
    let ghost ck0 = ck@;
    let ghost cs0 = cs@;
    let ghost cu0 = cu@;
    let ghost mm = *m;
    let mut hits: usize = 0;
    let mut j: usize = 0;
    proof {
        assert(s1.take(0) =~= Seq::<int>::empty());
    }
    while j < k
        invariant
            1 <= pshift <= 30,
            match mm { KeyMap::Hash { rbits, .. } => rbits <= 16, _ => true },
            mm == *m,
            k == s1.len(),
            k <= kb@.len(),
            k <= tb@.len(),
            forall|t: int| 0 <= t < k ==> #[trigger] kt_ok(c, s1, kb@, tb@, t),
            lists@.len() == l0.len(),
            l0 == old(lists)@,
            l0.len() == nparts(mm, pshift),
            comb_wf(ck0, cs0, cu0, mm, pshift),
            comb_wf(ck@, cs@, cu@, mm, pshift),
            j <= k,
            hits <= j,
            lc_step(l0, ck0, cs0, cu0, lists@, ck@, cs@, cu@, c, mm, pshift, s1.take(j as int)),
            forall|t: int| 0 <= t < j ==> i64::MIN <= rev(c, #[trigger] s1[t]) <= i64::MAX
                && 0 <= route_spec(mm, pshift, c.supp@[s1[t]]) < nparts(mm, pshift),
        decreases k - j,
    {
        let ghost r = s1[j as int];
        let key = kb[j];
        let t = tb[j];
        proof {
            assert(kt_ok(c, s1, kb@, tb@, j as int));
            lemma_take_step(s1, j as int);
        }
        let ghost bl = lists@;
        let ghost bk = ck@;
        let ghost bs = cs@;
        let ghost bu = cu@;
        let i = cell_of(key);
        let ghost ii = i as int;
        let ghost pp = route_spec(mm, pshift, key);
        if cu[i] && ck[i] == key {
            let cur = cs[i];
            proof {
                lemma_ccnt_cell(bk, bu, key, ii);
                assert(0 <= pp < nparts(mm, pshift));
            }
            if (t > 0 && cur > i64::MAX - t) || (t < 0 && cur < i64::MIN - t) {
                let p = match route(m, pshift, key) {
                    Some(p) => p,
                    None => return (false, hits),
                };
                lists[p].push((key, cur));
                cs[i] = t;
                proof {
                    assert forall|q: int, kk: i64| #![trigger lsum(lists@[q]@, kk)] #![trigger lcnt(lists@[q]@, kk)] 0 <= q < l0.len() implies {
                        &&& lsum(lists@[q]@, kk) + cpart(ck@, cs@, cu@, mm, pshift, q, kk)
                            == lsum(bl[q]@, kk) + cpart(bk, bs, bu, mm, pshift, q, kk) + if kk == key && q == pp { t as int } else { 0 }
                        &&& (lcnt(lists@[q]@, kk) + cpcnt(ck@, cu@, mm, pshift, q, kk) > 0)
                            == (lcnt(bl[q]@, kk) + cpcnt(bk, bu, mm, pshift, q, kk) > 0 || (kk == key && q == pp))
                    } by {
                        lemma_cell_update(bk, bs, bu, ck@, cs@, cu@, ii, kk);
                        lemma_ccnt_nonneg(bk, bu, kk);
                        lemma_lcnt_nonneg(bl[q]@, kk);
                        if q == pp {
                            lemma_list_push(bl[q]@, (key, cur), kk);
                        } else {
                            assert(lists@[q] == bl[q]);
                        }
                    }
                }
            } else {
                cs[i] = cur + t;
                proof {
                    assert forall|q: int, kk: i64| #![trigger lsum(lists@[q]@, kk)] #![trigger lcnt(lists@[q]@, kk)] 0 <= q < l0.len() implies {
                        &&& lsum(lists@[q]@, kk) + cpart(ck@, cs@, cu@, mm, pshift, q, kk)
                            == lsum(bl[q]@, kk) + cpart(bk, bs, bu, mm, pshift, q, kk) + if kk == key && q == pp { t as int } else { 0 }
                        &&& (lcnt(lists@[q]@, kk) + cpcnt(ck@, cu@, mm, pshift, q, kk) > 0)
                            == (lcnt(bl[q]@, kk) + cpcnt(bk, bu, mm, pshift, q, kk) > 0 || (kk == key && q == pp))
                    } by {
                        lemma_cell_update(bk, bs, bu, ck@, cs@, cu@, ii, kk);
                        lemma_ccnt_nonneg(bk, bu, kk);
                        lemma_lcnt_nonneg(bl[q]@, kk);
                        assert(lists@[q] == bl[q]);
                    }
                }
            }
            hits = hits + 1;
        } else if cu[i] {
            let p = match route(m, pshift, key) {
                Some(p) => p,
                None => return (false, hits),
            };
            let k2 = ck[i];
            let s2 = cs[i];
            let p2 = match route(m, pshift, k2) {
                Some(p2) => p2,
                None => return (false, hits),
            };
            let ghost bl2 = lists@;
            lists[p2].push((k2, s2));
            ck[i] = key;
            cs[i] = t;
            cu[i] = true;
            proof {
                assert(k2 != key);
                lemma_ccnt_cell(ck@, cu@, key, ii);
                assert forall|q: int, kk: i64| #![trigger lsum(lists@[q]@, kk)] #![trigger lcnt(lists@[q]@, kk)] 0 <= q < l0.len() implies {
                    &&& lsum(lists@[q]@, kk) + cpart(ck@, cs@, cu@, mm, pshift, q, kk)
                        == lsum(bl[q]@, kk) + cpart(bk, bs, bu, mm, pshift, q, kk) + if kk == key && q == pp { t as int } else { 0 }
                    &&& (lcnt(lists@[q]@, kk) + cpcnt(ck@, cu@, mm, pshift, q, kk) > 0)
                        == (lcnt(bl[q]@, kk) + cpcnt(bk, bu, mm, pshift, q, kk) > 0 || (kk == key && q == pp))
                } by {
                    lemma_cell_update(bk, bs, bu, ck@, cs@, cu@, ii, kk);
                    lemma_ccnt_nonneg(bk, bu, kk);
                    lemma_ccnt_nonneg(ck@, cu@, kk);
                    lemma_lcnt_nonneg(bl[q]@, kk);
                    if q == p2 as int {
                        lemma_list_push(bl[q]@, (k2, s2), kk);
                    } else {
                        assert(lists@[q] == bl[q]);
                    }
                }
                assert forall|x: int| 0 <= x < COMB_CELLS && #[trigger] cu@[x] implies
                    0 <= route_spec(mm, pshift, ck@[x]) < nparts(mm, pshift) by {
                    if x != ii {
                        assert(bu[x] && ck@[x] == bk[x]);
                    }
                }
            }
        } else {
            let p = match route(m, pshift, key) {
                Some(p) => p,
                None => return (false, hits),
            };
            ck[i] = key;
            cs[i] = t;
            cu[i] = true;
            proof {
                lemma_ccnt_cell(ck@, cu@, key, ii);
                assert forall|q: int, kk: i64| #![trigger lsum(lists@[q]@, kk)] #![trigger lcnt(lists@[q]@, kk)] 0 <= q < l0.len() implies {
                    &&& lsum(lists@[q]@, kk) + cpart(ck@, cs@, cu@, mm, pshift, q, kk)
                        == lsum(bl[q]@, kk) + cpart(bk, bs, bu, mm, pshift, q, kk) + if kk == key && q == pp { t as int } else { 0 }
                    &&& (lcnt(lists@[q]@, kk) + cpcnt(ck@, cu@, mm, pshift, q, kk) > 0)
                        == (lcnt(bl[q]@, kk) + cpcnt(bk, bu, mm, pshift, q, kk) > 0 || (kk == key && q == pp))
                } by {
                    lemma_cell_update(bk, bs, bu, ck@, cs@, cu@, ii, kk);
                    lemma_ccnt_nonneg(bk, bu, kk);
                    lemma_lcnt_nonneg(bl[q]@, kk);
                    assert(lists@[q] == bl[q]);
                }
                assert forall|x: int| 0 <= x < COMB_CELLS && #[trigger] cu@[x] implies
                    0 <= route_spec(mm, pshift, ck@[x]) < nparts(mm, pshift) by {
                    if x != ii {
                        assert(bu[x] && ck@[x] == bk[x]);
                    }
                }
            }
        }
        proof {
            lemma_lc_entry(l0, ck0, cs0, cu0, bl, bk, bs, bu, lists@, ck@, cs@, cu@, c, mm, pshift, s1, j as int, key, t, pp);
        }
        j = j + 1;
    }
    proof {
        assert(s1.take(k as int) =~= s1);
    }
    (true, hits)
}

/// One entry `(key, t)` of row `s1[j]` (route `p`) applied to the lists and the combiner keeps `lc_step` from the
/// block's start: every key's SUM over lists and combiner grows by the entry's term, presence by its row.
pub proof fn lemma_lc_entry(l0: Seq<Vec<(i64, i64)>>, ck0: Seq<i64>, cs0: Seq<i64>, cu0: Seq<bool>,
    bl: Seq<Vec<(i64, i64)>>, bk: Seq<i64>, bs: Seq<i64>, bu: Seq<bool>,
    al: Seq<Vec<(i64, i64)>>, ak: Seq<i64>, a_s: Seq<i64>, au: Seq<bool>,
    c: Cols, m: KeyMap, pshift: u32, s1: Seq<int>, j: int, key: i64, t: i64, p: int)
    requires
        0 <= j < s1.len(),
        key == c.supp@[s1[j]],
        t as int == rev(c, s1[j]),
        p == route_spec(m, pshift, key),
        0 <= p < nparts(m, pshift),
        l0.len() == nparts(m, pshift),
        bl.len() == l0.len(),
        al.len() == l0.len(),
        comb_wf(bk, bs, bu, m, pshift),
        comb_wf(ak, a_s, au, m, pshift),
        lc_step(l0, ck0, cs0, cu0, bl, bk, bs, bu, c, m, pshift, s1.take(j)),
        s1.take(j + 1) == s1.take(j).push(s1[j]),
        // the entry's effect, key by key: SUM over lists and combiner up by `t` for `key`, unchanged for the others;
        // presence kept for every key, and `key` present after
        forall|q: int, kk: i64| 0 <= q < l0.len() ==> #[trigger] lsum(al[q]@, kk) + cpart(ak, a_s, au, m, pshift, q, kk)
            == lsum(bl[q]@, kk) + cpart(bk, bs, bu, m, pshift, q, kk) + if kk == key && q == p { t as int } else { 0 },
        forall|q: int, kk: i64| 0 <= q < l0.len() ==> (#[trigger] lcnt(al[q]@, kk) + cpcnt(ak, au, m, pshift, q, kk) > 0)
            == (lcnt(bl[q]@, kk) + cpcnt(bk, bu, m, pshift, q, kk) > 0 || (kk == key && q == p)),
    ensures
        lc_step(l0, ck0, cs0, cu0, al, ak, a_s, au, c, m, pshift, s1.take(j + 1)),
{
    let r = s1[j];
    assert forall|q: int, kk: i64| #![trigger lsum(al[q]@, kk)] #![trigger lcnt(al[q]@, kk)] 0 <= q < l0.len() implies {
        &&& lsum(al[q]@, kk) + cpart(ak, a_s, au, m, pshift, q, kk)
            == lsum(l0[q]@, kk) + cpart(ck0, cs0, cu0, m, pshift, q, kk)
            + if route_spec(m, pshift, kk) == q { seq_sum(s1.take(j + 1), f_key(c, kk as int)) } else { 0 }
        &&& (lcnt(al[q]@, kk) + cpcnt(ak, au, m, pshift, q, kk) > 0)
            == (lcnt(l0[q]@, kk) + cpcnt(ck0, cu0, m, pshift, q, kk) > 0
                || (route_spec(m, pshift, kk) == q && seq_sum(s1.take(j + 1), f_one(c, kk as int)) > 0))
    } by {
        lemma_seq_sum_push(s1.take(j), r, f_key(c, kk as int));
        lemma_seq_sum_push(s1.take(j), r, f_one(c, kk as int));
        lemma_one_nonneg(c, kk as int, s1.take(j));
        assert(lsum(bl[q]@, kk) + cpart(bk, bs, bu, m, pshift, q, kk) == lsum(l0[q]@, kk) + cpart(ck0, cs0, cu0, m, pshift, q, kk)
            + if route_spec(m, pshift, kk) == q { seq_sum(s1.take(j), f_key(c, kk as int)) } else { 0 });
        assert((lcnt(bl[q]@, kk) + cpcnt(bk, bu, m, pshift, q, kk) > 0)
            == (lcnt(l0[q]@, kk) + cpcnt(ck0, cu0, m, pshift, q, kk) > 0
                || (route_spec(m, pshift, kk) == q && seq_sum(s1.take(j), f_one(c, kk as int)) > 0)));
        if kk == key {
            assert(f_one(c, kk as int)(r) == 1);
            assert(f_key(c, kk as int)(r) == t as int);
        } else {
            assert(f_one(c, kk as int)(r) == 0);
            assert(f_key(c, kk as int)(r) == 0);
        }
    }
}

/// The direct push of a block (`push_listed`) as a combiner step that leaves the combiner unchanged.
pub proof fn lemma_listed_step(l1: Seq<Vec<(i64, i64)>>, l2: Seq<Vec<(i64, i64)>>, ck: Seq<i64>, cs: Seq<i64>,
    cu: Seq<bool>, c: Cols, m: KeyMap, pshift: u32, s1: Seq<int>)
    requires
        l2.len() == l1.len(),
        forall|p: int, kk: i64| 0 <= p < l1.len() ==> #[trigger] lsum(l2[p]@, kk)
            == lsum(l1[p]@, kk) + if route_spec(m, pshift, kk) == p { seq_sum(s1, f_key(c, kk as int)) } else { 0 },
        forall|p: int, kk: i64| 0 <= p < l1.len() ==> #[trigger] lcnt(l2[p]@, kk)
            == lcnt(l1[p]@, kk) + if route_spec(m, pshift, kk) == p { seq_sum(s1, f_one(c, kk as int)) } else { 0 },
    ensures lc_step(l1, ck, cs, cu, l2, ck, cs, cu, c, m, pshift, s1),
{
    assert forall|p: int, kk: i64| 0 <= p < l1.len() implies
        (#[trigger] lcnt(l2[p]@, kk) + cpcnt(ck, cu, m, pshift, p, kk) > 0)
            == (lcnt(l1[p]@, kk) + cpcnt(ck, cu, m, pshift, p, kk) > 0
                || (route_spec(m, pshift, kk) == p && seq_sum(s1, f_one(c, kk as int)) > 0)) by {
        lemma_lcnt_nonneg(l1[p]@, kk);
        lemma_ccnt_nonneg(ck, cu, kk);
        lemma_one_nonneg(c, kk as int, s1);
    }
    assert forall|p: int, kk: i64| 0 <= p < l1.len() implies #[trigger] lsum(l2[p]@, kk) + cpart(ck, cs, cu, m, pshift, p, kk)
        == lsum(l1[p]@, kk) + cpart(ck, cs, cu, m, pshift, p, kk)
        + if route_spec(m, pshift, kk) == p { seq_sum(s1, f_key(c, kk as int)) } else { 0 } by {}
}

/// Moves every used combiner cell to its route's list: the lists then hold the rows `[lo, hi)` alone.
pub fn flush_comb(Ghost(c): Ghost<Cols>, Ghost(w): Ghost<DayWindow>, m: &KeyMap, pshift: u32,
    lists: &mut Vec<Vec<(i64, i64)>>, ck: &Vec<i64>, cs: &Vec<i64>, cu: &mut Vec<bool>, Ghost(lo): Ghost<int>,
    Ghost(hi): Ghost<int>) -> (ok: bool)
    requires
        1 <= pshift <= 30,
        match *m { KeyMap::Hash { rbits, .. } => rbits <= 16, _ => true },
        lc_ok(old(lists)@, ck@, cs@, old(cu)@, c, w, *m, pshift, lo, hi),
    ensures
        ok ==> lists_ok(final(lists)@, c, w, *m, pshift, lo, hi),
{
    let ghost mm = *m;
    let mut i: usize = 0;
    while i < COMB_CELLS
        invariant
            1 <= pshift <= 30,
            match mm { KeyMap::Hash { rbits, .. } => rbits <= 16, _ => true },
            mm == *m,
            i <= COMB_CELLS,
            lc_ok(lists@, ck@, cs@, cu@, c, w, mm, pshift, lo, hi),
            forall|x: int| 0 <= x < i ==> !#[trigger] cu@[x],
        decreases COMB_CELLS - i,
    {
        if cu[i] {
            let k2 = ck[i];
            let s2 = cs[i];
            let p2 = match route(m, pshift, k2) {
                Some(p2) => p2,
                None => return false,
            };
            let ghost bl = lists@;
            let ghost bu = cu@;
            lists[p2].push((k2, s2));
            cu[i] = false;
            proof {
                let ii = i as int;
                assert forall|q: int, kk: i64| #![trigger lsum(lists@[q]@, kk)] #![trigger lcnt(lists@[q]@, kk)] 0 <= q < bl.len() implies {
                    &&& lsum(lists@[q]@, kk) + cpart(ck@, cs@, cu@, mm, pshift, q, kk)
                        == lsum(bl[q]@, kk) + cpart(ck@, cs@, bu, mm, pshift, q, kk)
                    &&& (lcnt(lists@[q]@, kk) + cpcnt(ck@, cu@, mm, pshift, q, kk) > 0)
                        == (lcnt(bl[q]@, kk) + cpcnt(ck@, bu, mm, pshift, q, kk) > 0)
                } by {
                    lemma_cell_update(ck@, cs@, bu, ck@, cs@, cu@, ii, kk);
                    lemma_ccnt_nonneg(ck@, bu, kk);
                    lemma_lcnt_nonneg(bl[q]@, kk);
                    if q == p2 as int {
                        lemma_list_push(bl[q]@, (k2, s2), kk);
                    } else {
                        assert(lists@[q] == bl[q]);
                    }
                }
                assert forall|x: int| 0 <= x < COMB_CELLS && #[trigger] cu@[x] implies
                    0 <= route_spec(mm, pshift, ck@[x]) < nparts(mm, pshift) by {
                    assert(bu[x]);
                }
            }
        }
        i = i + 1;
    }
    proof {
        assert forall|kk: i64| #![trigger csum(ck@, cs@, cu@, kk)] #![trigger ccnt(ck@, cu@, kk)] true implies csum(ck@, cs@, cu@, kk) == 0
            && ccnt(ck@, cu@, kk) == 0 by {
            lemma_range_sum_zero(0, COMB_CELLS as int, c_sumf(ck@, cs@, cu@, kk));
            lemma_range_sum_zero(0, COMB_CELLS as int, c_cntf(ck@, cu@, kk));
        }
        assert forall|q: int, kk: i64| 0 <= q < lists@.len() implies #[trigger] lsum(lists@[q]@, kk)
            == if route_spec(mm, pshift, kk) == q { gs(c, w, kk as int, lo, hi) } else { 0 } by {
            assert(csum(ck@, cs@, cu@, kk) == 0);
            assert(lsum(lists@[q]@, kk) + cpart(ck@, cs@, cu@, mm, pshift, q, kk)
                == if route_spec(mm, pshift, kk) == q { gs(c, w, kk as int, lo, hi) } else { 0 });
        }
        assert forall|q: int, kk: i64| 0 <= q < lists@.len() implies (#[trigger] lcnt(lists@[q]@, kk) > 0)
            == (route_spec(mm, pshift, kk) == q && gc(c, w, kk as int, lo, hi) > 0) by {
            assert(ccnt(ck@, cu@, kk) == 0);
            assert((lcnt(lists@[q]@, kk) + cpcnt(ck@, cu@, mm, pshift, q, kk) > 0)
                == (route_spec(mm, pshift, kk) == q && gc(c, w, kk as int, lo, hi) > 0));
        }
    }
    true
}

/// List-mode phase 1 over the rows `[lo, hi)` (every list empty and every combiner cell free on entry). A block
/// goes through the combiner unless an earlier block found few repeated keys there (then the next `COMB_SKIP` blocks
/// are pushed directly); at the end the combiner's cells move to the lists.
pub fn scan_lists(c: &Cols, w: DayWindow, blo: u32, span: u32, m: &KeyMap, pshift: u32, lo: usize, hi: usize,
    lists: &mut Vec<Vec<(i64, i64)>>, sel: &mut Vec<u32>, kb: &mut Vec<i64>, tb: &mut Vec<i64>, ck: &mut Vec<i64>,
    cs: &mut Vec<i64>, cu: &mut Vec<bool>) -> (ok: bool)
    requires
        cols_wf(*c),
        test_ok(w, blo, span),
        1 <= pshift <= 30,
        match *m { KeyMap::Hash { rbits, .. } => rbits <= 16, _ => true },
        lo <= hi <= c.n,
        old(lists)@.len() == nparts(*m, pshift),
        forall|p: int| 0 <= p < old(lists)@.len() ==> (#[trigger] old(lists)@[p])@.len() == 0,
        old(sel)@.len() >= BLOCK_ROWS,
        old(kb)@.len() >= BLOCK_ROWS,
        old(tb)@.len() >= BLOCK_ROWS,
        old(ck)@.len() == COMB_CELLS,
        old(cs)@.len() == COMB_CELLS,
        old(cu)@.len() == COMB_CELLS,
        forall|i: int| 0 <= i < COMB_CELLS ==> !#[trigger] old(cu)@[i],
    ensures
        ok ==> lists_ok(final(lists)@, *c, w, *m, pshift, lo as int, hi as int),
        ok ==> terms_ok(*c, w, lo as int, hi as int),
{
    let ghost p = p_ship(*c, w);
    let ghost g = q_spec(qb_of(w));
    let ghost np = nparts(*m, pshift);
    let ghost mm = *m;
    proof {
        assert forall|kk: i64| #![trigger csum(ck@, cs@, cu@, kk)] #![trigger ccnt(ck@, cu@, kk)] true implies csum(ck@, cs@, cu@, kk) == 0
            && ccnt(ck@, cu@, kk) == 0 by {
            lemma_range_sum_zero(0, COMB_CELLS as int, c_sumf(ck@, cs@, cu@, kk));
            lemma_range_sum_zero(0, COMB_CELLS as int, c_cntf(ck@, cu@, kk));
        }
        assert forall|q: int, kk: i64| #![trigger lsum(lists@[q]@, kk)] #![trigger lcnt(lists@[q]@, kk)] 0 <= q < lists@.len() implies {
            &&& lsum(lists@[q]@, kk) + cpart(ck@, cs@, cu@, mm, pshift, q, kk)
                == if route_spec(mm, pshift, kk) == q { gs(*c, w, kk as int, lo as int, lo as int) } else { 0 }
            &&& (lcnt(lists@[q]@, kk) + cpcnt(ck@, cu@, mm, pshift, q, kk) > 0)
                == (route_spec(mm, pshift, kk) == q && gc(*c, w, kk as int, lo as int, lo as int) > 0)
        } by {
            lemma_gs_empty(*c, w, kk as int, lo as int);
            assert(csum(ck@, cs@, cu@, kk) == 0 && ccnt(ck@, cu@, kk) == 0);
        }
        assert forall|kk: i64| #[trigger] gc(*c, w, kk as int, lo as int, lo as int) > 0 implies
            0 <= route_spec(mm, pshift, kk) < np by {
            lemma_gs_empty(*c, w, kk as int, lo as int);
        }
    }
    let mut skip: usize = 0;
    let mut start: usize = lo;
    while start < hi
        invariant
            cols_wf(*c),
            test_ok(w, blo, span),
            1 <= pshift <= 30,
            match mm { KeyMap::Hash { rbits, .. } => rbits <= 16, _ => true },
            mm == *m,
            np == nparts(mm, pshift),
            lo <= start <= hi <= c.n,
            sel@.len() >= BLOCK_ROWS,
            kb@.len() >= BLOCK_ROWS,
            tb@.len() >= BLOCK_ROWS,
            p == p_ship(*c, w),
            g == q_spec(qb_of(w)),
            lc_ok(lists@, ck@, cs@, cu@, *c, w, mm, pshift, lo as int, start as int),
            terms_ok(*c, w, lo as int, start as int),
        decreases hi - start,
    {
        let end = if hi - start > BLOCK_ROWS { start + BLOCK_ROWS } else { hi };
        let k = select_ship(c, w, blo, span, start, end, sel);
        let ghost s1 = range_filter(start as int, end as int, p);
        proof {
            lemma_range_filter_bounds(start as int, end as int, p);
            assert forall|t: int| 0 <= t < s1.len() implies 0 <= #[trigger] s1[t] < c.n && p(s1[t]) by {
                lemma_range_filter_members(start as int, end as int, p, t);
            }
        }
        let stride = pass_count(k, end - start);
        if !gather_terms(c, start, k, sel, Ghost(s1), stride, kb, tb) {
            return false;
        }
        let ghost l0 = lists@;
        let ghost ck0 = ck@;
        let ghost cs0 = cs@;
        let ghost cu0 = cu@;
        if skip > 0 {
            if !push_listed(Ghost(*c), m, pshift, k, kb, tb, Ghost(s1), lists) {
                return false;
            }
            proof {
                lemma_listed_step(l0, lists@, ck@, cs@, cu@, *c, mm, pshift, s1);
            }
            skip = skip - 1;
        } else {
            let (ok, hits) = push_combined(Ghost(*c), m, pshift, k, kb, tb, Ghost(s1), lists, ck, cs, cu);
            if !ok {
                return false;
            }
            if hits < k / COMB_MIN_HIT {
                skip = COMB_SKIP;
            }
        }
        proof {
            assert(lc_step(l0, ck0, cs0, cu0, lists@, ck@, cs@, cu@, *c, mm, pshift, s1));
            assert forall|q: int, kk: i64| #![trigger lsum(lists@[q]@, kk)] #![trigger lcnt(lists@[q]@, kk)] 0 <= q < lists@.len() implies {
                &&& lsum(lists@[q]@, kk) + cpart(ck@, cs@, cu@, mm, pshift, q, kk)
                    == if route_spec(mm, pshift, kk) == q { gs(*c, w, kk as int, lo as int, end as int) } else { 0 }
                &&& (lcnt(lists@[q]@, kk) + cpcnt(ck@, cu@, mm, pshift, q, kk) > 0)
                    == (route_spec(mm, pshift, kk) == q && gc(*c, w, kk as int, lo as int, end as int) > 0)
            } by {
                let ki = kk as int;
                lemma_sum_range_filter(start as int, end as int, p, f_key(*c, ki));
                lemma_sum_range_filter(start as int, end as int, p, f_one(*c, ki));
                lemma_gs_range(*c, w, ki, start as int, end as int);
                lemma_gc_range(*c, w, ki, start as int, end as int);
                lemma_gs_split(*c, w, ki, lo as int, start as int, end as int);
                lemma_lcnt_nonneg(l0[q]@, kk);
                lemma_ccnt_nonneg(ck0, cu0, kk);
                lemma_one_nonneg(*c, ki, s1);
                assert(lsum(lists@[q]@, kk) + cpart(ck@, cs@, cu@, mm, pshift, q, kk)
                    == lsum(l0[q]@, kk) + cpart(ck0, cs0, cu0, mm, pshift, q, kk)
                    + if route_spec(mm, pshift, kk) == q { seq_sum(s1, f_key(*c, ki)) } else { 0 });
                assert((lcnt(lists@[q]@, kk) + cpcnt(ck@, cu@, mm, pshift, q, kk) > 0)
                    == (lcnt(l0[q]@, kk) + cpcnt(ck0, cu0, mm, pshift, q, kk) > 0
                        || (route_spec(mm, pshift, kk) == q && seq_sum(s1, f_one(*c, ki)) > 0)));
            }
            assert forall|kk: i64| #[trigger] gc(*c, w, kk as int, lo as int, end as int) > 0 implies
                0 <= route_spec(mm, pshift, kk) < np by {
                let ki = kk as int;
                lemma_gs_split(*c, w, ki, lo as int, start as int, end as int);
                if gc(*c, w, ki, start as int, end as int) > 0 {
                    lemma_gc_range(*c, w, ki, start as int, end as int);
                    lemma_sum_range_filter(start as int, end as int, p, f_one(*c, ki));
                    lemma_one_witness(*c, ki, s1);
                    let t = choose|t: int| 0 <= t < s1.len() && c.supp@[s1[t]] as int == ki;
                    assert(i64::MIN <= rev(*c, s1[t]) <= i64::MAX);
                    assert(0 <= route_spec(mm, pshift, c.supp@[s1[t]]) < np);
                    assert(c.supp@[s1[t]] == kk);
                }
            }
            assert forall|r: int| lo <= r < end && #[trigger] p(r) implies i64::MIN <= rev(*c, r) <= i64::MAX by {
                if r >= start {
                    lemma_range_filter_has(start as int, end as int, p, r);
                    let t = choose|t: int| 0 <= t < s1.len() && s1[t] == r;
                    assert(i64::MIN <= rev(*c, s1[t]) <= i64::MAX);
                }
            }
        }
        start = end;
    }
    flush_comb(Ghost(*c), Ghost(w), m, pshift, lists, ck, cs, cu, Ghost(lo as int), Ghost(hi as int))
}

/// A positive indicator sum has a row of that key.
pub proof fn lemma_one_witness(c: Cols, k: int, l: Seq<int>)
    requires seq_sum(l, f_one(c, k)) > 0,
    ensures exists|t: int| 0 <= t < l.len() && c.supp@[l[t]] as int == k,
    decreases l.len(),
{
    if l.len() > 0 {
        let d = l.drop_last();
        assert(l == d.push(l.last()));
        lemma_seq_sum_push(d, l.last(), f_one(c, k));
        if c.supp@[l.last()] as int != k {
            lemma_one_witness(c, k, d);
            let t = choose|t: int| 0 <= t < d.len() && c.supp@[d[t]] as int == k;
            assert(l[t] == d[t]);
        } else {
            assert(l[l.len() - 1] == l.last());
        }
    }
}

// ------------------------------------------------------------------------------------------------ phase 1 task

/// A phase-1 output: success, the dense table (dense mode) or the route lists (list mode).
pub struct PartOut {
    pub ok: bool,
    pub vals: Vec<i64>,
    pub his: Vec<i64>,
    pub seen: Vec<bool>,
    pub lists: Vec<Vec<(i64, i64)>>,
}

/// What a phase-1 output holds about its rows `[lo, hi)`.
pub open spec fn part_ok(o: PartOut, dense: bool, c: Cols, w: DayWindow, m: KeyMap, pshift: u32, lo: int, hi: int) -> bool {
    &&& o.ok ==> terms_ok(c, w, lo, hi)
    &&& o.ok && dense ==> o.vals@.len() == nslots(m) && table_ok(o.vals@, o.his@, o.seen@, c, w, m, 0, lo, hi)
        && keyed_ok(c, w, m, lo, hi)
    &&& o.ok && !dense ==> lists_ok(o.lists@, c, w, m, pshift, lo, hi)
}

/// Phase 1 of one row range.
pub struct PartTask {
    pub c: Cols,
    pub w: DayWindow,
    pub blo: u32,
    pub span: u32,
    pub map: Arc<KeyMap>,
    pub keys: Ghost<Seq<i64>>,
    pub lo: usize,
    pub hi: usize,
    pub dense: bool,
    pub pshift: u32,
}

impl WorkerTask for PartTask {
    type Output = PartOut;

    open spec fn pre(&self) -> bool {
        &&& cols_wf(self.c)
        &&& test_ok(self.w, self.blo, self.span)
        &&& map_wf(*self.map, self.keys@)
        &&& 1 <= self.pshift <= 30
        &&& self.lo <= self.hi <= self.c.n
    }

    open spec fn post(&self, out: PartOut) -> bool {
        part_ok(out, self.dense, self.c, self.w, *self.map, self.pshift, self.lo as int, self.hi as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: PartOut) {
        run_part(&self.c, self.w, self.blo, self.span, &*self.map, self.keys, self.lo, self.hi, self.dense, self.pshift)
    }
}

/// Phase 1 of the rows `[lo, hi)` (the body of `PartTask`, also run on the calling thread by the serial path).
pub fn run_part(c: &Cols, w: DayWindow, blo: u32, span: u32, m: &KeyMap, Ghost(keys): Ghost<Seq<i64>>, lo: usize,
    hi: usize, dense: bool, pshift: u32) -> (out: PartOut)
    requires cols_wf(*c), test_ok(w, blo, span), map_wf(*m, keys), 1 <= pshift <= 30, lo <= hi <= c.n,
    ensures part_ok(out, dense, *c, w, *m, pshift, lo as int, hi as int),
{
    let mut sel = vec![0u32; BLOCK_ROWS];
    if dense {
        let ns = slot_count(m, Ghost(keys));
        let mut vals = zeros_i64(ns);
        let mut his: Vec<i64> = Vec::new();
        let mut seen = falses(ns);
        let mut kb = vec![0i64; BLOCK_ROWS];
        let mut terms = vec![0i64; BLOCK_ROWS];
        let ok = scan_range(c, w, blo, span, m, Ghost(keys), lo, hi, &mut vals, &mut his, &mut seen, &mut sel, &mut kb, &mut terms);
        PartOut { ok, vals, his, seen, lists: Vec::new() }
    } else {
        let np = part_count(m, pshift, Ghost(keys));
        let mut lists: Vec<Vec<(i64, i64)>> = Vec::with_capacity(np);
        let mut p: usize = 0;
        while p < np
            invariant p <= np, lists@.len() == p, forall|q: int| 0 <= q < p ==> (#[trigger] lists@[q])@.len() == 0,
            decreases np - p,
        {
            lists.push(Vec::new());
            p = p + 1;
        }
        let mut kb = vec![0i64; BLOCK_ROWS];
        let mut tb = vec![0i64; BLOCK_ROWS];
        let mut ck = vec![0i64; COMB_CELLS];
        let mut cs = vec![0i64; COMB_CELLS];
        let mut cu = vec![false; COMB_CELLS];
        proof {
            assert forall|i: int| 0 <= i < COMB_CELLS implies !#[trigger] cu@[i] by {
                assert(vstd::pervasive::cloned(false, cu@[i]));
            }
        }
        let ok = scan_lists(c, w, blo, span, m, pshift, lo, hi, &mut lists, &mut sel, &mut kb, &mut tb, &mut ck, &mut cs,
            &mut cu);
        PartOut { ok, vals: Vec::new(), his: Vec::new(), seen: Vec::new(), lists }
    }
}

/// `x / 2^e <= x / 2` for `e >= 1`.
pub proof fn lemma_half(x: int, e: u32)
    requires 0 <= x, 1 <= e <= 30,
    ensures x / pow2(e as nat) <= x / 2,
{
    vstd::arithmetic::power2::lemma2_to64();
    if e > 1 {
        vstd::arithmetic::power2::lemma_pow2_strictly_increases(1, e as nat);
    }
    vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(x, 2, pow2(e as nat));
}

/// The slots of a map.
pub fn slot_count(m: &KeyMap, Ghost(keys): Ghost<Seq<i64>>) -> (n: usize)
    requires map_wf(*m, keys),
    ensures n as int == nslots(*m),
{
    match m {
        KeyMap::Ident { ns, .. } => *ns,
        KeyMap::Direct { span, .. } => *span,
        KeyMap::Hash { rbits, lbits, .. } => {
            proof {
                vstd::arithmetic::power2::lemma_pow2_adds(*rbits as nat, *lbits as nat);
            }
            pow2_exec(*rbits + *lbits)
        },
    }
}

/// The routes of a map.
pub fn part_count(m: &KeyMap, pshift: u32, Ghost(keys): Ghost<Seq<i64>>) -> (n: usize)
    requires map_wf(*m, keys), 1 <= pshift <= 30,
    ensures n as int == nparts(*m, pshift),
{
    match m {
        KeyMap::Ident { ns, .. } => {
            proof { lemma_half(*ns as int, pshift); }
            shr_u(*ns, pshift) + 1
        },
        KeyMap::Direct { span, .. } => {
            proof { lemma_half(*span as int, pshift); }
            shr_u(*span, pshift) + 1
        },
        KeyMap::Hash { rbits, .. } => {
            pow2_exec(*rbits)
        },
    }
}

/// `n` zeros.
pub fn zeros_i64(n: usize) -> (v: Vec<i64>)
    ensures v@.len() == n, forall|i: int| 0 <= i < n ==> #[trigger] v@[i] == 0i64,
{
    let v = vec![0i64; n];
    proof {
        assert forall|i: int| 0 <= i < n implies #[trigger] v@[i] == 0i64 by {
            assert(vstd::pervasive::cloned(0i64, v@[i]));
        }
    }
    v
}

/// `n` zeros.
pub fn zeros_i128(n: usize) -> (v: Vec<i128>)
    ensures v@.len() == n, forall|i: int| 0 <= i < n ==> #[trigger] v@[i] == 0i128,
{
    let v = vec![0i128; n];
    proof {
        assert forall|i: int| 0 <= i < n implies #[trigger] v@[i] == 0i128 by {
            assert(vstd::pervasive::cloned(0i128, v@[i]));
        }
    }
    v
}

/// Slot `j` of the two-word table (`t`, `h`) as one `i128` (`None` only for a high word of `i64::MIN`).
pub fn wide_at(t: &Vec<i64>, h: &Vec<i64>, j: usize) -> (r: Option<i128>)
    requires j < t@.len(), h@.len() == 0 || h@.len() == t@.len(),
    ensures r matches Some(x) ==> x as int == wv(t@, h@, j as int),
    no_unwind
{
    if h.len() == 0 {
        Some(t[j] as i128)
    } else {
        let hj = h[j];
        if hj == i64::MIN {
            return None;
        }
        let x = (hj as i128) * 0x1_0000_0000_0000_0000i128 + t[j] as i128;
        Some(x)
    }
}

/// The two-word table (`t`, `h`) as `i128` values, slot by slot (`None` only for a high word of `i64::MIN`).
pub fn widen(t: &Vec<i64>, h: &Vec<i64>) -> (r: Option<Vec<i128>>)
    requires h@.len() == 0 || h@.len() == t@.len(),
    ensures r matches Some(v) ==> v@.len() == t@.len() && forall|j: int| 0 <= j < t@.len() ==> #[trigger] v@[j] as int == wv(t@, h@, j),
{
    let mut v: Vec<i128> = Vec::with_capacity(t.len());
    let mut j: usize = 0;
    while j < t.len()
        invariant
            h@.len() == 0 || h@.len() == t@.len(),
            j <= t@.len(), v@.len() == j, forall|q: int| 0 <= q < j ==> #[trigger] v@[q] as int == wv(t@, h@, q),
        decreases t@.len() - j,
    {
        match wide_at(t, h, j) {
            Some(x) => v.push(x),
            None => return None,
        }
        j = j + 1;
    }
    Some(v)
}

/// A two-word table widened slot by slot holds the same SUMs.
pub proof fn lemma_widen_ok(t: Seq<i64>, h: Seq<i64>, v: Seq<i128>, seen: Seq<bool>, c: Cols, w: DayWindow, m: KeyMap,
    a: int, lo: int, hi: int)
    requires
        table_ok(t, h, seen, c, w, m, a, lo, hi),
        v.len() == t.len(),
        forall|j: int| 0 <= j < t.len() ==> #[trigger] v[j] as int == wv(t, h, j),
    ensures mtable_ok(v, seen, c, w, m, a, lo, hi),
{
    assert forall|j: int| 0 <= j < v.len() implies match #[trigger] slot_key(m, a + j) {
        Some(k) => v[j] as int == gs(c, w, k as int, lo, hi) && seen[j] == (gc(c, w, k as int, lo, hi) > 0),
        None => v[j] == 0 && !seen[j],
    } by {
        assert(v[j] as int == wv(t, h, j));
    }
}

/// `n` falses.
pub fn falses(n: usize) -> (v: Vec<bool>)
    ensures v@.len() == n, forall|i: int| 0 <= i < n ==> !#[trigger] v@[i],
{
    let v = vec![false; n];
    proof {
        assert forall|i: int| 0 <= i < n implies !#[trigger] v@[i] by {
            assert(vstd::pervasive::cloned(false, v@[i]));
        }
    }
    v
}

// ------------------------------------------------------------------------------------------------ phase 2

/// The phase-1 outputs of the ranges `bounds`.
pub open spec fn parts_ok(outs: Seq<PartOut>, bounds: Seq<usize>, dense: bool, c: Cols, w: DayWindow, m: KeyMap,
    pshift: u32) -> bool {
    &&& cuts_ok(bounds, c.n as int)
    &&& outs.len() + 1 == bounds.len()
    &&& forall|t: int| 0 <= t < outs.len() ==> (#[trigger] outs[t]).ok
    &&& forall|t: int| 0 <= t < outs.len() ==> part_ok(#[trigger] outs[t], dense, c, w, m, pshift,
            bounds[t] as int, bounds[t + 1] as int)
}

/// Every key routed to `p` that has a row has a slot.
pub open spec fn routes_keyed(c: Cols, w: DayWindow, m: KeyMap, pshift: u32, p: int) -> bool {
    forall|k: i64| route_spec(m, pshift, k) == p && #[trigger] gc(c, w, k as int, 0, c.n as int) > 0 ==> has_slot(m, k)
}

/// The slot of a key routed to `p` lies in route `p`'s slots, and a slot of route `p` holds a key routed to `p`.
pub proof fn lemma_slot_route(m: KeyMap, keys: Seq<i64>, pshift: u32, p: int, s: int)
    requires
        map_wf(m, keys),
        1 <= pshift <= 30,
        0 <= p < nparts(m, pshift),
        part_lo(m, pshift, p) <= s < part_lo(m, pshift, p + 1),
        slot_key(m, s) is Some,
    ensures route_spec(m, pshift, slot_key(m, s)->Some_0) == p,
{
    match m {
        KeyMap::Ident { base, ns } => {
            let wd = pow2(pshift as nat);
            vstd::arithmetic::power2::lemma_pow2_pos(pshift as nat);
            assert(keys[s] as int == base as int + s);
            assert((p + 1) * wd == p * wd + wd) by (nonlinear_arith);
            lemma_route_cell(s, wd, p, ns as int);
        },
        KeyMap::Direct { lo, span, sbits, segs } => {
            let wd = pow2(pshift as nat);
            vstd::arithmetic::power2::lemma_pow2_pos(pshift as nat);
            assert((p + 1) * wd == p * wd + wd) by (nonlinear_arith);
            lemma_route_cell(s, wd, p, span as int);
            lemma_slots(m, keys);
            let l = pow2(sbits as nat);
            vstd::arithmetic::power2::lemma_pow2_pos(sbits as nat);
            lemma_cell_of(s, l, segs@.len() as int);
            let g = s / l;
            assert(seg_ok(segs@[g]@, g * l, lo as int, keys));
            let k = slot_key(m, s)->Some_0;
            assert(keys[slot_row(m, s)] == k);
            assert(keys[slot_row(m, s)] as int == lo as int + g * l + s % l);
            assert(k as int == lo as int + s);
        },
        KeyMap::Hash { rbits, lbits, regions } => {
            let l = pow2(lbits as nat);
            vstd::arithmetic::power2::lemma_pow2_pos(lbits as nat);
            vstd::arithmetic::power2::lemma_pow2_pos(rbits as nat);
            assert((p + 1) * l == p * l + l) by (nonlinear_arith);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(s, l, p, s - p * l);
            assert(region_ok(regions@[p]@, p, rbits, keys));
        },
    }
}

/// A slot `s` of route `p`'s slot range `[min(p * wd, n), min((p + 1) * wd, n))` has `s / wd == p`.
pub proof fn lemma_route_cell(s: int, wd: int, p: int, n: int)
    requires
        wd >= 1, p >= 0,
        (p + 1) * wd == p * wd + wd,
        (if p * wd < n { p * wd } else { n }) <= s < (if (p + 1) * wd < n { (p + 1) * wd } else { n }),
    ensures s / wd == p,
{
    assert(p * wd <= s);
    assert(s < (p + 1) * wd);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(s, wd, p, s - p * wd);
}

/// `nparts` routes' slot ranges are contained in the slots, in order.
pub proof fn lemma_part_lo(m: KeyMap, pshift: u32, p: int)
    requires 0 <= p, 1 <= pshift <= 30,
    ensures
        0 <= part_lo(m, pshift, p) <= part_lo(m, pshift, p + 1),
        p + 1 <= nparts(m, pshift) ==> part_lo(m, pshift, p + 1) <= nslots(m),
        part_lo(m, pshift, 0) == 0,
        part_lo(m, pshift, nparts(m, pshift)) == nslots(m),
{
    let wd = pow2(pshift as nat);
    vstd::arithmetic::power2::lemma_pow2_pos(pshift as nat);
    assert(p * wd <= (p + 1) * wd) by (nonlinear_arith) requires wd >= 1, p >= 0;
    assert(0 <= p * wd) by (nonlinear_arith) requires wd >= 1, p >= 0;
    assert(0 * wd == 0);
    match m {
        KeyMap::Ident { ns, .. } => {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(ns as int, wd);
            vstd::arithmetic::div_mod::lemma_mod_bound(ns as int, wd);
            let np = ns as int / wd + 1;
            let nsi = ns as int;
            assert(np * wd > nsi) by (nonlinear_arith) requires nsi == wd * (np - 1) + nsi % wd, nsi % wd < wd;
        },
        KeyMap::Direct { span, .. } => {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(span as int, wd);
            vstd::arithmetic::div_mod::lemma_mod_bound(span as int, wd);
            let np = span as int / wd + 1;
            let spi = span as int;
            assert(np * wd > spi) by (nonlinear_arith) requires spi == wd * (np - 1) + spi % wd, spi % wd < wd;
        },
        KeyMap::Hash { rbits, lbits, .. } => {
            let l = pow2(lbits as nat);
            vstd::arithmetic::power2::lemma_pow2_pos(lbits as nat);
            assert(p * l <= (p + 1) * l) by (nonlinear_arith) requires l >= 1, p >= 0;
            assert(0 <= p * l) by (nonlinear_arith) requires l >= 1, p >= 0;
            assert(0 * l == 0);
            if p + 1 <= nparts(m, pshift) {
                assert((p + 1) * l <= pow2(rbits as nat) * l) by (nonlinear_arith)
                    requires p + 1 <= pow2(rbits as nat), l >= 1;
            }
        },
    }
}

/// The dense tables of the ranges `bounds` (all slots each).
pub open spec fn dense_ok(outs: Seq<PartOut>, bounds: Seq<usize>, c: Cols, w: DayWindow, m: KeyMap) -> bool {
    &&& cuts_ok(bounds, c.n as int)
    &&& outs.len() + 1 == bounds.len()
    &&& forall|t: int| 0 <= t < outs.len() ==> (#[trigger] outs[t]).vals@.len() == nslots(m)
        && table_ok(outs[t].vals@, outs[t].his@, outs[t].seen@, c, w, m, 0, bounds[t] as int, bounds[t + 1] as int)
}

/// Dense-mode phase 2 of slots `[a, b)`: the sums over the ranges' tables.
pub fn merge_dense(outs: &Vec<PartOut>, a: usize, b: usize, vals: &mut Vec<i128>, seen: &mut Vec<bool>,
    Ghost(bounds): Ghost<Seq<usize>>, Ghost(c): Ghost<Cols>, Ghost(w): Ghost<DayWindow>, Ghost(m): Ghost<KeyMap>) -> (ok: bool)
    requires
        a <= b <= nslots(m),
        dense_ok(outs@, bounds, c, w, m),
        old(vals)@.len() == b - a,
        old(seen)@.len() == b - a,
        forall|j: int| 0 <= j < b - a ==> #[trigger] old(vals)@[j] == 0i128 && !old(seen)@[j],
    ensures
        final(vals)@.len() == b - a,
        final(seen)@.len() == b - a,
        ok ==> mtable_ok(final(vals)@, final(seen)@, c, w, m, a as int, 0, c.n as int),
    no_unwind
{
    let ghost g = q_spec(qb_of(w));
    proof {
        assert forall|j: int| 0 <= j < b - a implies match #[trigger] slot_key(m, a + j) {
            Some(k) => vals@[j] as int == gs(c, w, k as int, 0, 0) && seen@[j] == (gc(c, w, k as int, 0, 0) > 0),
            None => vals@[j] == 0 && !seen@[j],
        } by {
            if let Some(k) = slot_key(m, a + j) {
                lemma_gs_empty(c, w, k as int, 0);
            }
        }
    }
    let mut t: usize = 0;
    while t < outs.len()
        invariant
            a <= b <= nslots(m),
            dense_ok(outs@, bounds, c, w, m),
            g == q_spec(qb_of(w)),
            vals@.len() == b - a,
            seen@.len() == b - a,
            t <= outs@.len(),
            mtable_ok(vals@, seen@, c, w, m, a as int, 0, bounds[t as int] as int),
        decreases outs@.len() - t,
    {
        let o = &outs[t];
        let ghost (lo, hi) = (bounds[t as int] as int, bounds[t + 1] as int);
        proof {
            assert(bounds[t as int] <= bounds[t + 1]);
            lemma_bounds_mono(bounds, c.n as int, t as int);
            lemma_bounds_mono(bounds, c.n as int, t + 1);
        }
        let mut s: usize = a;
        while s < b
            invariant
                a <= s <= b <= nslots(m),
                o.vals@.len() == nslots(m),
                table_ok(o.vals@, o.his@, o.seen@, c, w, m, 0, lo, hi),
                0 <= lo <= hi <= c.n,
                g == q_spec(qb_of(w)),
                vals@.len() == b - a,
                seen@.len() == b - a,
                forall|j: int| 0 <= j < b - a ==> match #[trigger] slot_key(m, a + j) {
                    Some(k) => vals@[j] as int == gs(c, w, k as int, 0, if j < s - a { hi } else { lo })
                        && seen@[j] == (gc(c, w, k as int, 0, if j < s - a { hi } else { lo }) > 0),
                    None => vals@[j] == 0 && !seen@[j],
                },
            decreases b - s,
        {
            let x = match wide_at(&o.vals, &o.his, s) {
                Some(x) => x,
                None => return false,
            };
            let cur = vals[s - a];
            if (x > 0 && cur > i128::MAX - x) || (x < 0 && cur < i128::MIN - x) {
                return false;
            }
            let ghost before_v = vals@;
            let ghost before_f = seen@;
            vals[s - a] = cur + x;
            if o.seen[s] {
                seen[s - a] = true;
            }
            proof {
                assert(0 + s == s);
                assert(a + (s - a) == s);
                match slot_key(m, s as int) {
                    Some(k) => {
                        lemma_gs_split(c, w, k as int, 0, lo, hi);
                    },
                    None => {},
                }
                assert forall|j: int| 0 <= j < b - a implies match #[trigger] slot_key(m, a + j) {
                    Some(k) => vals@[j] as int == gs(c, w, k as int, 0, if j < s + 1 - a { hi } else { lo })
                        && seen@[j] == (gc(c, w, k as int, 0, if j < s + 1 - a { hi } else { lo }) > 0),
                    None => vals@[j] == 0 && !seen@[j],
                } by {
                    if j != s - a {
                        assert(vals@[j] == before_v[j]);
                        assert(seen@[j] == before_f[j]);
                    }
                }
            }
            s = s + 1;
        }
        t = t + 1;
    }
    proof {
        assert(bounds[outs@.len() as int] == c.n);
    }
    true
}

/// The terms of key `k` in route `p`'s lists of the first `t` outputs.
pub open spec fn tsum(outs: Seq<PartOut>, p: int, k: i64, t: int) -> int
    decreases t,
{
    if t <= 0 { 0 } else { tsum(outs, p, k, t - 1) + lsum(outs[t - 1].lists@[p]@, k) }
}

/// The entries of key `k` in route `p`'s lists of the first `t` outputs.
pub open spec fn tcnt(outs: Seq<PartOut>, p: int, k: i64, t: int) -> int
    decreases t,
{
    if t <= 0 { 0 } else { tcnt(outs, p, k, t - 1) + lcnt(outs[t - 1].lists@[p]@, k) }
}

/// The lists of the ranges `bounds`.
pub open spec fn lists_all_ok(outs: Seq<PartOut>, bounds: Seq<usize>, c: Cols, w: DayWindow, m: KeyMap, pshift: u32) -> bool {
    &&& cuts_ok(bounds, c.n as int)
    &&& outs.len() + 1 == bounds.len()
    &&& forall|t: int| 0 <= t < outs.len() ==>
        lists_ok((#[trigger] outs[t]).lists@, c, w, m, pshift, bounds[t] as int, bounds[t + 1] as int)
}

/// Route `p`'s lists of the first `t` outputs hold the SUM and presence of every key routed to `p` over the rows
/// `[0, bounds[t])`.
pub proof fn lemma_tsum(outs: Seq<PartOut>, bounds: Seq<usize>, c: Cols, w: DayWindow, m: KeyMap, pshift: u32,
    p: int, k: i64, t: int)
    requires lists_all_ok(outs, bounds, c, w, m, pshift), 0 <= p < nparts(m, pshift), 0 <= t <= outs.len(),
    ensures
        tsum(outs, p, k, t) == if route_spec(m, pshift, k) == p { gs(c, w, k as int, 0, bounds[t] as int) } else { 0 },
        (tcnt(outs, p, k, t) > 0) == (route_spec(m, pshift, k) == p && gc(c, w, k as int, 0, bounds[t] as int) > 0),
        tcnt(outs, p, k, t) >= 0,
    decreases t,
{
    let g = q_spec(qb_of(w));
    if t == 0 {
        lemma_gs_empty(c, w, k as int, 0);
    } else {
        lemma_tsum(outs, bounds, c, w, m, pshift, p, k, t - 1);
        assert(lists_ok(outs[t - 1].lists@, c, w, m, pshift, bounds[t - 1] as int, bounds[t] as int));
        assert(bounds[t - 1] <= bounds[t]);
        lemma_bounds_mono(bounds, c.n as int, t);
        lemma_lcnt_nonneg(outs[t - 1].lists@[p]@, k);
        lemma_bounds_mono(bounds, c.n as int, t - 1);
        lemma_gs_split(c, w, k as int, 0, bounds[t - 1] as int, bounds[t] as int);
    }
}

/// Entry counts are not negative.
pub proof fn lemma_tcnt_nonneg(outs: Seq<PartOut>, p: int, k: i64, t: int)
    ensures tcnt(outs, p, k, t) >= 0,
    decreases t,
{
    if t > 0 {
        lemma_tcnt_nonneg(outs, p, k, t - 1);
        lemma_lcnt_nonneg(outs[t - 1].lists@[p]@, k);
    }
}

/// Boundaries lie in `[0, n]`.
pub proof fn lemma_bounds_mono(bounds: Seq<usize>, n: int, t: int)
    requires cuts_ok(bounds, n), 0 <= t < bounds.len(),
    ensures 0 <= bounds[t] <= n,
    decreases bounds.len() - t,
{
    if t < bounds.len() - 1 {
        lemma_bounds_mono(bounds, n, t + 1);
        assert(bounds[t] <= bounds[t + 1]);
    }
}

/// Route `p`'s lists of every phase-1 output, in output order.
pub open spec fn bundle_ok(b: Seq<Vec<(i64, i64)>>, go: Seq<PartOut>, p: int) -> bool {
    &&& b.len() == go.len()
    &&& forall|t: int| 0 <= t < b.len() ==> #[trigger] b[t] == go[t].lists@[p]
}

/// The outputs' route lists regrouped by route, by moves only (no entry is copied): `r[i]` holds route
/// `np - 1 - i`'s lists in output order, so popping `r` yields route 0 first. Each merge task then owns, and frees,
/// its route's lists.
pub fn transpose_lists(outs: Vec<PartOut>, np: usize) -> (r: Vec<Vec<Vec<(i64, i64)>>>)
    requires forall|t: int| 0 <= t < outs@.len() ==> (#[trigger] outs@[t]).lists@.len() == np,
    ensures
        r@.len() == np,
        forall|i: int| 0 <= i < np ==> bundle_ok((#[trigger] r@[i])@, outs@, np - 1 - i),
{
    let ghost go = outs@;
    let nt = outs.len();
    let mut outs = outs;
    let mut rev: Vec<PartOut> = Vec::with_capacity(nt);
    while outs.len() > 0
        invariant
            outs@.len() + rev@.len() == nt, nt == go.len(),
            outs@ == go.take(outs@.len() as int),
            forall|i: int| 0 <= i < rev@.len() ==> #[trigger] rev@[i] == go[nt - 1 - i],
        decreases outs@.len(),
    {
        let ghost l0 = outs@.len();
        let o = outs.pop().unwrap();
        proof {
            assert(o == go[l0 - 1]);
            assert(outs@ =~= go.take(l0 - 1));
        }
        rev.push(o);
    }
    let mut rb: Vec<Vec<Vec<(i64, i64)>>> = Vec::with_capacity(np);
    let mut q: usize = 0;
    while q < np
        invariant q <= np, rb@.len() == q, forall|u: int| 0 <= u < q ==> (#[trigger] rb@[u])@.len() == 0,
        decreases np - q,
    {
        rb.push(Vec::with_capacity(nt));
        q = q + 1;
    }
    let mut t: usize = 0;
    while t < nt
        invariant
            t <= nt, nt == go.len(), rev@.len() == nt - t, rb@.len() == np,
            forall|i: int| 0 <= i < rev@.len() ==> #[trigger] rev@[i] == go[nt - 1 - i],
            forall|u: int| 0 <= u < go.len() ==> (#[trigger] go[u]).lists@.len() == np,
            forall|p: int| 0 <= p < np ==> (#[trigger] rb@[p])@.len() == t,
            forall|p: int, u: int| 0 <= p < np && 0 <= u < t ==> (#[trigger] rb@[p]@[u]) == go[u].lists@[p],
        decreases nt - t,
    {
        let o = rev.pop().unwrap();
        proof {
            assert(o == go[t as int]);
        }
        let mut ls = o.lists;
        let mut p: usize = np;
        while p > 0
            invariant
                p <= np, t < nt, rb@.len() == np,
                ls@ == go[t as int].lists@.take(p as int),
                go[t as int].lists@.len() == np,
                forall|x: int| 0 <= x < p ==> (#[trigger] rb@[x])@.len() == t,
                forall|x: int| p <= x < np ==> (#[trigger] rb@[x])@.len() == t + 1,
                forall|x: int, u: int| 0 <= x < np && 0 <= u < t ==> (#[trigger] rb@[x]@[u]) == go[u].lists@[x],
                forall|x: int| p <= x < np ==> (#[trigger] rb@[x])@[t as int] == go[t as int].lists@[x],
            decreases p,
        {
            let ghost r0 = rb@;
            let l = ls.pop().unwrap();
            p = p - 1;
            proof {
                assert(l == go[t as int].lists@[p as int]);
                assert(ls@ =~= go[t as int].lists@.take(p as int));
            }
            rb[p].push(l);
            proof {
                assert forall|x: int, u: int| 0 <= x < np && 0 <= u < t implies (#[trigger] rb@[x]@[u]) == go[u].lists@[x] by {
                    if x != p {
                        assert(rb@[x] == r0[x]);
                    } else {
                        assert(rb@[x]@ == r0[x]@.push(l));
                    }
                }
                assert forall|x: int| p <= x < np implies (#[trigger] rb@[x])@[t as int] == go[t as int].lists@[x] by {
                    if x != p {
                        assert(rb@[x] == r0[x]);
                    } else {
                        assert(rb@[x]@ == r0[x]@.push(l));
                    }
                }
                assert forall|x: int| 0 <= x < p implies (#[trigger] rb@[x])@.len() == t by {
                    assert(rb@[x] == r0[x]);
                }
                assert forall|x: int| p <= x < np implies (#[trigger] rb@[x])@.len() == t + 1 by {
                    if x != p {
                        assert(rb@[x] == r0[x]);
                    }
                }
            }
        }
        t = t + 1;
    }
    proof {
        assert forall|p: int| 0 <= p < rb@.len() implies bundle_ok((#[trigger] rb@[p])@, go, p) by {
            assert forall|u: int| 0 <= u < rb@[p]@.len() implies #[trigger] rb@[p]@[u] == go[u].lists@[p] by {}
        }
    }
    let mut r: Vec<Vec<Vec<(i64, i64)>>> = Vec::with_capacity(np);
    while rb.len() > 0
        invariant
            rb@.len() + r@.len() == np, nt == go.len(),
            forall|p: int| 0 <= p < rb@.len() ==> bundle_ok((#[trigger] rb@[p])@, go, p),
            forall|i: int| 0 <= i < r@.len() ==> bundle_ok((#[trigger] r@[i])@, go, np - 1 - i),
        decreases rb@.len(),
    {
        let ghost l0 = rb@.len();
        let b = rb.pop().unwrap();
        proof {
            assert(bundle_ok(b@, go, l0 - 1));
        }
        r.push(b);
    }
    r
}

/// List-mode phase 2 of route `p` (slots `[a, b)`): every entry's key looked up and its term added to its slot.
pub fn merge_lists(bundle: &Vec<Vec<(i64, i64)>>, Ghost(go): Ghost<Seq<PartOut>>, m: &KeyMap, Ghost(keys): Ghost<Seq<i64>>, p: usize, a: usize, b: usize,
    vals: &mut Vec<i128>, seen: &mut Vec<bool>, Ghost(bounds): Ghost<Seq<usize>>, Ghost(c): Ghost<Cols>,
    Ghost(w): Ghost<DayWindow>, Ghost(pshift): Ghost<u32>) -> (ok: bool)
    requires
        map_wf(*m, keys),
        1 <= pshift <= 30,
        p < nparts(*m, pshift),
        a == part_lo(*m, pshift, p as int),
        b == part_lo(*m, pshift, p + 1),
        a <= b <= nslots(*m),
        lists_all_ok(go, bounds, c, w, *m, pshift),
        bundle_ok(bundle@, go, p as int),
        old(vals)@.len() == b - a,
        old(seen)@.len() == b - a,
        forall|j: int| 0 <= j < b - a ==> #[trigger] old(vals)@[j] == 0i128 && !old(seen)@[j],
    ensures
        final(vals)@.len() == b - a,
        final(seen)@.len() == b - a,
        ok ==> mtable_ok(final(vals)@, final(seen)@, c, w, *m, a as int, 0, c.n as int),
        ok ==> routes_keyed(c, w, *m, pshift, p as int),
    no_unwind
{
    let ghost mm = *m;
    let ghost nt = go.len() as int;
    proof {
        lemma_slots(mm, keys);
    }
    let mut t: usize = 0;
    while t < bundle.len()
        invariant
            map_wf(*m, keys),
            mm == *m,
            nt == go.len(),
            bundle_ok(bundle@, go, p as int),
            1 <= pshift <= 30,
            p < nparts(mm, pshift),
            a == part_lo(mm, pshift, p as int),
            b == part_lo(mm, pshift, p + 1),
            a <= b <= nslots(mm),
            lists_all_ok(go, bounds, c, w, mm, pshift),
            vals@.len() == b - a,
            seen@.len() == b - a,
            t <= nt,
            forall|s: int, u: int| 0 <= s < nslots(mm) && 0 <= u < nslots(mm) && (#[trigger] slot_key(mm, s)) is Some
                && #[trigger] slot_key(mm, u) == slot_key(mm, s) ==> s == u,
            forall|j: int| 0 <= j < b - a ==> match #[trigger] slot_key(mm, a + j) {
                Some(k) => vals@[j] as int == tsum(go, p as int, k, t as int) && seen@[j] == (tcnt(go, p as int, k, t as int) > 0),
                None => vals@[j] == 0 && !seen@[j],
            },
            forall|k: i64| #[trigger] tcnt(go, p as int, k, t as int) > 0 ==> has_slot(mm, k),
        decreases nt - t,
    {
        let l = &bundle[t];
        proof {
            assert(lists_ok(go[t as int].lists@, c, w, mm, pshift, bounds[t as int] as int, bounds[t + 1] as int));
            assert forall|j: int| 0 <= j < b - a implies match #[trigger] slot_key(mm, a + j) {
                Some(k) => vals@[j] as int == tsum(go, p as int, k, t as int) + lsum(l@.take(0), k)
                    && seen@[j] == (tcnt(go, p as int, k, t as int) + lcnt(l@.take(0), k) > 0),
                None => vals@[j] == 0 && !seen@[j],
            } by {
                assert(l@.take(0) =~= Seq::<(i64, i64)>::empty());
            }
            assert forall|k: i64| #[trigger] tcnt(go, p as int, k, t as int) + lcnt(l@.take(0), k) > 0 implies has_slot(mm, k) by {
                assert(l@.take(0) =~= Seq::<(i64, i64)>::empty());
            }
            assert forall|k: i64| #[trigger] tcnt(go, p as int, k, t as int) >= 0 by {
                lemma_tcnt_nonneg(go, p as int, k, t as int);
            }
        }
        let mut q: usize = 0;
        while q < l.len()
            invariant
                map_wf(*m, keys),
                mm == *m,
                a <= b <= nslots(mm),
                vals@.len() == b - a,
                seen@.len() == b - a,
                q <= l@.len(),
                t < nt,
                *l == go[t as int].lists@[p as int],
                forall|s: int, u: int| 0 <= s < nslots(mm) && 0 <= u < nslots(mm) && (#[trigger] slot_key(mm, s)) is Some
                    && #[trigger] slot_key(mm, u) == slot_key(mm, s) ==> s == u,
                forall|j: int| 0 <= j < b - a ==> match #[trigger] slot_key(mm, a + j) {
                    Some(k) => vals@[j] as int == tsum(go, p as int, k, t as int) + lsum(l@.take(q as int), k)
                        && seen@[j] == (tcnt(go, p as int, k, t as int) + lcnt(l@.take(q as int), k) > 0),
                    None => vals@[j] == 0 && !seen@[j],
                },
                forall|k: i64| #[trigger] tcnt(go, p as int, k, t as int) + lcnt(l@.take(q as int), k) > 0 ==> has_slot(mm, k),
                forall|k: i64| #[trigger] tcnt(go, p as int, k, t as int) >= 0,
            decreases l@.len() - q,
        {
            let (key, x0) = l[q];
            let x = x0 as i128;
            let s = match find(m, key, Ghost(keys)) {
                Some(s) => s,
                None => return false,
            };
            if s < a || s >= b {
                return false;
            }
            let cur = vals[s - a];
            if (x > 0 && cur > i128::MAX - x) || (x < 0 && cur < i128::MIN - x) {
                return false;
            }
            let ghost before_v = vals@;
            let ghost before_f = seen@;
            vals[s - a] = cur + x;
            seen[s - a] = true;
            proof {
                assert(a + (s - a) == s);
                assert forall|kk: i64| #![trigger lsum(l@.take(q + 1), kk)] #![trigger lcnt(l@.take(q + 1), kk)] true implies
                    lsum(l@.take(q + 1), kk) == lsum(l@.take(q as int), kk) + if key == kk { x as int } else { 0 }
                    && lcnt(l@.take(q + 1), kk) == lcnt(l@.take(q as int), kk) + if key == kk { 1int } else { 0int } by {
                    lemma_list_take(l@, q as int, kk);
                    lemma_lcnt_nonneg(l@.take(q as int), kk);
                }
                assert forall|j: int| 0 <= j < b - a implies match #[trigger] slot_key(mm, a + j) {
                    Some(k) => vals@[j] as int == tsum(go, p as int, k, t as int) + lsum(l@.take(q + 1), k)
                        && seen@[j] == (tcnt(go, p as int, k, t as int) + lcnt(l@.take(q + 1), k) > 0),
                    None => vals@[j] == 0 && !seen@[j],
                } by {
                    lemma_list_take(l@, q as int, slot_key(mm, a + j).unwrap_or(0i64));
                    if j != s - a {
                        assert(vals@[j] == before_v[j]);
                        assert(seen@[j] == before_f[j]);
                        if let Some(k) = slot_key(mm, a + j) {
                            assert(k != key);
                        }
                    } else {
                        lemma_lcnt_nonneg(l@.take(q as int), key);
                    }
                }
                assert forall|k: i64| #[trigger] tcnt(go, p as int, k, t as int) + lcnt(l@.take(q + 1), k) > 0 implies has_slot(mm, k) by {
                    lemma_list_take(l@, q as int, k);
                    if k == key {
                        assert(slot_key(mm, s as int) == Some(key));
                    }
                }
            }
            q = q + 1;
        }
        proof {
            assert(l@.take(l@.len() as int) =~= l@);
            assert forall|j: int| 0 <= j < b - a implies match #[trigger] slot_key(mm, a + j) {
                Some(k) => vals@[j] as int == tsum(go, p as int, k, t + 1) && seen@[j] == (tcnt(go, p as int, k, t + 1) > 0),
                None => vals@[j] == 0 && !seen@[j],
            } by {
                if let Some(k) = slot_key(mm, a + j) {
                    assert(tsum(go, p as int, k, t + 1) == tsum(go, p as int, k, t as int) + lsum(l@, k));
                    assert(tcnt(go, p as int, k, t + 1) == tcnt(go, p as int, k, t as int) + lcnt(l@, k));
                }
            }
            assert forall|k: i64| #[trigger] tcnt(go, p as int, k, t + 1) > 0 implies has_slot(mm, k) by {
                assert(tcnt(go, p as int, k, t + 1) == tcnt(go, p as int, k, t as int) + lcnt(l@, k));
                assert(tcnt(go, p as int, k, t as int) + lcnt(l@.take(l@.len() as int), k) > 0);
            }
        }
        t = t + 1;
    }
    proof {
        assert forall|j: int| 0 <= j < b - a implies match #[trigger] slot_key(mm, a + j) {
            Some(k) => vals@[j] as int == gs(c, w, k as int, 0, c.n as int) && seen@[j] == (gc(c, w, k as int, 0, c.n as int) > 0),
            None => vals@[j] == 0 && !seen@[j],
        } by {
            if let Some(k) = slot_key(mm, a + j) {
                lemma_slot_route(mm, keys, pshift, p as int, a + j);
                lemma_tsum(go, bounds, c, w, mm, pshift, p as int, k, nt);
            }
        }
        assert forall|k: i64| route_spec(mm, pshift, k) == p && #[trigger] gc(c, w, k as int, 0, c.n as int) > 0 implies has_slot(mm, k) by {
            lemma_tsum(go, bounds, c, w, mm, pshift, p as int, k, nt);
        }
    }
    true
}

/// The largest value over the set flags of a table (`found`: some flag is set; 0 otherwise).
pub fn table_best(vals: &Vec<i128>, seen: &Vec<bool>) -> (r: (bool, i128))
    requires vals@.len() == seen@.len(),
    ensures
        r.0 == exists|j: int| 0 <= j < vals@.len() && #[trigger] seen@[j],
        r.0 ==> forall|j: int| 0 <= j < vals@.len() && #[trigger] seen@[j] ==> vals@[j] <= r.1,
        r.0 ==> exists|j: int| 0 <= j < vals@.len() && #[trigger] seen@[j] && vals@[j] == r.1,
        !r.0 ==> r.1 == 0,
    no_unwind
{
    let mut found = false;
    let mut best: i128 = 0;
    let mut j: usize = 0;
    while j < vals.len()
        invariant
            vals@.len() == seen@.len(),
            j <= vals@.len(),
            found == exists|u: int| 0 <= u < j && #[trigger] seen@[u],
            found ==> forall|u: int| 0 <= u < j && #[trigger] seen@[u] ==> vals@[u] <= best,
            found ==> exists|u: int| 0 <= u < j && #[trigger] seen@[u] && vals@[u] == best,
            !found ==> best == 0,
        decreases vals@.len() - j,
    {
        if seen[j] && (!found || vals[j] > best) {
            best = vals[j];
            found = true;
        }
        j = j + 1;
    }
    (found, best)
}

/// Phase 2 of one slot range as a task.
pub struct MergeTask {
    pub outs: Arc<Vec<PartOut>>,
    pub lists: Vec<Vec<(i64, i64)>>,
    pub go: Ghost<Seq<PartOut>>,
    pub map: Arc<KeyMap>,
    pub keys: Ghost<Seq<i64>>,
    pub bounds: Ghost<Seq<usize>>,
    pub dense: bool,
    pub p: usize,
    pub a: usize,
    pub b: usize,
    pub c: Ghost<Cols>,
    pub w: Ghost<DayWindow>,
    pub pshift: u32,
}

/// A phase-2 output: the merged table of slots `[a, a + vals.len())`, its best, success.
pub struct MergeOut {
    pub ok: bool,
    pub a: usize,
    pub vals: Vec<i128>,
    pub seen: Vec<bool>,
    pub found: bool,
    pub best: i128,
}

/// What a merged table holds: the slots' SUMs and presence over all rows, and its best.
pub open spec fn merged_ok(o: MergeOut, c: Cols, w: DayWindow, m: KeyMap) -> bool {
    &&& mtable_ok(o.vals@, o.seen@, c, w, m, o.a as int, 0, c.n as int)
    &&& o.found == exists|j: int| 0 <= j < o.vals@.len() && #[trigger] o.seen@[j]
    &&& o.found ==> forall|j: int| 0 <= j < o.vals@.len() && #[trigger] o.seen@[j] ==> o.vals@[j] <= o.best
    &&& o.found ==> exists|j: int| 0 <= j < o.vals@.len() && #[trigger] o.seen@[j] && o.vals@[j] == o.best
}

impl WorkerTask for MergeTask {
    type Output = MergeOut;

    open spec fn pre(&self) -> bool {
        &&& parts_ok(self.go@, self.bounds@, self.dense, self.c@, self.w@, *self.map, self.pshift)
        &&& self.dense ==> self.outs@ == self.go@
        &&& !self.dense ==> bundle_ok(self.lists@, self.go@, self.p as int)
        &&& map_wf(*self.map, self.keys@)
        &&& 1 <= self.pshift <= 30
        &&& self.a <= self.b <= nslots(*self.map)
        &&& !self.dense ==> self.p < nparts(*self.map, self.pshift)
            && self.a == part_lo(*self.map, self.pshift, self.p as int)
            && self.b == part_lo(*self.map, self.pshift, self.p + 1)
    }

    open spec fn post(&self, out: MergeOut) -> bool {
        &&& out.a == self.a
        &&& out.vals@.len() == self.b - self.a
        &&& out.ok ==> merged_ok(out, self.c@, self.w@, *self.map)
        &&& out.ok && !self.dense ==> routes_keyed(self.c@, self.w@, *self.map, self.pshift, self.p as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.a as u64, self.b as u64)
    }

    fn run(self) -> (out: MergeOut) {
        run_merge(&*self.outs, &self.lists, self.go, &*self.map, self.keys, self.dense, self.p, self.a, self.b, self.bounds,
            self.c, self.w, Ghost(self.pshift))
    }
}

/// Phase 2 of slots `[a, b)` (the body of `MergeTask`, also run on the calling thread by the serial path).
pub fn run_merge(outs: &Vec<PartOut>, bundle: &Vec<Vec<(i64, i64)>>, Ghost(go): Ghost<Seq<PartOut>>, m: &KeyMap,
    Ghost(keys): Ghost<Seq<i64>>, dense: bool, p: usize, a: usize, b: usize, Ghost(bounds): Ghost<Seq<usize>>,
    Ghost(c): Ghost<Cols>, Ghost(w): Ghost<DayWindow>, Ghost(pshift): Ghost<u32>) -> (out: MergeOut)
    requires
        map_wf(*m, keys),
        1 <= pshift <= 30,
        a <= b <= nslots(*m),
        parts_ok(go, bounds, dense, c, w, *m, pshift),
        dense ==> outs@ == go,
        !dense ==> bundle_ok(bundle@, go, p as int),
        !dense ==> p < nparts(*m, pshift) && a == part_lo(*m, pshift, p as int) && b == part_lo(*m, pshift, p + 1),
    ensures
        out.a == a,
        out.vals@.len() == b - a,
        out.ok ==> merged_ok(out, c, w, *m),
        out.ok && !dense ==> routes_keyed(c, w, *m, pshift, p as int),
{
    let mut vals = zeros_i128(b - a);
    let mut seen = falses(b - a);
    proof {
        assert forall|t: int| 0 <= t < go.len() implies part_ok(#[trigger] go[t], dense, c, w, *m, pshift,
            bounds[t] as int, bounds[t + 1] as int) && go[t].ok by {}
    }
    let ok: bool;
    if dense {
        proof {
            assert(dense_ok(go, bounds, c, w, *m));
        }
        ok = merge_dense(outs, a, b, &mut vals, &mut seen, Ghost(bounds), Ghost(c), Ghost(w), Ghost(*m));
    } else {
        proof {
            assert(lists_all_ok(go, bounds, c, w, *m, pshift));
        }
        ok = merge_lists(bundle, Ghost(go), m, Ghost(keys), p, a, b, &mut vals, &mut seen, Ghost(bounds), Ghost(c), Ghost(w), Ghost(pshift));
    }
    let (found, best) = table_best(&vals, &seen);
    let out = MergeOut { ok, a, vals, seen, found, best };
    proof {
        if ok {
            assert(mtable_ok(out.vals@, out.seen@, c, w, *m, out.a as int, 0, c.n as int));
        }
    }
    out
}

} // verus!
