//! The customer totals as sums over lineitem rows (for the hash path, which sends each `R` line straight to its
//! customer).
//!
//! `hitc(a, i)`: lineitem row `i` is an `R` row of some order in the window that customer row `a` collects. Because
//! `o_orderkey` is unique, a line has at most one such order, so summing over the lines (`rsum(fval(a), 0, n_l)`)
//! regroups the per-order sums of `normal::csum` (`lemma_exchange`); the same for the weight `|value| + 1`, which is
//! the absolute mass plus the count (`ctabs + ctcnt`).
use vstd::prelude::*;
use crate::gendb_entry::stores::StoresView;
use crate::spec::numeric::abs;
use crate::agent::cols::*;
use crate::agent::normal::*;
use crate::agent::common::filter_sum::*;

verus! {

/// Lineitem row `i` is an `R` row of an order `j < jn` in the window collected by customer row `a`.
pub open spec fn hitj(sv: StoresView, dlo: int, dhi: int, a: int, i: int, jn: int) -> bool {
    is_r(sv, i) && exists|j: int| 0 <= j < jn && #[trigger] cmatch(sv, dlo, dhi, a, j) && ok(sv)[j] == lk(sv)[i]
}

/// Lineitem row `i` is an `R` row of an order in the window collected by customer row `a`.
pub open spec fn hitc(sv: StoresView, dlo: int, dhi: int, a: int, i: int) -> bool { hitj(sv, dlo, dhi, a, i, n_o(sv)) }

/// A line's value term for customer `a` (restricted to the orders below `jn`).
pub open spec fn fvalj(sv: StoresView, dlo: int, dhi: int, a: int, jn: int) -> spec_fn(int) -> int {
    |i: int| if hitj(sv, dlo, dhi, a, i, jn) { lval(sv, i) } else { 0 }
}

pub open spec fn fwtj(sv: StoresView, dlo: int, dhi: int, a: int, jn: int) -> spec_fn(int) -> int {
    |i: int| if hitj(sv, dlo, dhi, a, i, jn) { abs(lval(sv, i)) + 1 } else { 0 }
}

pub open spec fn fval(sv: StoresView, dlo: int, dhi: int, a: int) -> spec_fn(int) -> int { fvalj(sv, dlo, dhi, a, n_o(sv)) }

pub open spec fn fwt(sv: StoresView, dlo: int, dhi: int, a: int) -> spec_fn(int) -> int { fwtj(sv, dlo, dhi, a, n_o(sv)) }

/// A key's line terms.
pub open spec fn kval(sv: StoresView, k: int) -> spec_fn(int) -> int { |i: int| if lhit(sv, k, i) { lval(sv, i) } else { 0 } }

pub open spec fn kwt(sv: StoresView, k: int) -> spec_fn(int) -> int { |i: int| if lhit(sv, k, i) { abs(lval(sv, i)) + 1 } else { 0 } }

/// `rsum` of a pointwise sum.
proof fn lemma_rsum_add(f: spec_fn(int) -> int, g: spec_fn(int) -> int, h: spec_fn(int) -> int, lo: int, hi: int)
    requires forall|i: int| lo <= i < hi ==> #[trigger] h(i) == f(i) + g(i),
    ensures rsum(h, lo, hi) == rsum(f, lo, hi) + rsum(g, lo, hi),
    decreases hi - lo,
{
    if hi > lo { lemma_rsum_add(f, g, h, lo, hi - 1); }
}

/// `rsum` of a term that is `f` under a fixed condition and 0 otherwise.
proof fn lemma_rsum_cond(f: spec_fn(int) -> int, g: spec_fn(int) -> int, c: bool, lo: int, hi: int)
    requires forall|i: int| lo <= i < hi ==> #[trigger] g(i) == if c { f(i) } else { 0 },
    ensures rsum(g, lo, hi) == if c { rsum(f, lo, hi) } else { 0 },
    decreases hi - lo,
{
    if hi > lo { lemma_rsum_cond(f, g, c, lo, hi - 1); }
}

proof fn lemma_ksum_rsum(sv: StoresView, k: int, hi: int)
    requires hi >= 0,
    ensures
        rsum(kval(sv, k), 0, hi) == ksum(sv, k, 0, hi),
        rsum(kwt(sv, k), 0, hi) == kabs(sv, k, 0, hi) + kcnt(sv, k, 0, hi),
    decreases hi,
{
    if hi > 0 { lemma_ksum_rsum(sv, k, hi - 1); }
}

/// The regrouping over the orders below `jn` (see the module header).
proof fn lemma_exchange_j(sv: StoresView, dlo: int, dhi: int, a: int, jn: int)
    requires keys_unique(ok(sv)), 0 <= jn <= n_o(sv), ok(sv).len() == n_o(sv),
    ensures
        rsum(fvalj(sv, dlo, dhi, a, jn), 0, n_l(sv)) == csum(sv, dlo, dhi, a, 0, jn),
        rsum(fwtj(sv, dlo, dhi, a, jn), 0, n_l(sv)) == cabs(sv, dlo, dhi, a, 0, jn) + ccnt(sv, dlo, dhi, a, 0, jn),
    decreases jn,
{
    let nl = n_l(sv);
    if jn == 0 {
        assert forall|i: int| 0 <= i < nl implies #[trigger] fvalj(sv, dlo, dhi, a, 0)(i) == 0 by {}
        assert forall|i: int| 0 <= i < nl implies #[trigger] fwtj(sv, dlo, dhi, a, 0)(i) == 0 by {}
        lemma_rsum_zero(fvalj(sv, dlo, dhi, a, 0), 0, nl);
        lemma_rsum_zero(fwtj(sv, dlo, dhi, a, 0), 0, nl);
    } else {
        let j0 = jn - 1;
        lemma_exchange_j(sv, dlo, dhi, a, j0);
        let k = ok(sv)[j0] as int;
        let c = cmatch(sv, dlo, dhi, a, j0);
        let gv = |i: int| if c && lhit(sv, k, i) { lval(sv, i) } else { 0 };
        let gw = |i: int| if c && lhit(sv, k, i) { abs(lval(sv, i)) + 1 } else { 0 };
        // a line hits order j0 or an earlier order, never both (o_orderkey is unique)
        assert forall|i: int| 0 <= i < nl implies
            #[trigger] fvalj(sv, dlo, dhi, a, jn)(i) == fvalj(sv, dlo, dhi, a, j0)(i) + gv(i)
            && fwtj(sv, dlo, dhi, a, jn)(i) == fwtj(sv, dlo, dhi, a, j0)(i) + gw(i) by {
            if hitj(sv, dlo, dhi, a, i, j0) && c && lhit(sv, k, i) {
                let j = choose|j: int| 0 <= j < j0 && #[trigger] cmatch(sv, dlo, dhi, a, j) && ok(sv)[j] == lk(sv)[i];
                assert(ok(sv)[j] == ok(sv)[j0]);
            }
            if hitj(sv, dlo, dhi, a, i, jn) && !hitj(sv, dlo, dhi, a, i, j0) {
                let j = choose|j: int| 0 <= j < jn && #[trigger] cmatch(sv, dlo, dhi, a, j) && ok(sv)[j] == lk(sv)[i];
                assert(j == j0);
            }
            if hitj(sv, dlo, dhi, a, i, j0) {
                let j = choose|j: int| 0 <= j < j0 && #[trigger] cmatch(sv, dlo, dhi, a, j) && ok(sv)[j] == lk(sv)[i];
                assert(hitj(sv, dlo, dhi, a, i, jn));
            }
            if c && lhit(sv, k, i) {
                assert(cmatch(sv, dlo, dhi, a, j0) && ok(sv)[j0] == lk(sv)[i]);
                assert(hitj(sv, dlo, dhi, a, i, jn));
            }
        }
        lemma_rsum_add(fvalj(sv, dlo, dhi, a, j0), gv, fvalj(sv, dlo, dhi, a, jn), 0, nl);
        lemma_rsum_add(fwtj(sv, dlo, dhi, a, j0), gw, fwtj(sv, dlo, dhi, a, jn), 0, nl);
        assert forall|i: int| 0 <= i < nl implies #[trigger] gv(i) == if c { kval(sv, k)(i) } else { 0 } by {}
        assert forall|i: int| 0 <= i < nl implies #[trigger] gw(i) == if c { kwt(sv, k)(i) } else { 0 } by {}
        lemma_rsum_cond(kval(sv, k), gv, c, 0, nl);
        lemma_rsum_cond(kwt(sv, k), gw, c, 0, nl);
        lemma_ksum_rsum(sv, k, nl);
    }
}

/// Customer `a`'s total and weight as sums over the lineitem rows.
pub proof fn lemma_exchange(sv: StoresView, dlo: int, dhi: int, a: int)
    requires keys_unique(ok(sv)), ok(sv).len() == n_o(sv),
    ensures
        rsum(fval(sv, dlo, dhi, a), 0, n_l(sv)) == ctot(sv, dlo, dhi, a),
        rsum(fwt(sv, dlo, dhi, a), 0, n_l(sv)) == ctabs(sv, dlo, dhi, a) + ctcnt(sv, dlo, dhi, a),
{
    lemma_exchange_j(sv, dlo, dhi, a, n_o(sv));
}

/// A line hits at most one customer row (`o_orderkey` and `c_custkey` are unique).
pub proof fn lemma_hit_unique(sv: StoresView, dlo: int, dhi: int, a: int, b: int, i: int)
    requires
        keys_unique(ok(sv)), keys_unique(ck(sv)), 0 <= a < n_c(sv), 0 <= b < n_c(sv),
        hitc(sv, dlo, dhi, a, i), hitc(sv, dlo, dhi, b, i),
    ensures a == b,
{
    let ja = choose|j: int| 0 <= j < n_o(sv) && #[trigger] cmatch(sv, dlo, dhi, a, j) && ok(sv)[j] == lk(sv)[i];
    let jb = choose|j: int| 0 <= j < n_o(sv) && #[trigger] cmatch(sv, dlo, dhi, b, j) && ok(sv)[j] == lk(sv)[i];
    assert(ja == jb);
    assert(ck(sv)[a] == ck(sv)[b]);
}

} // verus!
