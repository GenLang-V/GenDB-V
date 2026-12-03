//! The qualification of each hit row and the result totals: a hit row qualifies when its quantity is below the
//! subquery's value of its part key (`joined::below`), and the result is the number and price sum of the
//! qualifying rows (`f_cnt`/`f_price`, as range sums over the lineitem rows). The tests themselves run per slot
//! bucket (`agg`).
use vstd::prelude::*;
use crate::spec::ast::Literal;
use crate::gendb_entry::stores::StoresView;
use crate::agent::tables::*;
use crate::agent::sub::*;
use crate::agent::joined::*;
use crate::agent::avgcmp::*;
use crate::agent::keys::*;
use crate::agent::common::selection::*;

verus! {

// ------------------------------------------------------------------------------------------------ per-row terms

/// The terms of a hit row: 1 / its price coefficient when its quantity is below its key's subquery value.
pub open spec fn fcnt(sv: StoresView) -> spec_fn(int) -> int {
    |l: int| if below(sv, l_qty(sv)[l] as int, l_pkey(sv)[l] as int) { 1int } else { 0int }
}
pub open spec fn fprice(sv: StoresView) -> spec_fn(int) -> int {
    |l: int| if below(sv, l_qty(sv)[l] as int, l_pkey(sv)[l] as int) { l_price(sv)[l] as int } else { 0int }
}

/// The comparison with the subquery's value of a non-empty key is the AVG comparison of its totals.
pub proof fn lemma_below_avg(sv: StoresView, q: int, k: int)
    requires kcnt(sv, k) > 0,
    ensures below(sv, q, k) == below_avg(q, ksum(sv, k), kcnt(sv, k)),
{
}

// ------------------------------------------------------------------------------------------------ the totals

/// The totals over the listed rows are the result totals `body::tot`.
pub proof fn lemma_final_tot(keys: Seq<i64>, srows: Seq<int>, sv: StoresView, ps: Seq<Literal>)
    requires keys_ok(keys, srows, sv, ps), keys_unique(p_key(sv)),
    ensures
        seq_sum(range_filter(0, n_l(sv) as int, inrow(keys, sv)), fprice(sv)) == range_sum(0, n_l(sv) as int, f_price(sv, ps)),
        seq_sum(range_filter(0, n_l(sv) as int, inrow(keys, sv)), fcnt(sv)) == range_sum(0, n_l(sv) as int, f_cnt(sv, ps)),
{
    let nl = n_l(sv) as int;
    let p = inrow(keys, sv);
    lemma_sum_range_filter(0, nl, p, fprice(sv));
    lemma_sum_range_filter(0, nl, p, fcnt(sv));
    assert forall|l: int| 0 <= l < nl implies #[trigger] guard(p, fprice(sv))(l) == f_price(sv, ps)(l) by {
        lemma_inrow_insel(keys, srows, sv, ps, l);
    }
    assert forall|l: int| 0 <= l < nl implies #[trigger] guard(p, fcnt(sv))(l) == f_cnt(sv, ps)(l) by {
        lemma_inrow_insel(keys, srows, sv, ps, l);
    }
    lemma_range_sum_ext(0, nl, guard(p, fprice(sv)), f_price(sv, ps));
    lemma_range_sum_ext(0, nl, guard(p, fcnt(sv)), f_cnt(sv, ps));
}

} // verus!
