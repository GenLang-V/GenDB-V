//! The keys of the selected part rows (`joined::sel`), in part-row order (slot `s` is the `s`-th selected part row
//! `srows[s]`), as the part pass (`parts`) collects them; `common::keyset::keyset_build` makes the key set.
//!
//! The part key column is duplicate-free, so the listed keys are distinct, and a lineitem row's part key is
//! listed exactly when the row joins a selected part (`lemma_inrow_insel`).
use vstd::prelude::*;
use crate::spec::ast::Literal;
use crate::gendb_entry::stores::StoresView;
use crate::agent::tables::*;
use crate::agent::joined::*;
use crate::agent::common::selection::*;
use crate::agent::common::keyset::*;

verus! {

/// Row `r` is a selected part row.
pub open spec fn selr(sv: StoresView, ps: Seq<Literal>) -> spec_fn(int) -> bool {
    |r: int| 0 <= r < n_p(sv) && sel(sv, ps, r)
}

/// `keys` lists the keys of the selected part rows `srows` (all of them, ascending).
pub open spec fn keys_ok(keys: Seq<i64>, srows: Seq<int>, sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& srows == range_filter(0, n_p(sv) as int, selr(sv, ps))
    &&& keys.len() == srows.len()
    &&& forall|s: int| 0 <= s < keys.len() ==> #[trigger] keys[s] == p_key(sv)[srows[s]]
}

/// Lineitem row `l`'s part key is listed.
pub open spec fn inrow(keys: Seq<i64>, sv: StoresView) -> spec_fn(int) -> bool {
    |l: int| contains_key(keys, l_pkey(sv)[l])
}

/// The listed keys are distinct.
pub proof fn lemma_keys_distinct(keys: Seq<i64>, srows: Seq<int>, sv: StoresView, ps: Seq<Literal>)
    requires keys_ok(keys, srows, sv, ps), keys_unique(p_key(sv)),
    ensures forall|s: int, t: int| 0 <= s < keys.len() && 0 <= t < keys.len() && #[trigger] keys[s] == #[trigger] keys[t] ==> s == t,
{
    lemma_range_filter_members(0, n_p(sv) as int, selr(sv, ps));
    assert forall|s: int, t: int| 0 <= s < keys.len() && 0 <= t < keys.len() && #[trigger] keys[s] == #[trigger] keys[t] implies s == t by {
        if s < t {
            assert(srows[s] < srows[t]);
        } else if t < s {
            assert(srows[t] < srows[s]);
        }
    }
}

/// A lineitem row's part key is listed exactly when the row joins a selected part.
pub proof fn lemma_inrow_insel(keys: Seq<i64>, srows: Seq<int>, sv: StoresView, ps: Seq<Literal>, l: int)
    requires keys_ok(keys, srows, sv, ps), keys_unique(p_key(sv)), 0 <= l < n_l(sv),
    ensures (inrow(keys, sv))(l) == insel(sv, ps, l),
{
    let sr = selr(sv, ps);
    lemma_range_filter_members(0, n_p(sv) as int, sr);
    if contains_key(keys, l_pkey(sv)[l]) {
        let s = choose|s: int| 0 <= s < keys.len() && #[trigger] keys[s] == l_pkey(sv)[l];
        let a = srows[s];
        assert(sr(a));
        lemma_part_is(sv, l, a);
    }
    if insel(sv, ps, l) {
        lemma_part_of(sv, l);
        let a = part_of(sv, l);
        assert(sr(a));
        let s = choose|s: int| 0 <= s < srows.len() && #[trigger] srows[s] == a;
        assert(keys[s] == l_pkey(sv)[l]);
    }
}

} // verus!
