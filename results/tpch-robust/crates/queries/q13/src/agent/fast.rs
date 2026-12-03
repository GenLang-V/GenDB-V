//! The counting path's counts are the statement's counts. An orders row is counted (`scan::counted_row`) exactly when
//! it passes `NOT LIKE` (`normal::counted`: both are `LIKE` on the same bytes); a row counts for slot `k` (`kidx`)
//! exactly when it is counted and its `o_custkey` has slot `k` (`keys::slot_of`); with every customer key's slot
//! below `nr` (`tally::keys_in`) and a slot naming one key only (`slots_inj`), customer row `i`'s slot count (`ctot`)
//! is its `c_count` (`ccnt`), and the per-range tallies (`hc`) are the statement's `hcount` (`lemma_tally_facts`).
use vstd::prelude::*;
use crate::spec::value::*;
use crate::gendb_entry::stores::StoresView;
use crate::agent::common::text_rows::*;
use crate::agent::tables::*;
use crate::agent::normal::*;
use crate::agent::scan::*;
use crate::agent::count::*;
use crate::agent::tally::*;
use crate::agent::keys::*;

verus! {

/// Orders row `j`'s `LIKE` is the same on the columns and on the stored parts.
pub proof fn lemma_like_same(c: Cols, sv: StoresView, pat: Seq<u8>, j: int)
    requires cols_ok(c, sv), 0 <= j < c.no,
    ensures like_row_val(c, pat, j) == like_j(sv, pat, j),
        counted_row(c, pat, j) == counted(sv, pat, j),
{
    assert(cmt(sv, j) == val(c.offs@, c.bytes@, j));
}

/// A used slot names one key only: a key with the slot of customer row `i` is that row's key.
pub open spec fn slots_inj(c: Cols, sm: Slots) -> bool {
    forall|k: i64, i: int| 0 <= i < c.nc && #[trigger] slot_of(sm, k) == #[trigger] slot_of(sm, c.cck@[i]) ==> k == c.cck@[i]
}

/// Dense slots are `key - base`; hashed slots hold their key.
pub proof fn lemma_slots_inj(c: Cols, sm: Slots)
    requires keys_in(c, sm), sm is Dense || hash_keys_ok(sm, c.cck@),
    ensures slots_inj(c, sm),
{
    assert forall|k: i64, i: int| 0 <= i < c.nc && #[trigger] slot_of(sm, k) == #[trigger] slot_of(sm, c.cck@[i])
        implies k == c.cck@[i] by {
        if sm is Hash {
            assert(slot_of(sm, c.cck@[i]) >= 0);
            assert(slot_of(sm, k) >= 0);
        }
    }
}

/// Counting rows below `n` for customer row `i`'s slot is counting `ocnt`'s rows of that row's key.
proof fn lemma_crange_ocnt(c: Cols, sv: StoresView, pat: Seq<u8>, sm: Slots, i: int, n: int)
    requires cols_ok(c, sv), keys_in(c, sm), slots_inj(c, sm), 0 <= i < c.nc, 0 <= n <= c.no,
    ensures crange(c, pat, sm, slot_of(sm, c.cck@[i]), 0, n) == ocnt(sv, pat, c.cck@[i] as int, n),
    decreases n,
{
    if n > 0 {
        lemma_crange_ocnt(c, sv, pat, sm, i, n - 1);
        lemma_like_same(c, sv, pat, n - 1);
        assert(c.ock@[n - 1] == ock(sv)[n - 1]);
        let k = c.ock@[n - 1];
        if slot_of(sm, k) == slot_of(sm, c.cck@[i]) {
            assert(k == c.cck@[i]);
        }
    }
}

/// The tally of customer rows below `n` is `hcount`.
proof fn lemma_hc_hcount(c: Cols, sv: StoresView, pat: Seq<u8>, sm: Slots, v: int, n: int)
    requires cols_ok(c, sv), keys_in(c, sm), slots_inj(c, sm), 0 <= n <= c.nc,
    ensures hc(c, pat, sm, v, 0, n) == hcount(sv, pat, v, n),
    decreases n,
{
    if n > 0 {
        lemma_hc_hcount(c, sv, pat, sm, v, n - 1);
        lemma_ctot_ccnt(c, sv, pat, sm, n - 1);
    }
}

/// Customer row `i`'s slot count is its `c_count`.
pub proof fn lemma_ctot_ccnt(c: Cols, sv: StoresView, pat: Seq<u8>, sm: Slots, i: int)
    requires cols_ok(c, sv), keys_in(c, sm), slots_inj(c, sm), 0 <= i < c.nc,
    ensures ctot(c, pat, sm, i) == ccnt(sv, pat, i),
{
    assert(c.cck@[i] == cck(sv)[i]);
    lemma_crange_ocnt(c, sv, pat, sm, i, c.no as int);
}

/// With every row's `LIKE` not raising and every key in `base .. base + nr`: no `LIKE` raises, `ctot` is `ccnt` and
/// `hc` is `hcount`.
pub proof fn lemma_tally_facts(c: Cols, sv: StoresView, pat: Seq<u8>, sm: Slots)
    requires
        cols_ok(c, sv), keys_in(c, sm), slots_inj(c, sm),
        forall|j: int| 0 <= j < c.no ==> #[trigger] like_ok_row(c, pat, j),
    ensures
        likes_ok(sv, pat),
        forall|i: int| 0 <= i < c.nc ==> #[trigger] ctot(c, pat, sm, i) == ccnt(sv, pat, i),
        forall|v: int| #[trigger] hc(c, pat, sm, v, 0, c.nc as int) == hcount(sv, pat, v, n_c(sv)),
{
    assert forall|j: int| 0 <= j < n_o(sv) implies #[trigger] like_j(sv, pat, j) is Ok by {
        lemma_like_same(c, sv, pat, j);
        assert(like_ok_row(c, pat, j));
    }
    assert forall|i: int| 0 <= i < c.nc implies #[trigger] ctot(c, pat, sm, i) == ccnt(sv, pat, i) by {
        lemma_ctot_ccnt(c, sv, pat, sm, i);
    }
    assert forall|v: int| #[trigger] hc(c, pat, sm, v, 0, c.nc as int) == hcount(sv, pat, v, n_c(sv)) by {
        lemma_hc_hcount(c, sv, pat, sm, v, c.nc as int);
    }
}

} // verus!
