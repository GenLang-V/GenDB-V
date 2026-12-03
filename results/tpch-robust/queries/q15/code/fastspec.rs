//! What a successful fast path establishes about the normal form, from the per-slot SUMs and presence flags over all
//! `lineitem` rows (slots: `keymap`) and the needs every qualifying row met (`scan::terms_ok`, `scan::keyed_ok`):
//! - every group key is the key of some slot (`lemma_group_slot`);
//! - every group's absolute mass is at most `n * 2^63 < 2^127` (each term fits `i64`), so the groups are inside
//!   `group_caps` (`lemma_fast_caps`);
//! - the largest SUM over the present slots is the subquery's MAX, and with no present slot there is no group and
//!   the MAX is 0 (`lemma_fast_max`);
//! - supplier row `i` is picked exactly when some present slot holding the largest SUM has row `i`
//!   (`lemma_fast_pick`).
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::numeric::abs;
use crate::link::query::*;
use crate::link::expr::i128_max;
use crate::agent::common::max_num::*;
use crate::agent::normal::*;
use crate::agent::cols::*;
use crate::agent::bounds::*;
use crate::agent::keymap::*;
use crate::agent::scan::*;
use crate::agent::groups::*;
use crate::agent::answer::pick_of;

verus! {

/// The normal form under the window `w`.
pub open spec fn g_of(w: DayWindow) -> QuerySpec {
    q_spec(qb_of(w))
}

/// Slot `s` holds a key that has a qualifying row.
pub open spec fn spresent(c: Cols, w: DayWindow, m: KeyMap, s: int) -> bool {
    match slot_key(m, s) {
        Some(k) => gc(c, w, k as int, 0, c.n as int) > 0,
        None => false,
    }
}

/// The SUM of slot `s`'s key over all rows (0 without a key).
pub open spec fn ssum(c: Cols, w: DayWindow, m: KeyMap, s: int) -> int {
    match slot_key(m, s) {
        Some(k) => gs(c, w, k as int, 0, c.n as int),
        None => 0,
    }
}

/// `best` is the largest SUM over the present slots (`found`: some slot is present; `best == 0` otherwise).
pub open spec fn best_ok(c: Cols, w: DayWindow, m: KeyMap, found: bool, best: int) -> bool {
    &&& found == exists|s: int| 0 <= s < nslots(m) && #[trigger] spresent(c, w, m, s)
    &&& found ==> forall|s: int| 0 <= s < nslots(m) && #[trigger] spresent(c, w, m, s) ==> ssum(c, w, m, s) <= best
    &&& found ==> exists|s: int| 0 <= s < nslots(m) && #[trigger] spresent(c, w, m, s) && ssum(c, w, m, s) == best
    &&& !found ==> best == 0
}

/// Slot `s` is present and holds `best`.
pub open spec fn best_slot(c: Cols, w: DayWindow, m: KeyMap, best: int) -> spec_fn(int) -> bool {
    |s: int| spresent(c, w, m, s) && ssum(c, w, m, s) == best
}

/// Row `i` of the normal form: qualifies exactly when its shipdate is in the window; its key and argument.
pub proof fn lemma_crow_parts(c: Cols, w: DayWindow, i: int)
    requires 0 <= i < c.n,
    ensures ({
        let g = g_of(w);
        let x = crows(c)[i];
        &&& x == crow(c, i)
        &&& (g.qual)(x) == p_ship(c, w)(i)
        &&& (g.key)(x) == seq![Val::Int(c.supp@[i] as int)]
        &&& (g.arg)(0, x) == rev(c, i)
    }),
{
}

/// Over the first `i` rows: a key with a row is the key of a slot, the count is at most `i`, and the mass is at most
/// the count times `2^63`.
pub proof fn lemma_prefix_groups(c: Cols, w: DayWindow, m: KeyMap, k: Row, i: int)
    requires cols_wf(c), terms_ok(c, w, 0, c.n as int), keyed_ok(c, w, m, 0, c.n as int), 0 <= i <= c.n,
    ensures ({
        let g = g_of(w);
        let rows = crows(c).subrange(0, i);
        &&& gcount(g, rows, k) <= i
        &&& gabs(g, rows, k, 0) <= gcount(g, rows, k) * 0x8000_0000_0000_0000
        &&& (gcount(g, rows, k) > 0 ==> exists|s: int| 0 <= s < nslots(m) && #[trigger] slot_key(m, s) is Some
                && k == seq![Val::Int(slot_key(m, s)->Some_0 as int)])
    }),
    decreases i,
{
    let g = g_of(w);
    if i == 0 {
        lemma_empty(g, crows(c), 0, k, 0);
    } else {
        lemma_prefix_groups(c, w, m, k, i - 1);
        lemma_range_step(g, crows(c), 0, i - 1, k, 0);
        let r = i - 1;
        lemma_crow_parts(c, w, r);
        if hit(g, crows(c)[r], k) {
            assert(p_ship(c, w)(r));
            assert(has_slot(m, c.supp@[r]));
            let s = choose|s: int| 0 <= s < nslots(m) && #[trigger] slot_key(m, s) == Some(c.supp@[r]);
            assert(k == seq![Val::Int(slot_key(m, s)->Some_0 as int)]);
            assert(abs(rev(c, r)) <= 0x8000_0000_0000_0000);
        }
        let n1 = gcount(g, crows(c).subrange(0, i - 1), k) as int;
        assert((n1 + 1) * 0x8000_0000_0000_0000 == n1 * 0x8000_0000_0000_0000 + 0x8000_0000_0000_0000) by (nonlinear_arith);
    }
}

/// Every group key is the key of a slot; every group's mass is inside `i128`.
pub proof fn lemma_group_slot(c: Cols, w: DayWindow, m: KeyMap, k: Row)
    requires cols_wf(c), terms_ok(c, w, 0, c.n as int), keyed_ok(c, w, m, 0, c.n as int),
    ensures
        gcount(g_of(w), crows(c), k) > 0 ==> exists|s: int| 0 <= s < nslots(m) && #[trigger] slot_key(m, s) is Some
            && k == seq![Val::Int(slot_key(m, s)->Some_0 as int)],
        gabs(g_of(w), crows(c), k, 0) <= i128_max(),
{
    let g = g_of(w);
    lemma_prefix_groups(c, w, m, k, c.n as int);
    lemma_full_range(crows(c));
    let cnt = gcount(g, crows(c), k) as int;
    assert(cnt * 0x8000_0000_0000_0000 <= 0xFFFF_FFFF_FFFF_FFFF * 0x8000_0000_0000_0000) by (nonlinear_arith)
        requires cnt <= 0xFFFF_FFFF_FFFF_FFFF;
}

/// The groups are inside the capacity condition.
pub proof fn lemma_fast_caps(c: Cols, w: DayWindow, m: KeyMap)
    requires cols_wf(c), terms_ok(c, w, 0, c.n as int), keyed_ok(c, w, m, 0, c.n as int),
    ensures group_caps(g_of(w), crows(c)),
{
    let g = g_of(w);
    let xs = crows(c);
    assert forall|k: Row, j: int| 0 <= j < g.aggs.len() && !(g.aggs[j] is Count) implies #[trigger] gabs(g, xs, k, j) <= i128_max() by {
        assert(j == 0);
        lemma_group_slot(c, w, m, k);
    }
}

/// The SUM and the presence of a keyed slot are those of its group key.
pub proof fn lemma_slot_group(c: Cols, w: DayWindow, m: KeyMap, s: int)
    requires slot_key(m, s) is Some,
    ensures ({
        let k = seq![Val::Int(slot_key(m, s)->Some_0 as int)];
        &&& ssum(c, w, m, s) == gsum(g_of(w), crows(c), k, 0)
        &&& spresent(c, w, m, s) == (gcount(g_of(w), crows(c), k) > 0)
        &&& spresent(c, w, m, s) == gkeys(g_of(w), crows(c)).contains(k)
    }),
{
    lemma_gs_full(c, w, slot_key(m, s)->Some_0 as int);
    lemma_gkeys(g_of(w), crows(c));
}

/// The largest SUM over the present slots is the subquery's MAX.
pub proof fn lemma_fast_max(c: Cols, w: DayWindow, m: KeyMap, found: bool, best: int)
    requires
        cols_wf(c),
        terms_ok(c, w, 0, c.n as int),
        keyed_ok(c, w, m, 0, c.n as int),
        best_ok(c, w, m, found, best),
    ensures best == max_sum(g_of(w), crows(c)),
{
    let g = g_of(w);
    let xs = crows(c);
    let gk = gkeys(g, xs);
    let vs = sum_vals(g, xs);
    lemma_gkeys(g, xs);
    if gk.len() == 0 {
        assert(vs =~= Seq::<Val>::empty());
        if found {
            let s = choose|s: int| 0 <= s < nslots(m) && #[trigger] spresent(c, w, m, s);
            lemma_slot_group(c, w, m, s);
            assert(gk.contains(seq![Val::Int(slot_key(m, s)->Some_0 as int)]));
        }
    } else {
        let k0 = gk[0];
        assert(gk.contains(k0));
        lemma_group_slot(c, w, m, k0);
        let s0 = choose|s: int| 0 <= s < nslots(m) && #[trigger] slot_key(m, s) is Some && k0 == seq![Val::Int(slot_key(m, s)->Some_0 as int)];
        lemma_slot_group(c, w, m, s0);
        assert(spresent(c, w, m, s0));
        assert(found);
        // every group's SUM is a present slot's SUM, bounded by `best`
        assert forall|j: int| 0 <= j < vs.len() implies (#[trigger] vs[j])->Num_coeff <= best by {
            let k = gk[j];
            assert(gk.contains(k));
            lemma_group_slot(c, w, m, k);
            let s = choose|s: int| 0 <= s < nslots(m) && #[trigger] slot_key(m, s) is Some && k == seq![Val::Int(slot_key(m, s)->Some_0 as int)];
            lemma_slot_group(c, w, m, s);
            assert(spresent(c, w, m, s));
        }
        let s = choose|s: int| 0 <= s < nslots(m) && #[trigger] spresent(c, w, m, s) && ssum(c, w, m, s) == best;
        assert(slot_key(m, s) is Some);
        let k = seq![Val::Int(slot_key(m, s)->Some_0 as int)];
        lemma_slot_group(c, w, m, s);
        assert(gk.contains(k));
        let j = choose|j: int| 0 <= j < gk.len() && gk[j] == k;
        assert(vs[j]->Num_coeff == best);
        assert(is_max_of(vs, best));
        assert(all_num_at(vs, 4));
        lemma_max_value_num(vs, 4);
        lemma_max_unique(vs, best, coeff_max(vs));
    }
}

/// Supplier row `i` is picked exactly when some present slot holding `best` has row `i`.
pub proof fn lemma_fast_pick(c: Cols, w: DayWindow, m: KeyMap, keys: Seq<i64>, best: int, k: SuppKeys, srows: Seq<Row>, i: int)
    requires
        cols_wf(c),
        terms_ok(c, w, 0, c.n as int),
        keyed_ok(c, w, m, 0, c.n as int),
        map_wf(m, keys),
        keys_match(k, srows),
        k.keys@ == keys,
        0 <= i < keys.len(),
    ensures
        pick_of(g_of(w), crows(c), srows, best)(i) == exists|s: int| 0 <= s < nslots(m)
            && #[trigger] best_slot(c, w, m, best)(s) && slot_row(m, s) == i,
{
    let g = g_of(w);
    let xs = crows(c);
    let key = seq![Val::Int(keys[i] as int)];
    assert(srows[i][0] == Val::Int(k.keys@[i] as int));
    assert(seq![srows[i][0]] =~= key);
    lemma_slots(m, keys);
    lemma_gkeys(g, xs);
    if pick_of(g, xs, srows, best)(i) {
        assert(gkeys(g, xs).contains(key));
        lemma_group_slot(c, w, m, key);
        let s = choose|s: int| 0 <= s < nslots(m) && #[trigger] slot_key(m, s) is Some && key == seq![Val::Int(slot_key(m, s)->Some_0 as int)];
        lemma_slot_group(c, w, m, s);
        assert(key[0] == Val::Int(slot_key(m, s)->Some_0 as int));
        assert(keys[slot_row(m, s)] == keys[i]);
        assert(best_slot(c, w, m, best)(s));
    }
    if exists|s: int| 0 <= s < nslots(m) && #[trigger] best_slot(c, w, m, best)(s) && slot_row(m, s) == i {
        let s = choose|s: int| 0 <= s < nslots(m) && #[trigger] best_slot(c, w, m, best)(s) && slot_row(m, s) == i;
        lemma_slot_group(c, w, m, s);
        assert(keys[i] == slot_key(m, s)->Some_0);
        assert(seq![Val::Int(slot_key(m, s)->Some_0 as int)] =~= key);
    }
}

} // verus!
