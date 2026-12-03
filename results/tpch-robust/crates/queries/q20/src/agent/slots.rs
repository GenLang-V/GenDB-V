//! Slots: partsupp rows held as three arrays (part key, supplier key, availability) of which the first `n` entries
//! count, with a group index over their key pairs (`common::hidx`): the group of a pair is a hash of both keys
//! (`pgrp`), so a group holds about one slot whatever the keys' values, order or multiplicity per part.
//!
//! A lookup (`find_slot`) of a key pair `(a, b)` scans the slots of its group in ascending order and returns the
//! first slot with that pair (`first_slot`), which is the first such slot overall; `build_slots` builds the index.
//! When some group holds more than `GROUP_MAX` slots (pairs chosen against the fixed multipliers), the lookup takes
//! the slots' sorted (part key, supplier key, slot) order and a binary search instead (`slot_order`), so no key set
//! makes a lookup cost more than O(log n).
use vstd::prelude::*;
use crate::agent::common::hidx::*;
use crate::agent::common::pairsort::{porder_ok, pair_sort, pair_find};
use crate::agent::keys::GROUP_MAX;
use crate::agent::keys::{mul_pair, mul_pair_exec};

verus! {

/// Slot arrays (the first `n` entries count) and their group index (`hg[s]` the group of slot `s`).
pub struct Slots {
    pub spk: Vec<i64>,
    pub ssk: Vec<i64>,
    pub saq: Vec<i64>,
    pub n: usize,
    pub hx: Hidx,
    pub hg: Vec<u32>,
    pub gmask: u64,
    pub sorted: bool,
    pub ord: Vec<u32>,
    pub m1: u64,
    pub m2: u64,
}

/// The group of the key pair `(a, b)` under the multipliers `m1` (part key) and `m2` (supplier key).
pub open spec fn pgrp(a: i64, b: i64, m1: u64, m2: u64, mask: u64) -> u64 {
    (((a as u64).wrapping_mul(m1) ^ (b as u64).wrapping_mul(m2)) >> 32u64) & mask
}

#[inline(always)]
pub fn pgrp_exec(a: i64, b: i64, m1: u64, m2: u64, mask: u64) -> (r: u64)
    ensures r == pgrp(a, b, m1, m2, mask), r <= mask,
    no_unwind
{
    let r = (((a as u64).wrapping_mul(m1) ^ (b as u64).wrapping_mul(m2)) >> 32u64) & mask;
    assert(r <= mask) by (bit_vector)
        requires r == (((a as u64).wrapping_mul(m1) ^ (b as u64).wrapping_mul(m2)) >> 32u64) & mask;
    r
}

/// The slots' index.
pub open spec fn slots_dir(sl: Slots) -> bool {
    &&& sl.spk@.len() >= sl.n && sl.ssk@.len() >= sl.n && sl.saq@.len() >= sl.n && sl.n < 0x1_0000_0000
    &&& hidx_ok(sl.hx, sl.hg@, sl.n as int) && sl.gmask < 0x1_0000_0000 && sl.hx.ng == sl.gmask + 1
    &&& forall|s: int| 0 <= s < sl.n ==> #[trigger] sl.hg@[s] as int == pgrp(sl.spk@[s], sl.ssk@[s], sl.m1, sl.m2, sl.gmask) as int
    &&& sl.sorted ==> porder_ok(sl.spk@, sl.ssk@, sl.n as int, sl.ord@)
}

/// Some slot of the first `n` has the pair `(a, b)`.
pub open spec fn has_slot(spk: Seq<i64>, ssk: Seq<i64>, n: int, a: int, b: int) -> bool {
    exists|s: int| 0 <= s < n && #[trigger] spk[s] as int == a && ssk[s] as int == b
}

/// `s` is the first slot with the pair `(a, b)`.
pub open spec fn first_slot(spk: Seq<i64>, ssk: Seq<i64>, n: int, a: int, b: int, s: int) -> bool {
    &&& 0 <= s < n && s < spk.len() && s < ssk.len() && spk[s] as int == a && ssk[s] as int == b
    &&& forall|t: int| 0 <= t < s ==> !(#[trigger] spk[t] as int == a && ssk[t] as int == b)
}

/// The first slot is unique.
pub proof fn lemma_first_unique(spk: Seq<i64>, ssk: Seq<i64>, n: int, a: int, b: int, s: int, t: int)
    requires first_slot(spk, ssk, n, a, b, s), first_slot(spk, ssk, n, a, b, t),
    ensures s == t,
{
    if s < t { assert(!(spk[s] as int == a && ssk[s] as int == b)); }
    if t < s { assert(!(spk[t] as int == a && ssk[t] as int == b)); }
}

/// The first slot of the pair `(a, b)` (`no_unwind`).
#[inline(always)]
pub fn find_slot(sl: &Slots, a: i64, b: i64) -> (r: Option<usize>)
    requires slots_dir(*sl),
    ensures
        r matches Some(s) ==> first_slot(sl.spk@, sl.ssk@, sl.n as int, a as int, b as int, s as int),
        r is None ==> !has_slot(sl.spk@, sl.ssk@, sl.n as int, a as int, b as int),
    no_unwind
{
    if sl.sorted {
        return pair_find(&sl.spk, &sl.ssk, sl.n, &sl.ord, a, b);
    }
    let ghost (spk, ssk, n, gs) = (sl.spk@, sl.ssk@, sl.n as int, sl.hg@);
    let ghost (perm, start, fill) = (sl.hx.perm@, sl.hx.start@, sl.hx.fill@);
    let g = pgrp_exec(a, b, sl.m1, sl.m2, sl.gmask) as usize;
    proof { assert(grp_ok(perm, start, fill, gs, n, g as int)); }
    let mut j = sl.hx.start[g] as usize;
    let e = sl.hx.fill[g] as usize;
    while j < e
        invariant
            slots_dir(*sl), spk == sl.spk@, ssk == sl.ssk@, n == sl.n as int, gs == sl.hg@,
            perm == sl.hx.perm@, start == sl.hx.start@, fill == sl.hx.fill@,
            g as int == pgrp(a, b, sl.m1, sl.m2, sl.gmask) as int, g < sl.hx.ng, grp_ok(perm, start, fill, gs, n, g as int),
            start[g as int] <= j, e == fill[g as int],
            forall|t: int| start[g as int] <= t < j ==> !(spk[#[trigger] perm[t] as int] == a && ssk[perm[t] as int] == b),
        decreases e - j,
    {
        let s = sl.hx.perm[j] as usize;
        if sl.spk[s] == a && sl.ssk[s] == b {
            proof {
                assert forall|t: int| 0 <= t < s implies !(#[trigger] spk[t] as int == a as int && ssk[t] as int == b as int) by {
                    if spk[t] == a && ssk[t] == b {
                        assert(gs[t] as int == pgrp(a, b, sl.m1, sl.m2, sl.gmask) as int);
                        assert(in_grp(perm, start, fill, t, gs[t] as int));
                        let k = choose|k: int| start[g as int] <= k < fill[g as int] && #[trigger] perm[k] as int == t;
                        if k >= j as int {
                            if k > j as int { assert(perm[j as int] < perm[k]); }
                        }
                    }
                }
            }
            return Some(s);
        }
        j = j + 1;
    }
    proof {
        if has_slot(spk, ssk, n, a as int, b as int) {
            let t = choose|t: int| 0 <= t < n && #[trigger] spk[t] as int == a as int && ssk[t] as int == b as int;
            assert(spk[t] == a && ssk[t] == b);
            assert(gs[t] as int == pgrp(a, b, sl.m1, sl.m2, sl.gmask) as int);
            assert(in_grp(perm, start, fill, t, gs[t] as int));
            let k = choose|k: int| start[g as int] <= k < fill[g as int] && #[trigger] perm[k] as int == t;
            assert(!(spk[perm[k] as int] == a && ssk[perm[k] as int] == b));
        }
    }
    None
}

/// The group index of the first `n` slots: groups about as many as slots (a power of two). `None` only when a size
/// does not fit.
fn build_slots(spk: &Vec<i64>, ssk: &Vec<i64>, n: usize, m1: u64, m2: u64) -> (r: Option<(Hidx, Vec<u32>, u64)>)
    requires spk@.len() >= n, ssk@.len() >= n,
    ensures
        r matches Some(x) ==> hidx_ok(x.0, x.1@, n as int) && x.2 < 0x1_0000_0000 && x.0.ng == x.2 + 1
            && n < 0x4000_0000 && forall|s: int| 0 <= s < n ==> #[trigger] x.1@[s] as int == pgrp(spk@[s], ssk@[s], m1, m2, x.2) as int,
{
    if n >= 0x4000_0000 {
        return None;
    }
    let mut g: u64 = 1;
    while g < n as u64
        invariant 1 <= g <= 0x8000_0000, n < 0x4000_0000,
        decreases 0x8000_0000 - g,
    {
        g = g * 2;
    }
    let gmask = g - 1;
    let mut hg: Vec<u32> = Vec::with_capacity(n);
    let mut s: usize = 0;
    while s < n
        invariant
            spk@.len() >= n, ssk@.len() >= n, s <= n, hg@.len() == s, gmask == g - 1, 1 <= g <= 0x8000_0000, n < 0x4000_0000,
            forall|t: int| 0 <= t < s ==> #[trigger] hg@[t] as int == pgrp(spk@[t], ssk@[t], m1, m2, gmask) as int && hg@[t] < g,
        decreases n - s,
    {
        let x = pgrp_exec(spk[s], ssk[s], m1, m2, gmask);
        hg.push(x as u32);
        s = s + 1;
    }
    if g >= 0x8000_0000 {
        return None;
    }
    let hx = match build_hidx(&hg, n, g as usize) { Some(h) => h, None => { return None; } };
    Some((hx, hg, gmask))
}

/// The slots of the first `n` entries with their index: the first multiplier pair (`keys::mul_pair`) whose groups
/// hold at most `GROUP_MAX` slots each; when every pair spreads them badly, the last one with the slots' sorted
/// order for lookups. `None` only when a size does not fit.
pub fn slots_index(spk: Vec<i64>, ssk: Vec<i64>, saq: Vec<i64>, n: usize) -> (r: Result<Slots, (Vec<i64>, Vec<i64>, Vec<i64>)>)
    requires spk@.len() >= n, ssk@.len() >= n, saq@.len() >= n,
    ensures
        r matches Ok(sl) ==> slots_dir(sl) && sl.spk@ == spk@ && sl.ssk@ == ssk@ && sl.saq@ == saq@ && sl.n == n,
        r matches Err(v) ==> v.0@ == spk@ && v.1@ == ssk@ && v.2@ == saq@,
{
    let mut a: usize = 0;
    loop
        invariant a <= 2, spk@.len() >= n, ssk@.len() >= n, saq@.len() >= n,
        decreases 2 - a,
    {
        let (m1, m2) = mul_pair_exec(a);
        let (hx, hg, gmask) = match build_slots(&spk, &ssk, n, m1, m2) { Some(x) => x, None => { return Err((spk, ssk, saq)); } };
        let long = hidx_long(&hx, GROUP_MAX);
        if !long || a == 2 {
            let (sorted, ord) = if long {
                match pair_sort(&spk, &ssk, n) { Some(o) => (true, o), None => (false, Vec::new()) }
            } else {
                (false, Vec::new())
            };
            return Ok(Slots { spk, ssk, saq, n, hx, hg, gmask, sorted, ord, m1, m2 });
        }
        a = a + 1;
    }
}

} // verus!
