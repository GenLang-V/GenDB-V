//! The groups of the statement (one per `s_name` with a waiting row) from the counts of the selected suppliers.
//!
//! The COUNT of name `nm` is the sum of the counts of the selected suppliers named `nm` (`lemma_gc_sel`: the other
//! suppliers have no nation named `$1`, a selected one exactly one by the primary key). Each supplier with a positive
//! count joins the group of its name or starts one (`grp_ok`; the passes are in `agg`). The group of a name is found
//! through a key set of name hashes (`nhash`: the word hash `words::whash`), built before the grouping from every hash to be grouped
//! (`keymap::key_set`: hashed, or sorted when the hashes cluster in the table), with the group per slot (`gidx_ok`);
//! only a name whose 64-bit hash equals another group's name's goes to an overflow list, which is scanned only for
//! such a hash (`find_group`). A group's count is kept capped at `CAP = 2^63` (one more than int8's maximum), which
//! is exact below it.
use vstd::prelude::*;
use crate::gendb_entry::stores::StoresView;
use crate::link::query::{text_at, text_wf};
use crate::agent::cols::*;
use crate::agent::nf::*;
use crate::agent::scan::*;
use crate::agent::plan::sel_exact;
use crate::agent::common::keymap::*;
use crate::agent::common::zeroed::*;
use crate::agent::common::words::*;

verus! {

/// One more than int8's maximum.
pub const CAP: u64 = 0x8000_0000_0000_0000;

/// `x` capped at `CAP`.
pub open spec fn capped(x: int) -> int { if x < CAP as int { x } else { CAP as int } }

/// The name of the selected supplier `ci`.
pub open spec fn gname(sv: StoresView, m: SupMap, ci: int) -> Seq<u8> { sname(sv, m.sel@[ci] as int) }

/// The counts of the selected suppliers over all lineitem rows.
pub open spec fn tot_ok(sv: StoresView, m: SupMap, tot: Seq<u64>) -> bool {
    &&& tot.len() == m.nsel
    &&& forall|ci: int| 0 <= ci < m.nsel ==> #[trigger] tot[ci] as int == ksum(sv, ckey(m, ci), 0, n_l(sv))
}

/// The sum of the counts of the first `k` selected suppliers named `nm`.
pub open spec fn csel(sv: StoresView, m: SupMap, tot: Seq<u64>, nm: Seq<u8>, k: int) -> int
    decreases k,
{
    if k <= 0 { 0 } else { csel(sv, m, tot, nm, k - 1) + if gname(sv, m, k - 1) == nm { tot[k - 1] as int } else { 0 } }
}

/// The group count over supplier rows `0..s` is the sum over the selected suppliers below `s` (the first `k`).
proof fn lemma_gsum_sel(sv: StoresView, p: Seq<u8>, m: SupMap, tot: Seq<u64>, nm: Seq<u8>, s: int, k: int)
    requires
        sv_facts(sv), sup_ok(m, sv), sel_exact(m, sv, p), tot_ok(sv, m, tot),
        0 <= s <= n_s(sv), 0 <= k <= m.nsel,
        k == m.nsel || m.sel@[k] >= s,
        k == 0 || m.sel@[k - 1] < s,
    ensures gsum_s(sv, p, nm, s) == csel(sv, m, tot, nm, k),
    decreases s,
{
    if s > 0 {
        let s1 = s - 1;
        if k > 0 && m.sel@[k - 1] == s1 {
            if k > 1 { assert(m.sel@[k - 2] < m.sel@[k - 1]); }
            lemma_gsum_sel(sv, p, m, tot, nm, s1, k - 1);
            assert(nw(sv, p, m.sel@[k - 1] as int) > 0);
            lemma_ncnt_le1(sv, p, snk(sv)[s1] as int, n_n(sv));
            assert(nw(sv, p, s1) == 1);
            assert(tot[k - 1] as int == ksum(sv, ckey(m, k - 1), 0, n_l(sv)));
        } else {
            lemma_gsum_sel(sv, p, m, tot, nm, s1, k);
            if nw(sv, p, s1) > 0 {
                let ci = choose|ci: int| 0 <= ci < m.nsel && #[trigger] m.sel@[ci] == s1;
                if ci < k - 1 { assert(m.sel@[ci] < m.sel@[k - 1]); }
                if ci > k { assert(m.sel@[k] < m.sel@[ci]); }
            }
            assert(nw(sv, p, s1) == 0);
        }
    } else {
        if k > 0 { assert(m.sel@[k - 1] >= 0); }
    }
}

/// The COUNT of name `nm` is the sum of the counts of the selected suppliers named `nm`.
pub proof fn lemma_gc_sel(sv: StoresView, p: Seq<u8>, m: SupMap, tot: Seq<u64>, nm: Seq<u8>)
    requires sv_facts(sv), sup_ok(m, sv), sel_exact(m, sv, p), tot_ok(sv, m, tot),
    ensures gc(sv, p, nm) == csel(sv, m, tot, nm, m.nsel as int),
{
    let k = m.nsel as int;
    if k > 0 { assert(m.sel@[k - 1] < m.ns); }
    lemma_gsum_sel(sv, p, m, tot, nm, n_s(sv), k);
}

/// A positive sum has a selected supplier of that name with a positive count.
pub proof fn lemma_csel_pos(sv: StoresView, m: SupMap, tot: Seq<u64>, nm: Seq<u8>, k: int)
    requires 0 <= k <= tot.len(), csel(sv, m, tot, nm, k) > 0,
    ensures exists|cj: int| 0 <= cj < k && #[trigger] gname(sv, m, cj) == nm && tot[cj] > 0,
    decreases k,
{
    if k > 0 {
        if gname(sv, m, k - 1) == nm && tot[k - 1] > 0 {
            assert(gname(sv, m, k - 1) == nm);
        } else {
            lemma_csel_pos(sv, m, tot, nm, k - 1);
            let cj = choose|cj: int| 0 <= cj < k - 1 && #[trigger] gname(sv, m, cj) == nm && tot[cj] > 0;
            assert(gname(sv, m, cj) == nm);
        }
    }
}

pub proof fn lemma_csel_nonneg(sv: StoresView, m: SupMap, tot: Seq<u64>, nm: Seq<u8>, k: int)
    ensures csel(sv, m, tot, nm, k) >= 0,
    decreases k,
{
    if k > 0 { lemma_csel_nonneg(sv, m, tot, nm, k - 1); }
}

// ------------------------------------------------------------------------------------------------ names

/// Whether supplier rows `s1` and `s2` have the same name (`range_eq`: eight bytes per step).
pub fn names_eq(c: &Cols, s1: usize, s2: usize, Ghost(sv): Ghost<StoresView>) -> (r: bool)
    requires cols_ok(*c, sv), s1 < c.ns, s2 < c.ns,
    ensures r == (sname(sv, s1 as int) == sname(sv, s2 as int)),
{
    let ghost t = sname_col(sv);
    let a1 = c.snoff[s1];
    let b1 = c.snoff[s1 + 1];
    let a2 = c.snoff[s2];
    let b2 = c.snoff[s2 + 1];
    proof {
        assert(0 <= t.offsets[s1 as int] <= t.offsets[s1 + 1] <= t.bytes.len());
        assert(0 <= t.offsets[s2 as int] <= t.offsets[s2 + 1] <= t.bytes.len());
    }
    if b1 - a1 != b2 - a2 {
        proof { assert(sname(sv, s1 as int).len() != sname(sv, s2 as int).len()); }
        return false;
    }
    let blen = c.snb.len();
    let len = (b1 - a1) as usize;
    proof {
        assert(len as int == b1 - a1 && a1 as usize as int == a1 && a2 as usize as int == a2);
        assert(sname(sv, s1 as int) =~= c.snb@.subrange(a1 as int, a1 + len));
        assert(sname(sv, s2 as int) =~= c.snb@.subrange(a2 as int, a2 + len));
    }
    range_eq(c.snb, a1 as usize, c.snb, a2 as usize, len)
}

/// Work units per supplier in the grouping and the selection: 1 plus the average name length (over the whole
/// supplier table) per 64 bytes, as names are hashed and compared there.
pub fn name_weight(c: &Cols) -> (w: usize)
    ensures 1 <= w <= 1_000_000,
{
    let nb = c.snb.len();
    if c.ns == 0 {
        1
    } else {
        let a = nb / c.ns / 64;
        if a < 999_999 { 1 + a } else { 1_000_000 }
    }
}

/// The hash of a name (`whash`: one multiplication per eight bytes; any hash is correct).
pub open spec fn nhash(b: Seq<u8>) -> u64 { whash(b) }

/// The hash of supplier row `s`'s name.
pub fn name_hash(c: &Cols, s: usize, Ghost(sv): Ghost<StoresView>) -> (h: u64)
    requires cols_ok(*c, sv), s < c.ns,
    ensures h == nhash(sname(sv, s as int)),
{
    let ghost t = sname_col(sv);
    let a = c.snoff[s];
    let b = c.snoff[s + 1];
    proof { assert(0 <= t.offsets[s as int] <= t.offsets[s + 1] <= t.bytes.len()); }
    let blen = c.snb.len();
    let len = (b - a) as usize;
    proof {
        assert(len as int == b - a && a as usize as int == a);
        assert(sname(sv, s as int) =~= c.snb@.subrange(a as int, a + len));
    }
    hash_range(c.snb, a as usize, len)
}

// ------------------------------------------------------------------------------------------------ the groups

/// The groups after the first `k` selected suppliers: representatives `grep` (selected suppliers with a positive count,
/// pairwise different names) with their capped sums `gt`, and every supplier with a positive count among the first
/// `k` represented by its name.
pub open spec fn grp_ok(sv: StoresView, m: SupMap, tot: Seq<u64>, grep: Seq<usize>, gt: Seq<u64>, k: int) -> bool {
    &&& grep.len() == gt.len()
    &&& forall|g: int| 0 <= g < grep.len() ==> (#[trigger] grep[g] as int) < k && grep[g] < m.nsel && tot[grep[g] as int] > 0
    &&& forall|g: int, h: int| 0 <= g < grep.len() && 0 <= h < grep.len() && g != h
            ==> gname(sv, m, #[trigger] grep[g] as int) != gname(sv, m, #[trigger] grep[h] as int)
    &&& forall|g: int| 0 <= g < grep.len() ==> #[trigger] gt[g] as int == capped(csel(sv, m, tot, gname(sv, m, grep[g] as int), k))
    &&& forall|g: int| 0 <= g < grep.len() ==> csel(sv, m, tot, gname(sv, m, #[trigger] grep[g] as int), k) > 0
    &&& forall|cj: int| 0 <= cj < k && tot[cj] > 0 ==> exists|g: int| 0 <= g < grep.len() && #[trigger] gname(sv, m, grep[g] as int) == gname(sv, m, cj)
}

/// One more supplier `k` without a positive count: the groups stay.
pub proof fn lemma_grp_zero(sv: StoresView, m: SupMap, tot: Seq<u64>, grep: Seq<usize>, gt: Seq<u64>, k: int)
    requires grp_ok(sv, m, tot, grep, gt, k), 0 <= k < m.nsel, tot.len() == m.nsel, tot[k] == 0,
    ensures grp_ok(sv, m, tot, grep, gt, k + 1),
{
    assert forall|g: int| 0 <= g < grep.len() implies #[trigger] csel(sv, m, tot, gname(sv, m, grep[g] as int), k + 1)
        == csel(sv, m, tot, gname(sv, m, grep[g] as int), k) by {}
}

/// Supplier `k` with a positive count joins the group `g0` of its name.
#[verifier::spinoff_prover]
pub proof fn lemma_grp_join(sv: StoresView, m: SupMap, tot: Seq<u64>, grep: Seq<usize>, gt: Seq<u64>, k: int, g0: int,
    gt2: Seq<u64>)
    requires
        grp_ok(sv, m, tot, grep, gt, k), 0 <= k < m.nsel, tot.len() == m.nsel, tot[k] > 0,
        0 <= g0 < grep.len(), gname(sv, m, grep[g0] as int) == gname(sv, m, k),
        gt2 == gt.update(g0, capped(gt[g0] as int + tot[k] as int) as u64),
    ensures grp_ok(sv, m, tot, grep, gt2, k + 1),
{
    let nm = gname(sv, m, k);
    let t = tot[k] as int;
    lemma_csel_nonneg(sv, m, tot, nm, k);
    assert forall|g: int| 0 <= g < grep.len() implies #[trigger] csel(sv, m, tot, gname(sv, m, grep[g] as int), k + 1)
        == csel(sv, m, tot, gname(sv, m, grep[g] as int), k) + if gname(sv, m, grep[g] as int) == nm { t } else { 0 } by {}
    assert forall|g: int| 0 <= g < grep.len() implies #[trigger] gt2[g] as int
        == capped(csel(sv, m, tot, gname(sv, m, grep[g] as int), k + 1)) by {
        if g != g0 {
            assert(gname(sv, m, grep[g] as int) != gname(sv, m, grep[g0] as int));
        }
    }
    assert forall|cj: int| 0 <= cj < k + 1 && tot[cj] > 0 implies exists|g: int| 0 <= g < grep.len()
        && #[trigger] gname(sv, m, grep[g] as int) == gname(sv, m, cj) by {
        if cj == k {
            assert(gname(sv, m, grep[g0] as int) == gname(sv, m, cj));
        }
    }
}

/// Supplier `k` with a positive count and a name no group has starts a group.
#[verifier::spinoff_prover]
pub proof fn lemma_grp_new(sv: StoresView, m: SupMap, tot: Seq<u64>, grep: Seq<usize>, gt: Seq<u64>, k: int,
    grep2: Seq<usize>, gt2: Seq<u64>)
    requires
        grp_ok(sv, m, tot, grep, gt, k), 0 <= k < m.nsel, tot.len() == m.nsel, tot[k] > 0,
        forall|g: int| 0 <= g < grep.len() ==> gname(sv, m, #[trigger] grep[g] as int) != gname(sv, m, k),
        grep2 == grep.push(k as usize), gt2 == gt.push(capped(tot[k] as int) as u64),
    ensures grp_ok(sv, m, tot, grep2, gt2, k + 1),
{
    let nm = gname(sv, m, k);
    let t = tot[k] as int;
    // no group has the name, so no earlier supplier with a positive count has it
    if csel(sv, m, tot, nm, k) > 0 {
        lemma_csel_pos(sv, m, tot, nm, k);
        let cj = choose|cj: int| 0 <= cj < k && #[trigger] gname(sv, m, cj) == nm && tot[cj] > 0;
        let g = choose|g: int| 0 <= g < grep.len() && #[trigger] gname(sv, m, grep[g] as int) == gname(sv, m, cj);
        assert(false);
    }
    lemma_csel_nonneg(sv, m, tot, nm, k);
    let n = grep.len() as int;
    assert(grep2[n] == k as usize);
    assert forall|g: int| 0 <= g < grep.len() implies #[trigger] csel(sv, m, tot, gname(sv, m, grep[g] as int), k + 1)
        == csel(sv, m, tot, gname(sv, m, grep[g] as int), k) by {}
    assert forall|g: int| 0 <= g < grep2.len() implies (#[trigger] grep2[g] as int) < k + 1 && grep2[g] < m.nsel
        && tot[grep2[g] as int] > 0 by {
        if g < n { assert(grep2[g] == grep[g]); }
    }
    assert forall|g: int, h: int| 0 <= g < grep2.len() && 0 <= h < grep2.len() && g != h
        implies gname(sv, m, #[trigger] grep2[g] as int) != gname(sv, m, #[trigger] grep2[h] as int) by {
        if g < n && h < n { assert(grep2[g] == grep[g] && grep2[h] == grep[h]); }
        else if g < n { assert(grep2[g] == grep[g]); }
        else if h < n { assert(grep2[h] == grep[h]); }
    }
    assert forall|g: int| 0 <= g < grep2.len() implies #[trigger] gt2[g] as int
        == capped(csel(sv, m, tot, gname(sv, m, grep2[g] as int), k + 1)) by {
        if g < n {
            assert(grep2[g] == grep[g] && gt2[g] == gt[g]);
        }
    }
    assert forall|g: int| 0 <= g < grep2.len() implies csel(sv, m, tot, gname(sv, m, #[trigger] grep2[g] as int), k + 1) > 0 by {
        if g < n {
            assert(grep2[g] == grep[g]);
        }
    }
    assert forall|cj: int| 0 <= cj < k + 1 && tot[cj] > 0 implies exists|g: int| 0 <= g < grep2.len()
        && #[trigger] gname(sv, m, grep2[g] as int) == gname(sv, m, cj) by {
        if cj == k {
            assert(gname(sv, m, grep2[n] as int) == gname(sv, m, cj));
        } else {
            let g = choose|g: int| 0 <= g < grep.len() && #[trigger] gname(sv, m, grep[g] as int) == gname(sv, m, cj);
            assert(grep2[g] == grep[g]);
            assert(gname(sv, m, grep2[g] as int) == gname(sv, m, cj));
        }
    }
}

/// Every slot of the index that holds key `h` has a group.
pub open spec fn taken(hm: KeyMap, gslot: Seq<usize>, h: u64) -> bool {
    forall|x: int| 0 <= x < hm.nslots && occ(hm, x) && #[trigger] hm.keys@[x] == h ==> gslot[x] > 0
}

/// Group `g` is indexed: in the overflow list `ov`, or in the slot of its name hash (`gslot` holds one more than it).
pub open spec fn gin(sv: StoresView, m: SupMap, grep: Seq<usize>, hm: KeyMap, gslot: Seq<usize>, ov: Seq<usize>, g: int) -> bool {
    ||| exists|i: int| 0 <= i < ov.len() && #[trigger] ov[i] as int == g
    ||| exists|x: int| 0 <= x < hm.nslots && occ(hm, x) && #[trigger] gslot[x] == g + 1
            && hm.keys@[x] == nhash(gname(sv, m, grep[g] as int))
}

/// The index of the groups: a key set `hm` of name hashes (it is not changed), per slot 0 or one more than the group
/// whose name hashes to the slot's key, and the overflow list `ov` of the groups without a slot (a name whose 64-bit
/// hash equals another group's, or a hash the set does not hold); the slot of an overflow group's hash is taken.
pub open spec fn gidx_ok(sv: StoresView, m: SupMap, grep: Seq<usize>, hm: KeyMap, gslot: Seq<usize>, ov: Seq<usize>) -> bool {
    &&& km_ok(hm)
    &&& gslot.len() == hm.nslots
    &&& forall|x: int| 0 <= x < hm.nslots && occ(hm, x) && #[trigger] gslot[x] > 0
            ==> gslot[x] <= grep.len() && nhash(gname(sv, m, grep[gslot[x] - 1] as int)) == hm.keys@[x]
    &&& forall|g: int| 0 <= g < grep.len() ==> #[trigger] gin(sv, m, grep, hm, gslot, ov, g)
    &&& forall|i: int| 0 <= i < ov.len() ==> (#[trigger] ov[i]) < grep.len()
            && taken(hm, gslot, nhash(gname(sv, m, grep[ov[i] as int] as int)))
}

/// An empty index over the key set `hm`.
pub proof fn lemma_gidx_empty(sv: StoresView, m: SupMap, hm: KeyMap, gslot: Seq<usize>)
    requires km_ok(hm), gslot.len() == hm.nslots, forall|x: int| 0 <= x < gslot.len() ==> #[trigger] gslot[x] == 0,
    ensures gidx_ok(sv, m, Seq::empty(), hm, gslot, Seq::empty()),
{
}

/// The group of supplier `ci`'s name (hash `h`) among the groups, or `grep.len()` when none has it, with the free slot
/// of `h` (one more than it; 0 when `h` has no free slot): by the index, and a scan of the overflow list only when
/// the slot of `h` holds a group of another name or the set misses `h`.
pub fn find_group(c: &Cols, m: &SupMap, grep: &Vec<usize>, hm: &KeyMap, gslot: &Vec<usize>, ov: &Vec<usize>, ci: usize, h: u64,
    Ghost(sv): Ghost<StoresView>, Ghost(tot): Ghost<Seq<u64>>, Ghost(gt): Ghost<Seq<u64>>) -> (r: (usize, usize))
    requires
        cols_ok(*c, sv), sup_ok(*m, sv), ci < m.nsel, h == nhash(gname(sv, *m, ci as int)),
        grp_ok(sv, *m, tot, grep@, gt, ci as int), gidx_ok(sv, *m, grep@, *hm, gslot@, ov@),
    ensures
        r.0 <= grep@.len(),
        r.0 < grep@.len() ==> gname(sv, *m, grep@[r.0 as int] as int) == gname(sv, *m, ci as int),
        r.0 == grep@.len() ==> forall|g: int| 0 <= g < grep@.len() ==> gname(sv, *m, #[trigger] grep@[g] as int) != gname(sv, *m, ci as int),
        r.0 == grep@.len() && r.1 > 0 ==> r.1 - 1 < hm.nslots && occ(*hm, r.1 - 1) && hm.keys@[r.1 - 1] == h && gslot@[r.1 - 1] == 0,
        r.0 == grep@.len() && r.1 == 0 ==> taken(*hm, gslot@, h),
{
    let s = m.sel[ci];
    let ng = grep.len();
    proof { lemma_km_sizes(*hm); }
    let mut hs: usize = 0;
    match find(hm, h) {
        Some(x) => { hs = x + 1; },
        None => {},
    }
    if hs > 0 {
        let gs = gslot[hs - 1];
        if gs == 0 {
            proof {
                assert forall|g: int| 0 <= g < grep@.len() implies gname(sv, *m, #[trigger] grep@[g] as int) != gname(sv, *m, ci as int) by {
                    if gname(sv, *m, grep@[g] as int) == gname(sv, *m, ci as int) {
                        assert(gin(sv, *m, grep@, *hm, gslot@, ov@, g));
                        if exists|i: int| 0 <= i < ov@.len() && #[trigger] ov@[i] as int == g {
                            let i = choose|i: int| 0 <= i < ov@.len() && #[trigger] ov@[i] as int == g;
                            assert(taken(*hm, gslot@, nhash(gname(sv, *m, grep@[ov@[i] as int] as int))));
                            assert(hm.keys@[hs - 1] == h);
                        } else {
                            let y = choose|y: int| 0 <= y < hm.nslots && occ(*hm, y) && #[trigger] gslot@[y] == g + 1
                                && hm.keys@[y] == nhash(gname(sv, *m, grep@[g] as int));
                            lemma_km_unique(*hm, hs - 1, y);
                        }
                    }
                }
            }
            return (ng, hs);
        }
        proof { assert(gslot@[hs - 1] > 0 && occ(*hm, hs - 1)); }
        let g0 = gs - 1;
        if names_eq(c, m.sel[grep[g0]], s, Ghost(sv)) {
            return (g0, 0);
        }
    }
    let ghost slot_other = hs > 0 ==> gslot@[hs - 1] > 0
        && gname(sv, *m, grep@[gslot@[hs - 1] - 1] as int) != gname(sv, *m, ci as int);
    assert(slot_other);
    // the slot of `h` holds a group of another name, or the set misses `h`: scan the overflow list
    let no = ov.len();
    let mut i: usize = 0;
    while i < no
        invariant
            cols_ok(*c, sv), sup_ok(*m, sv), ci < m.nsel, s == m.sel@[ci as int], ng == grep@.len(), no == ov@.len(), i <= no,
            grp_ok(sv, *m, tot, grep@, gt, ci as int), gidx_ok(sv, *m, grep@, *hm, gslot@, ov@),
            forall|j: int| 0 <= j < i ==> gname(sv, *m, grep@[#[trigger] ov@[j] as int] as int) != gname(sv, *m, ci as int),
        decreases no - i,
    {
        let g = ov[i];
        proof { assert(ov@[i as int] < grep@.len()); }
        if names_eq(c, m.sel[grep[g]], s, Ghost(sv)) {
            return (g, 0);
        }
        i = i + 1;
    }
    proof {
        assert forall|g: int| 0 <= g < grep@.len() implies gname(sv, *m, #[trigger] grep@[g] as int) != gname(sv, *m, ci as int) by {
            if gname(sv, *m, grep@[g] as int) == gname(sv, *m, ci as int) {
                assert(gin(sv, *m, grep@, *hm, gslot@, ov@, g));
                if exists|i: int| 0 <= i < ov@.len() && #[trigger] ov@[i] as int == g {
                    let i = choose|i: int| 0 <= i < ov@.len() && #[trigger] ov@[i] as int == g;
                    assert(gname(sv, *m, grep@[ov@[i] as int] as int) != gname(sv, *m, ci as int));
                } else {
                    let y = choose|y: int| 0 <= y < hm.nslots && occ(*hm, y) && #[trigger] gslot@[y] == g + 1
                        && hm.keys@[y] == nhash(gname(sv, *m, grep@[g] as int));
                    if hs > 0 {
                        lemma_km_unique(*hm, hs - 1, y);
                    } else {
                        assert(km_has(*hm, h));
                    }
                }
            }
        }
        assert forall|x: int| 0 <= x < hm.nslots && occ(*hm, x) && #[trigger] hm.keys@[x] == h implies gslot@[x] > 0 by {
            if hs > 0 {
                lemma_km_unique(*hm, hs - 1, x);
            } else {
                assert(km_has(*hm, h));
            }
        }
    }
    (ng, 0)
}

/// Indexes the new last group `g` (name hash `h`; `grep0` the groups before it): in the free slot `hs - 1` of `h` when
/// `hs > 0`, else in the overflow list.
pub fn index_group(gslot: &mut Vec<usize>, ov: &mut Vec<usize>, hs: usize, h: u64, g: usize, Ghost(sv): Ghost<StoresView>,
    Ghost(m): Ghost<SupMap>, Ghost(grep0): Ghost<Seq<usize>>, Ghost(grep): Ghost<Seq<usize>>, Ghost(hm): Ghost<KeyMap>)
    requires
        gidx_ok(sv, m, grep0, hm, old(gslot)@, old(ov)@),
        g == grep0.len(), g < usize::MAX, grep.len() == g + 1, forall|x: int| 0 <= x < g ==> #[trigger] grep[x] == grep0[x],
        h == nhash(gname(sv, m, grep[g as int] as int)),
        hs > 0 ==> hs - 1 < hm.nslots && occ(hm, hs - 1) && hm.keys@[hs - 1] == h && old(gslot)@[hs - 1] == 0,
        hs == 0 ==> taken(hm, old(gslot)@, h),
    ensures gidx_ok(sv, m, grep, hm, final(gslot)@, final(ov)@),
{
    let ghost (gs0, ov0) = (gslot@, ov@);
    proof { lemma_km_sizes(hm); }
    if hs > 0 {
        gslot.set(hs - 1, g + 1);
    } else {
        ov.push(g);
    }
    let ghost (gs1, ov1) = (gslot@, ov@);
    proof {
        let xs = hs - 1;
        // the slots
        assert forall|x: int| 0 <= x < hm.nslots && occ(hm, x) && #[trigger] gs1[x] > 0
            implies gs1[x] <= grep.len() && nhash(gname(sv, m, grep[gs1[x] - 1] as int)) == hm.keys@[x] by {
            if hs > 0 && x == xs {
            } else {
                assert(gs1[x] == gs0[x]);
                assert(gs0[x] > 0);
                assert(grep[gs0[x] - 1] == grep0[gs0[x] - 1]);
            }
        }
        // a taken hash stays taken
        assert forall|k: u64| taken(hm, gs0, k) implies #[trigger] taken(hm, gs1, k) by {
            assert forall|x: int| 0 <= x < hm.nslots && occ(hm, x) && #[trigger] hm.keys@[x] == k implies gs1[x] > 0 by {
                if !(hs > 0 && x == xs) { assert(gs1[x] == gs0[x]); }
            }
        }
        // every group is indexed
        assert forall|y: int| 0 <= y < grep.len() implies #[trigger] gin(sv, m, grep, hm, gs1, ov1, y) by {
            if y < g {
                assert(grep[y] == grep0[y]);
                assert(gin(sv, m, grep0, hm, gs0, ov0, y));
                if exists|i: int| 0 <= i < ov0.len() && #[trigger] ov0[i] as int == y {
                    let i = choose|i: int| 0 <= i < ov0.len() && #[trigger] ov0[i] as int == y;
                    assert(ov1[i] == ov0[i]);
                } else {
                    let x = choose|x: int| 0 <= x < hm.nslots && occ(hm, x) && #[trigger] gs0[x] == y + 1
                        && hm.keys@[x] == nhash(gname(sv, m, grep0[y] as int));
                    if hs > 0 { assert(x != xs); }
                    assert(gs1[x] == y + 1);
                }
            } else if hs > 0 {
                assert(gs1[xs] == y + 1);
            } else {
                assert(ov1[ov0.len() as int] as int == y);
            }
        }
        // the overflow list
        assert forall|i: int| 0 <= i < ov1.len() implies (#[trigger] ov1[i]) < grep.len()
            && taken(hm, gs1, nhash(gname(sv, m, grep[ov1[i] as int] as int))) by {
            if i < ov0.len() {
                assert(ov1[i] == ov0[i]);
                assert(ov0[i] < grep0.len());
                assert(grep[ov0[i] as int] == grep0[ov0[i] as int]);
                assert(taken(hm, gs0, nhash(gname(sv, m, grep0[ov0[i] as int] as int))));
            } else {
                assert(ov1[i] == g);
            }
        }
    }
}

} // verus!
