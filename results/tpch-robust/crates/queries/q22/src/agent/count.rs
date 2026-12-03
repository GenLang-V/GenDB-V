//! The count: one task per customer range `[clo, chi)` (the ranges of the customer scan, whose group ids it reads).
//! Per row whose code hits and whose balance exceeds the threshold, it decides whether some orders row has the
//! row's key: by the merged mark of the key's slot (or its part's or range's mark), or, for a key without a slot,
//! by a scan of `o_custkey`. It
//! counts and sums the rows without orders per group id (`gparts_ok`).
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::ast::Literal;
use crate::gendb_entry::parallel::WorkerTask;
use crate::gendb_entry::stores::StoresView;
use crate::agent::common::rsum::*;
use crate::agent::common::split::*;
use crate::agent::common::zeroed::*;
use crate::agent::common::bitset::*;
use crate::agent::tables::*;
use crate::agent::normal::*;
use crate::agent::cols::*;
use crate::agent::codes::*;
use crate::agent::cscan::*;
use crate::agent::slots::*;
use crate::agent::omark::*;
use crate::agent::hmark::*;
use crate::agent::dmark::*;
use crate::agent::common::keytab::{pow2n, lemma_bits_below};

verus! {

/// The per-group counts and balance sums of the qualifying rows of `[lo, hi)`, with their bounds.
pub open spec fn gparts_ok(cnts: Seq<u64>, sums: Seq<i128>, sv: StoresView, ps: Seq<Literal>, lo: int, hi: int) -> bool {
    &&& cnts.len() == 7 && sums.len() == 7
    &&& forall|g: int| 0 <= g < 7 ==> #[trigger] cnts[g] as int == range_sum(lo, hi, gcnt_term(sv, ps, g))
            && sums[g] as int == range_sum(lo, hi, gsum_term(sv, ps, g))
            && cnts[g] <= hi - lo
            && -999_999_999_999_999 * (cnts[g] as int) <= sums[g] as int <= 999_999_999_999_999 * (cnts[g] as int)
}

/// The marks of the orders ranges: set `t` marks the slots of the keys of orders range `t` of `nsets` even ranges.
pub open spec fn sets_ok(sets: Seq<Vec<u64>>, m: SlotMap, sv: StoresView, nsets: int) -> bool {
    &&& 1 <= nsets
    &&& sets.len() == nsets
    &&& forall|t: int| 0 <= t < nsets ==>
            #[trigger] slots_marked(sets[t]@, m, ock(sv), split(n_o(sv) as int, nsets, t), split(n_o(sv) as int, nsets, t + 1))
}

/// A key with a slot has an orders row exactly when some set marks the slot.
#[verifier::spinoff_prover]
pub proof fn lemma_has_ord_slot(sets: Seq<Vec<u64>>, m: SlotMap, sv: StoresView, nsets: int, k: i64, s: int)
    requires sets_ok(sets, m, sv, nsets), map_wf(m), slot_of(m, k) == Some(s),
    ensures any_word(sets, nsets, s / 64, s % 64) == has_ord(sv, k as int),
{
    let n = n_o(sv) as int;
    lemma_slot_key(m, k, k);
    if any_word(sets, nsets, s / 64, s % 64) {
        let t = choose|t: int| 0 <= t < nsets && #[trigger] wbit(sets[t]@[s / 64], s % 64);
        assert(slots_marked(sets[t]@, m, ock(sv), split(n, nsets, t), split(n, nsets, t + 1)));
        assert(bit_at(sets[t]@, s));
        let j = choose|j: int| split(n, nsets, t) <= j < split(n, nsets, t + 1) && slot_of(m, #[trigger] ock(sv)[j]) == Some(s);
        lemma_split(n, nsets, t + 1, nsets);
        lemma_split(n, nsets, 0, t);
        lemma_slot_key(m, k, ock(sv)[j]);
        assert(ock(sv)[j] as int == k as int);
    }
    if has_ord(sv, k as int) {
        let j = choose|j: int| 0 <= j < n_o(sv) && #[trigger] ock(sv)[j] as int == k as int;
        let t = lemma_split_find(n, nsets, j);
        assert(slots_marked(sets[t]@, m, ock(sv), split(n, nsets, t), split(n, nsets, t + 1)));
        assert(ock(sv)[j] == k);
        assert(slot_in(m, ock(sv), s, split(n, nsets, t), split(n, nsets, t + 1)));
        assert(bit_at(sets[t]@, s));
        assert(wbit(sets[t]@[s / 64], s % 64));
    }
}

/// One count task.
pub struct CountTask {
    pub c: Cols,
    pub sv: Ghost<StoresView>,
    pub ps: Ghost<Seq<Literal>>,
    pub map: SlotMap,
    pub sets: Ghost<Seq<Vec<u64>>>,
    pub nsets: Ghost<int>,
    pub merged: Arc<Vec<Vec<u64>>>,
    pub lw: u64,
    pub wpp: usize,
    pub olists: Ghost<Seq<Vec<Vec<i64>>>>,
    pub nto: Ghost<int>,
    pub hits: Arc<Vec<Vec<u64>>>,
    pub parted: bool,
    pub dparted: bool,
    pub dlists: Ghost<Seq<Vec<Vec<u32>>>>,
    pub codes: Arc<Vec<Vec<u8>>>,
    pub t: usize,
    pub clo: usize,
    pub chi: usize,
    pub thr: i128,
}

/// The output of a count task.
pub struct CountOut {
    pub cnts: Vec<u64>,
    pub sums: Vec<i128>,
}

/// Whether some orders row has key `k`, by a scan of `o_custkey`.
#[verifier::spinoff_prover]
fn scan_orders(c: &Cols, k: i64, Ghost(sv): Ghost<StoresView>) -> (r: bool)
    requires cols_ok(*c, sv),
    ensures r == has_ord(sv, k as int),
    no_unwind
{
    let mut j: usize = 0;
    while j < c.no
        invariant j <= c.no, cols_ok(*c, sv), forall|j2: int| 0 <= j2 < j ==> #[trigger] ock(sv)[j2] as int != k as int,
        decreases c.no - j,
    {
        if c.ock[j] == k {
            return true;
        }
        j = j + 1;
    }
    false
}

/// The marks of the orders rows: the merged parts of the private slot bit sets; or, for a hashed map probed part by
/// part (`parted`), one bit set per table part from the scattered keys; or, for a dense map marked range by range
/// (`dparted`), one bit set per range of `2^lw` slots from the scattered slots.
pub open spec fn marks_ok(parted: bool, dparted: bool, map: SlotMap, sv: StoresView, sets: Seq<Vec<u64>>, nsets: int,
    merged: Seq<Vec<u64>>, lw: u64, wpp: usize, olists: Seq<Vec<Vec<i64>>>, nto: int, hits: Seq<Vec<u64>>,
    dl: Seq<Vec<Vec<u32>>>) -> bool {
    &&& !parted && !dparted ==> sets_ok(sets, map, sv, nsets) && parts_ok(merged, wpp as int, nwords(map.nslots as int), sets)
        && lw < 64 && wpp as int == pow2n(lw)
    &&& parted ==> !dparted && !map.dense && !map.ranked && scatters_ok(olists, sv, nto, map.lp) && hits_ok(hits, olists, map)
    &&& dparted ==> !parted && 1 <= lw <= 30 && dscatters_ok(dl, map, sv, nto, pow2n(lw)) && dhits_ok(hits, dl, map, pow2n(lw))
}

/// Whether some orders row has key `k`: the mark of its slot (or position), or a scan for a key without one.
#[verifier::spinoff_prover]
fn ordered(c: &Cols, parted: bool, dparted: bool, map: &SlotMap, merged: &Vec<Vec<u64>>, lw: u64, wpp: usize,
    hits: &Vec<Vec<u64>>, k: i64, Ghost(sv): Ghost<StoresView>, Ghost(sets): Ghost<Seq<Vec<u64>>>, Ghost(nsets): Ghost<int>,
    Ghost(olists): Ghost<Seq<Vec<Vec<i64>>>>, Ghost(nto): Ghost<int>, Ghost(dl): Ghost<Seq<Vec<Vec<u32>>>>) -> (r: bool)
    requires
        cols_ok(*c, sv), map_wf(*map), marks_ok(parted, dparted, *map, sv, sets, nsets, merged@, lw, wpp, olists, nto, hits@, dl),
    ensures r == has_ord(sv, k as int),
    no_unwind
{
    if dparted {
        match slot_lookup(map, k) {
            Some(s) => {
                let ghost ps = pow2n(lw);
                proof {
                    vstd::arithmetic::power2::lemma_pow2_pos(lw as nat);
                    lemma_dhit_has_ord(hits@, dl, *map, sv, nto, ps, k, s as int);
                    vstd::bits::lemma_u64_shr_is_div(s, lw);
                }
                let q = s >> lw;
                proof {
                    assert(q as int == s as int / ps);
                    assert((q as int) * ps <= s as int) by (nonlinear_arith) requires q as int == s as int / ps, ps > 0, s >= 0;
                    vstd::bits::lemma_u64_shl_is_mul(q, lw);
                }
                let o = s - (q << lw);
                proof {
                    assert(o as int == s as int - (s as int / ps) * ps);
                    assert(dpart_marked(hits@[q as int]@, dl, q as int, ps));
                    lemma_bits_below(hits@[q as int]@, ps);
                    assert(in_bits(hits@[q as int]@, o as int));
                }
                let _nh = hits.len();
                proof { assert((q as int) < _nh as int); }
                let qu = q as usize;
                proof { assert(qu as int == q as int); }
                let r = test_bit(&hits[qu], o);
                proof { assert(r == bit_at(hits@[q as int]@, s as int - (s as int / ps) * ps)); }
                r
            },
            None => scan_orders(c, k, Ghost(sv)),
        }
    } else if !parted {
        match slot_lookup(map, k) {
            Some(s) => {
                proof {
                    lemma_slot_key(*map, k, k);
                    lemma_has_ord_slot(sets, *map, sv, nsets, k, s as int);
                    vstd::arithmetic::div_mod::lemma_div_is_ordered(s as int, map.nslots as int, 64);
                }
                test_merged(merged, lw, wpp, s, Ghost(nwords(map.nslots as int)), Ghost(sets))
            },
            None => scan_orders(c, k, Ghost(sv)),
        }
    } else {
        match hashed_pos(map, k) {
            Some(pj) => {
                let (p, j) = pj;
                proof {
                    lemma_hit_has_ord(hits@, olists, *map, sv, nto, k, p as int, j as int);
                    assert(part_marked(hits@[p as int]@, olists, (*map.parts)@[p as int], p as int, map.lp));
                    lemma_bits_below(hits@[p as int]@, (*map.parts)@[p as int].keys@.len() as int);
                }
                test_bit(&hits[p], j as u64)
            },
            None => scan_orders(c, k, Ghost(sv)),
        }
    }
}

impl WorkerTask for CountTask {
    type Output = CountOut;

    open spec fn pre(&self) -> bool {
        &&& cols_ok(self.c, self.sv@)
        &&& map_wf(self.map)
        &&& marks_ok(self.parted, self.dparted, self.map, self.sv@, self.sets@, self.nsets@, (*self.merged)@, self.lw, self.wpp,
                self.olists@, self.nto@, (*self.hits)@, self.dlists@)
        &&& self.t < (*self.codes)@.len()
        &&& codes_ok((*self.codes)@[self.t as int]@, self.sv@, self.ps@, self.clo as int, self.chi as int)
        &&& self.clo <= self.chi <= self.c.nc
        &&& avg_n(self.sv@, self.ps@) > 0
        &&& self.thr as int == thr(self.sv@, self.ps@)
    }

    open spec fn post(&self, out: CountOut) -> bool {
        gparts_ok(out.cnts@, out.sums@, self.sv@, self.ps@, self.clo as int, self.chi as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.clo as u64, self.chi as u64)
    }

    fn run(self) -> (out: CountOut) {
        let CountTask { c, sv, ps, map, sets, nsets, merged, lw, wpp, olists, nto, hits, parted, dparted, dlists, codes, t, clo, chi,
            thr: threshold } = self;
        let ghost (sv, ps, sets, nsets, olists, nto, dl) = (sv@, ps@, sets@, nsets@, olists@, nto@, dlists@);
        let hits: &Vec<Vec<u64>> = &*hits;
        let codes: &Vec<u8> = &codes[t];
        let merged: &Vec<Vec<u64>> = &*merged;
        let mut cnts: Vec<u64> = zeros_u64(7);
        let mut sums: Vec<i128> = zeros_i128(7);
        proof {
            assert forall|g: int| 0 <= g < 7 implies #[trigger] cnts@[g] as int == range_sum(clo as int, clo as int, gcnt_term(sv, ps, g))
                && sums@[g] as int == range_sum(clo as int, clo as int, gsum_term(sv, ps, g)) by {
                assert(range_sum(clo as int, clo as int, gcnt_term(sv, ps, g)) == 0);
                assert(range_sum(clo as int, clo as int, gsum_term(sv, ps, g)) == 0);
            }
        }
        let mut i = clo;
        while i < chi
            invariant
                clo <= i <= chi, chi <= c.nc, cols_ok(c, sv), map_wf(map),
                marks_ok(parted, dparted, map, sv, sets, nsets, merged@, lw, wpp, olists, nto, hits@, dl),
                codes_ok(codes@, sv, ps, clo as int, chi as int),
                avg_n(sv, ps) > 0, threshold as int == thr(sv, ps),
                gparts_ok(cnts@, sums@, sv, ps, clo as int, i as int),
            decreases chi - i,
        {
            let g = codes[i - clo];
            let ghost (c0, s0) = (cnts@, sums@);
            proof {
                assert(codes@[i - clo] == gid(sv, ps, i as int));
                lemma_grp(ps, code_of(sv, i as int));
                assert(num15(bal(sv)[i as int]));
            }
            let mut qualifies = false;
            if g < NONE {
                let v = c.bal[i];
                if v > threshold {
                    let k = c.cck[i];
                    if !ordered(&c, parted, dparted, &map, merged, lw, wpp, hits, k, Ghost(sv), Ghost(sets), Ghost(nsets),
                        Ghost(olists), Ghost(nto), Ghost(dl)) {
                        let gi = g as usize;
                        proof {
                            assert(cnts@[gi as int] <= i - clo);
                            let cg = cnts@[gi as int] as int;
                            let sg = sums@[gi as int] as int;
                            assert(sg + v as int <= 999_999_999_999_999 * (cg + 1)) by (nonlinear_arith)
                                requires sg <= 999_999_999_999_999 * cg, v < 1_000_000_000_000_000;
                            assert(sg + v as int >= -999_999_999_999_999 * (cg + 1)) by (nonlinear_arith)
                                requires sg >= -999_999_999_999_999 * cg, v > -1_000_000_000_000_000;
                            assert(999_999_999_999_999 * (cg + 1) < 0x7fff_ffff_ffff_ffff_ffff_ffff_ffff_ffff)
                                by (nonlinear_arith) requires cg + 1 <= 0x2000_0000_0000_0000;
                        }
                        cnts.set(gi, cnts[gi] + 1);
                        sums.set(gi, sums[gi] + v);
                        qualifies = true;
                    }
                }
            }
            proof {
                assert(qualifies == qual(sv, ps, i as int));
                assert forall|g2: int| 0 <= g2 < 7 implies #[trigger] cnts@[g2] as int == range_sum(clo as int, i + 1, gcnt_term(sv, ps, g2))
                    && sums@[g2] as int == range_sum(clo as int, i + 1, gsum_term(sv, ps, g2))
                    && cnts@[g2] <= i + 1 - clo
                    && -999_999_999_999_999 * (cnts@[g2] as int) <= sums@[g2] as int <= 999_999_999_999_999 * (cnts@[g2] as int) by {
                    lemma_range_sum_step(clo as int, i as int, gcnt_term(sv, ps, g2));
                    lemma_range_sum_step(clo as int, i as int, gsum_term(sv, ps, g2));
                    assert(c0[g2] as int == range_sum(clo as int, i as int, gcnt_term(sv, ps, g2)));
                    if !(qualifies && g2 == g as int) {
                        assert(cnts@[g2] == c0[g2] && sums@[g2] == s0[g2]);
                    }
                }
            }
            i = i + 1;
        }
        CountOut { cnts, sums }
    }
}

} // verus!
