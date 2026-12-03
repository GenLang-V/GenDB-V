//! The orders side of the anti-join under a dense slot map with many slots, partitioned by slot range so that each
//! range's bit set stays in one task's caches (no private bit set of the whole map per orders task, no merge):
//! - `DScatterTask`, one per orders range `[olo, ohi)`: the slots of its rows' keys, split by range of `ps` slots
//!   (`dscattered`);
//! - `DPartMarkTask`, one per range `p`: a bit set of the slots `p * ps ..` that marks exactly the slots that every
//!   scatter task put in list `p` (`dpart_marked`).
//! A key with slot `s` has an orders row exactly when bit `s - p * ps` of range `p = s / ps` is set
//! (`lemma_dhit_has_ord`).
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::WorkerTask;
use crate::gendb_entry::stores::StoresView;
use crate::agent::common::bitset::*;
use crate::agent::common::split::*;
use crate::agent::common::keytab::*;
use crate::agent::tables::*;
use crate::agent::normal::*;
use crate::agent::slots::*;
use crate::agent::omark::*;

verus! {

/// The list holds slot `s`.
pub open spec fn in_list32(l: Seq<u32>, s: int) -> bool {
    exists|x: int| 0 <= x < l.len() && #[trigger] l[x] as int == s
}

/// The ranges of `ps` slots of a map: `nslots / ps + 1`.
pub open spec fn nranges(m: SlotMap, ps: int) -> int { m.nslots as int / ps + 1 }

/// `lists[p]` holds slots of range `p` that keys of `keys[lo..hi)` have, and the slot of every key of the range
/// with one is in its range's list.
pub open spec fn dscattered(lists: Seq<Vec<u32>>, m: SlotMap, keys: Seq<i64>, lo: int, hi: int, ps: int) -> bool {
    &&& lists.len() == nranges(m, ps)
    &&& forall|p: int, x: int| 0 <= p < lists.len() && 0 <= x < lists[p]@.len() ==>
            slot_in(m, keys, #[trigger] lists[p]@[x] as int, lo, hi)
    &&& forall|j: int| lo <= j < hi ==> (slot_of(m, #[trigger] keys[j]) matches Some(s) ==> in_list32(lists[s / ps]@, s))
}

/// One scatter task.
pub struct DScatterTask {
    pub keys: &'static [i64],
    pub map: SlotMap,
    pub olo: usize,
    pub ohi: usize,
    pub shift: u64,
    pub np: usize,
}

impl WorkerTask for DScatterTask {
    type Output = Vec<Vec<u32>>;

    open spec fn pre(&self) -> bool {
        &&& map_wf(self.map) && self.map.dense && self.map.nslots <= 0x1_0000_0000
        &&& 1 <= self.shift <= 30
        &&& self.np as int == nranges(self.map, pow2n(self.shift))
        &&& self.olo <= self.ohi <= self.keys@.len()
    }

    open spec fn post(&self, out: Vec<Vec<u32>>) -> bool {
        dscattered(out@, self.map, self.keys@, self.olo as int, self.ohi as int, pow2n(self.shift))
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.olo as u64, self.ohi as u64)
    }

    fn run(self) -> (out: Vec<Vec<u32>>) {
        let DScatterTask { keys, map, olo, ohi, shift, np } = self;
        let ghost ps = pow2n(shift);
        proof {
            vstd::arithmetic::power2::lemma_pow2_pos(shift as nat);
            vstd::arithmetic::div_mod::lemma_div_pos_is_pos(map.nslots as int, ps);
        }
        // lists sized for an even split, so that they rarely grow
        let per = (ohi - olo) / np;
        let per = if per < 0x1_0000 { per + 16 } else { per };
        let mut out: Vec<Vec<u32>> = Vec::with_capacity(np);
        let mut p: usize = 0;
        while p < np
            invariant p <= np, out@.len() == p, forall|q: int| 0 <= q < p ==> (#[trigger] out@[q])@.len() == 0,
            decreases np - p,
        {
            out.push(Vec::with_capacity(per));
            p = p + 1;
        }
        let mut j = olo;
        while j < ohi
            invariant
                olo <= j <= ohi, ohi <= keys@.len(), 1 <= shift <= 30, ps == pow2n(shift), ps > 0,
                map_wf(map), map.dense, map.nslots <= 0x1_0000_0000,
                np as int == nranges(map, ps), out@.len() == np,
                forall|p: int, x: int| 0 <= p < out@.len() && 0 <= x < out@[p]@.len() ==>
                    slot_in(map, keys@, #[trigger] out@[p]@[x] as int, olo as int, j as int),
                forall|j2: int| olo <= j2 < j ==> (slot_of(map, #[trigger] keys@[j2]) matches Some(s) ==> in_list32(out@[s / ps]@, s)),
            decreases ohi - j,
        {
            let k = keys[j];
            let r = slot_lookup(&map, k);
            proof { lemma_slot_key(map, k, k); }
            let ghost before = out@;
            if let Some(s) = r {
                let p = s >> shift;
                proof {
                    vstd::bits::lemma_u64_shr_is_div(s, shift);
                    assert(p as int == s as int / ps);
                    vstd::arithmetic::div_mod::lemma_div_is_ordered(s as int, map.nslots as int, ps);
                    assert((p as int) < np as int);
                }
                let pu = p as usize;
                let ghost lb = out@[pu as int]@;
                out[pu].push(s as u32);
                proof {
                    assert(out@[pu as int]@ == lb.push(s as u32));
                    assert forall|q: int| 0 <= q < out@.len() && q != pu as int implies #[trigger] out@[q] == before[q] by {}
                    assert forall|q: int, x: int| 0 <= q < out@.len() && 0 <= x < out@[q]@.len() implies
                        slot_in(map, keys@, #[trigger] out@[q]@[x] as int, olo as int, j + 1) by {
                        if q == pu as int && x == lb.len() {
                            assert(out@[q]@[x] as int == s as int);
                            assert(slot_of(map, keys@[j as int]) == Some(s as int));
                        } else {
                            assert(out@[q]@[x] == before[q]@[x]);
                            let jj = choose|jj: int| olo <= jj < j && slot_of(map, #[trigger] keys@[jj]) == Some(before[q]@[x] as int);
                            assert(slot_in(map, keys@, out@[q]@[x] as int, olo as int, j + 1));
                        }
                    }
                    assert forall|j2: int| olo <= j2 < j + 1 implies
                        (slot_of(map, #[trigger] keys@[j2]) matches Some(s2) ==> in_list32(out@[s2 / ps]@, s2)) by {
                        if let Some(s2) = slot_of(map, keys@[j2]) {
                            if j2 == j {
                                assert(out@[pu as int]@[lb.len() as int] as int == s2);
                            } else {
                                assert(in_list32(before[s2 / ps]@, s2));
                                let x = choose|x: int| 0 <= x < before[s2 / ps]@.len() && #[trigger] before[s2 / ps]@[x] as int == s2;
                                if s2 / ps == pu as int {
                                    assert(out@[s2 / ps]@[x] == before[s2 / ps]@[x]);
                                } else {
                                    assert(out@[s2 / ps] == before[s2 / ps]);
                                }
                            }
                        }
                    }
                }
            } else {
                proof {
                    assert forall|j2: int| olo <= j2 < j + 1 implies
                        (slot_of(map, #[trigger] keys@[j2]) matches Some(s2) ==> in_list32(out@[s2 / ps]@, s2)) by {}
                    assert forall|q: int, x: int| 0 <= q < out@.len() && 0 <= x < out@[q]@.len() implies
                        slot_in(map, keys@, #[trigger] out@[q]@[x] as int, olo as int, j + 1) by {
                        let jj = choose|jj: int| olo <= jj < j && slot_of(map, #[trigger] keys@[jj]) == Some(out@[q]@[x] as int);
                    }
                }
            }
            j = j + 1;
        }
        out
    }
}

/// Some slot `s` is in list `p` of the first `t_hi` scatter outputs (or among the first `x_hi` slots of list `p` of
/// output `t_hi`).
pub open spec fn dpart_hit(dl: Seq<Vec<Vec<u32>>>, p: int, s: int, t_hi: int, x_hi: int) -> bool {
    ||| exists|t: int, x: int| 0 <= t < t_hi && 0 <= x < dl[t]@[p]@.len() && #[trigger] dl[t]@[p]@[x] as int == s
    ||| exists|x: int| 0 <= x < x_hi && #[trigger] dl[t_hi]@[p]@[x] as int == s
}

/// The bit set of range `p` marks exactly the slots of the range in some list `p`.
pub open spec fn dpart_marked(bits: Seq<u64>, dl: Seq<Vec<Vec<u32>>>, p: int, ps: int) -> bool {
    &&& bits.len() == ps / 64 + 1
    &&& forall|o: int| 0 <= o < ps ==> (#[trigger] bit_at(bits, o) == dpart_hit(dl, p, p * ps + o, dl.len() as int, 0))
}

/// One range-marking task.
pub struct DPartMarkTask {
    pub dlists: Arc<Vec<Vec<Vec<u32>>>>,
    pub p: usize,
    pub shift: u64,
}

impl WorkerTask for DPartMarkTask {
    type Output = Vec<u64>;

    open spec fn pre(&self) -> bool {
        &&& 1 <= self.shift <= 30
        &&& self.p <= 0x1_0000_0000
        &&& forall|t: int| 0 <= t < (*self.dlists)@.len() ==> self.p < (#[trigger] (*self.dlists)@[t])@.len()
    }

    open spec fn post(&self, out: Vec<u64>) -> bool {
        dpart_marked(out@, (*self.dlists)@, self.p as int, pow2n(self.shift))
    }

    fn declared_rows(&self) -> (u64, u64) {
        let q = self.p as u64;
        (q, if q < u64::MAX { q + 1 } else { q })
    }

    fn run(self) -> (out: Vec<u64>) {
        let dl: &Vec<Vec<Vec<u32>>> = &*self.dlists;
        let (p, shift) = (self.p, self.shift);
        let psz = pow2_exec(shift);
        let ghost ps = pow2n(shift);
        proof {
            vstd::arithmetic::power2::lemma_pow2_pos(shift as nat);
            vstd::arithmetic::power2::lemma_pow2_strictly_increases(shift as nat, 31);
            vstd::arithmetic::power2::lemma2_to64();
            assert((p as int) * (psz as int) <= 0x1_0000_0000 * 0x8000_0000) by (nonlinear_arith)
                requires p <= 0x1_0000_0000, psz <= 0x8000_0000;
        }
        let ps64 = psz as u64;
        let base = (p as u64) * ps64;
        let mut bits: Vec<u64> = vec![0u64; psz / 64 + 1];
        proof {
            assert forall|w: int| 0 <= w < bits@.len() implies #[trigger] bits@[w] == 0u64 by {
                assert(vstd::pervasive::cloned(0u64, bits@[w]));
            }
            lemma_bits_below(bits@, ps);
            lemma_zero_bits(bits@);
        }
        let nt = dl.len();
        let mut t: usize = 0;
        while t < nt
            invariant
                t <= nt, nt == dl@.len(), bits@.len() == ps / 64 + 1, ps == psz as int, ps64 as int == ps, ps > 0,
                base as int == (p as int) * ps,
                forall|t2: int| 0 <= t2 < dl@.len() ==> p < (#[trigger] dl@[t2])@.len(),
                forall|o: int| 0 <= o < ps ==> in_bits(bits@, o),
                forall|o: int| 0 <= o < ps ==> (#[trigger] bit_at(bits@, o) == dpart_hit(dl@, p as int, p * ps + o, t as int, 0)),
            decreases nt - t,
        {
            let l = &dl[t][p];
            let mut x: usize = 0;
            while x < l.len()
                invariant
                    x <= l@.len(), t < nt, nt == dl@.len(), l@ == dl@[t as int]@[p as int]@,
                    bits@.len() == ps / 64 + 1, ps64 as int == ps, ps > 0, base as int == (p as int) * ps,
                    forall|t2: int| 0 <= t2 < dl@.len() ==> p < (#[trigger] dl@[t2])@.len(),
                    forall|o: int| 0 <= o < ps ==> in_bits(bits@, o),
                    forall|o: int| 0 <= o < ps ==> (#[trigger] bit_at(bits@, o) == dpart_hit(dl@, p as int, p * ps + o, t as int, x as int)),
                decreases l@.len() - x,
            {
                let s = l[x] as u64;
                let ghost before = bits@;
                if s >= base && s - base < ps64 {
                    test_set(&mut bits, s - base);
                }
                proof {
                    assert forall|o: int| 0 <= o < ps implies (#[trigger] bit_at(bits@, o) == dpart_hit(dl@, p as int, p * ps + o, t as int, x + 1)) by {
                        assert(in_bits(before, o));
                        if p * ps + o == s as int {
                            assert(dpart_hit(dl@, p as int, p * ps + o, t as int, x + 1));
                        } else {
                            assert(bit_at(bits@, o) == bit_at(before, o));
                            if dpart_hit(dl@, p as int, p * ps + o, t as int, x + 1) {
                                if !dpart_hit(dl@, p as int, p * ps + o, t as int, x as int) {
                                    let x2 = choose|x2: int| 0 <= x2 < x + 1 && #[trigger] dl@[t as int]@[p as int]@[x2] as int == p * ps + o;
                                    assert(x2 < x);
                                }
                            }
                        }
                    }
                    assert forall|o: int| 0 <= o < ps implies in_bits(bits@, o) by { assert(in_bits(before, o)); }
                }
                x = x + 1;
            }
            proof {
                assert forall|o: int| 0 <= o < ps implies (#[trigger] bit_at(bits@, o) == dpart_hit(dl@, p as int, p * ps + o, t + 1, 0)) by {
                    let s = p * ps + o;
                    if dpart_hit(dl@, p as int, s, t as int, l@.len() as int) {
                        if !(exists|t2: int, x2: int| 0 <= t2 < t && 0 <= x2 < dl@[t2]@[p as int]@.len() && #[trigger] dl@[t2]@[p as int]@[x2] as int == s) {
                            let x2 = choose|x2: int| 0 <= x2 < l@.len() && #[trigger] dl@[t as int]@[p as int]@[x2] as int == s;
                            assert(dl@[t as int]@[p as int]@[x2] as int == s);
                        }
                    }
                    if dpart_hit(dl@, p as int, s, t + 1, 0) {
                        let (t2, x2) = choose|t2: int, x2: int| 0 <= t2 < t + 1 && 0 <= x2 < dl@[t2]@[p as int]@.len() && #[trigger] dl@[t2]@[p as int]@[x2] as int == s;
                        if t2 < t {
                            assert(dpart_hit(dl@, p as int, s, t as int, l@.len() as int));
                        } else {
                            assert(dpart_hit(dl@, p as int, s, t as int, l@.len() as int));
                        }
                    }
                }
            }
            t = t + 1;
        }
        bits
    }
}

/// The scatter outputs of the `nt` even orders ranges.
pub open spec fn dscatters_ok(dl: Seq<Vec<Vec<u32>>>, m: SlotMap, sv: StoresView, nt: int, ps: int) -> bool {
    &&& 1 <= nt && dl.len() == nt
    &&& forall|t: int| 0 <= t < nt ==>
            #[trigger] dscattered(dl[t]@, m, ock(sv), split(n_o(sv) as int, nt, t), split(n_o(sv) as int, nt, t + 1), ps)
}

/// The range bit sets of a dense map.
pub open spec fn dhits_ok(hits: Seq<Vec<u64>>, dl: Seq<Vec<Vec<u32>>>, m: SlotMap, ps: int) -> bool {
    &&& hits.len() == nranges(m, ps)
    &&& forall|p: int| 0 <= p < hits.len() ==> #[trigger] dpart_marked(hits[p]@, dl, p, ps)
}

/// A key with slot `s` has an orders row exactly when bit `s - q * ps` of range `q = s / ps` is set.
#[verifier::spinoff_prover]
pub proof fn lemma_dhit_has_ord(hits: Seq<Vec<u64>>, dl: Seq<Vec<Vec<u32>>>, m: SlotMap, sv: StoresView, nt: int, ps: int,
    k: i64, s: int)
    requires
        map_wf(m), ps > 0, dscatters_ok(dl, m, sv, nt, ps), dhits_ok(hits, dl, m, ps), slot_of(m, k) == Some(s),
    ensures
        0 <= s / ps < hits.len(), 0 <= s - (s / ps) * ps < ps,
        bit_at(hits[s / ps]@, s - (s / ps) * ps) == has_ord(sv, k as int),
{
    let n = n_o(sv) as int;
    let q = s / ps;
    let o = s - q * ps;
    lemma_slot_key(m, k, k);
    vstd::arithmetic::div_mod::lemma_div_is_ordered(s, m.nslots as int, ps);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(s, ps);
    vstd::arithmetic::div_mod::lemma_div_pos_is_pos(s, ps);
    vstd::arithmetic::div_mod::lemma_mod_pos_bound(s, ps);
    assert(q * ps == ps * q) by (nonlinear_arith);
    assert(o == s % ps);
    assert(q * ps + o == s);
    assert(dpart_marked(hits[q]@, dl, q, ps));
    if bit_at(hits[q]@, o) {
        assert(dpart_hit(dl, q, s, nt, 0));
        let (t, x) = choose|t: int, x: int| 0 <= t < nt && 0 <= x < dl[t]@[q]@.len() && #[trigger] dl[t]@[q]@[x] as int == s;
        assert(dscattered(dl[t]@, m, ock(sv), split(n, nt, t), split(n, nt, t + 1), ps));
        assert(slot_in(m, ock(sv), dl[t]@[q]@[x] as int, split(n, nt, t), split(n, nt, t + 1)));
        let jj = choose|jj: int| split(n, nt, t) <= jj < split(n, nt, t + 1) && slot_of(m, #[trigger] ock(sv)[jj]) == Some(s);
        lemma_split(n, nt, t + 1, nt);
        lemma_split(n, nt, 0, t);
        lemma_slot_key(m, k, ock(sv)[jj]);
        assert(ock(sv)[jj] as int == k as int);
        assert(has_ord(sv, k as int));
    }
    if has_ord(sv, k as int) {
        let jj = choose|jj: int| 0 <= jj < n_o(sv) && #[trigger] ock(sv)[jj] as int == k as int;
        let t = lemma_split_find(n, nt, jj);
        assert(dscattered(dl[t]@, m, ock(sv), split(n, nt, t), split(n, nt, t + 1), ps));
        assert(ock(sv)[jj] == k);
        assert(in_list32(dl[t]@[q]@, s));
        let x = choose|x: int| 0 <= x < dl[t]@[q]@.len() && #[trigger] dl[t]@[q]@[x] as int == s;
        assert(dpart_hit(dl, q, q * ps + o, nt, 0));
    }
}

} // verus!
