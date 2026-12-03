//! The orders side of the anti-join under a hashed slot map, partitioned by hash part so that each part of the
//! table is probed by one task while it is in that task's caches:
//! - `ScatterTask`, one per orders range `[olo, ohi)`: the keys of its rows, split by hash part (`scattered`);
//! - `PartMarkTask`, one per part `p`: a bit set of the part's positions that marks exactly the positions found
//!   for the keys that every scatter task put in list `p` (`part_marked`).
//! A key with position `j` in part `p` has an orders row exactly when bit `j` of part `p`'s set is set
//! (`lemma_hit_has_ord`).
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::WorkerTask;
use crate::gendb_entry::stores::StoresView;
use crate::agent::common::bitset::*;
use crate::agent::common::split::*;
use crate::agent::common::keytab::*;
use crate::agent::common::slice_marks::key_in;
use crate::agent::tables::*;
use crate::agent::normal::*;
use crate::agent::slots::*;

verus! {

/// The list holds key `k`.
pub open spec fn in_list(l: Seq<i64>, k: i64) -> bool {
    exists|x: int| 0 <= x < l.len() && #[trigger] l[x] == k
}

/// `lists[p]` holds keys of part `p` of `keys[lo..hi)` only, and every key of the range is in its part's list.
pub open spec fn scattered(lists: Seq<Vec<i64>>, keys: Seq<i64>, lo: int, hi: int, lp: u64) -> bool {
    &&& lists.len() == pow2n(lp)
    &&& forall|p: int, x: int| 0 <= p < lists.len() && 0 <= x < lists[p]@.len() ==>
            part_of(khash(#[trigger] lists[p]@[x]), lp) == p && key_in(keys, lists[p]@[x] as int, lo, hi)
    &&& forall|j: int| lo <= j < hi ==> in_list(lists[part_of(khash(#[trigger] keys[j]), lp)]@, keys[j])
}

/// One scatter task.
pub struct ScatterTask {
    pub keys: &'static [i64],
    pub olo: usize,
    pub ohi: usize,
    pub lp: u64,
}

impl WorkerTask for ScatterTask {
    type Output = Vec<Vec<i64>>;

    open spec fn pre(&self) -> bool {
        &&& 1 <= self.lp <= 16
        &&& self.olo <= self.ohi <= self.keys@.len()
    }

    open spec fn post(&self, out: Vec<Vec<i64>>) -> bool {
        scattered(out@, self.keys@, self.olo as int, self.ohi as int, self.lp)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.olo as u64, self.ohi as u64)
    }

    fn run(self) -> (out: Vec<Vec<i64>>) {
        let ScatterTask { keys, olo, ohi, lp } = self;
        let np = pow2_exec(lp);
        // lists sized for an even split, so that they rarely grow
        proof {
            vstd::arithmetic::power2::lemma_pow2_pos(lp as nat);
            vstd::arithmetic::power2::lemma_pow2_strictly_increases(lp as nat, 17);
            vstd::arithmetic::power2::lemma2_to64();
        }
        proof {
            vstd::arithmetic::power2::lemma_pow2_strictly_increases(0, lp as nat);
            assert((ohi - olo) / (np as int) <= (ohi - olo) / 2) by (nonlinear_arith) requires np >= 2, ohi >= olo;
        }
        let per = (ohi - olo) / np + 16;
        let mut out: Vec<Vec<i64>> = Vec::with_capacity(np);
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
                olo <= j <= ohi, ohi <= keys@.len(), 1 <= lp <= 16, np as int == pow2n(lp), out@.len() == np,
                forall|p: int, x: int| 0 <= p < out@.len() && 0 <= x < out@[p]@.len() ==>
                    part_of(khash(#[trigger] out@[p]@[x]), lp) == p && key_in(keys@, out@[p]@[x] as int, olo as int, j as int),
                forall|j2: int| olo <= j2 < j ==> in_list(out@[part_of(khash(#[trigger] keys@[j2]), lp)]@, keys@[j2]),
            decreases ohi - j,
        {
            let k = keys[j];
            let h = hash_key(k);
            proof { lemma_shr_bound(h, lp); }
            let p = (h >> (64 - lp)) as usize;
            let ghost before = out@;
            let ghost lb = out@[p as int]@;
            out[p].push(k);
            proof {
                assert(out@[p as int]@ == lb.push(k));
                assert forall|q: int| 0 <= q < out@.len() && q != p as int implies #[trigger] out@[q] == before[q] by {}
                assert forall|q: int, x: int| 0 <= q < out@.len() && 0 <= x < out@[q]@.len() implies
                    part_of(khash(#[trigger] out@[q]@[x]), lp) == q && key_in(keys@, out@[q]@[x] as int, olo as int, j + 1) by {
                    if q == p as int && x == lb.len() {
                        assert(out@[q]@[x] == k);
                        assert(key_in(keys@, k as int, olo as int, j + 1));
                    } else {
                        assert(out@[q]@[x] == before[q]@[x]);
                        let jj = choose|jj: int| olo <= jj < j && #[trigger] keys@[jj] as int == before[q]@[x] as int;
                        assert(key_in(keys@, out@[q]@[x] as int, olo as int, j + 1));
                    }
                }
                assert forall|j2: int| olo <= j2 < j + 1 implies in_list(out@[part_of(khash(#[trigger] keys@[j2]), lp)]@, keys@[j2]) by {
                    let q = part_of(khash(keys@[j2]), lp);
                    if j2 == j {
                        assert(out@[q]@[lb.len() as int] == k);
                    } else {
                        assert(in_list(before[q]@, keys@[j2]));
                        let x = choose|x: int| 0 <= x < before[q]@.len() && #[trigger] before[q]@[x] == keys@[j2];
                        assert(out@[q]@[x] == before[q]@[x]);
                    }
                }
            }
            j = j + 1;
        }
        out
    }
}

/// Some key of list `p` of the first `t_hi` scatter outputs (and of the first `x_hi` keys of output `t_hi`) has
/// position `j` in the part `part`.
pub open spec fn part_hit(olists: Seq<Vec<Vec<i64>>>, part: KeyPart, p: int, lp: u64, j: int, t_hi: int, x_hi: int) -> bool {
    ||| exists|t: int, x: int| 0 <= t < t_hi && 0 <= x < olists[t]@[p]@.len()
            && find_in(part, khash(#[trigger] olists[t]@[p]@[x]) << lp, olists[t]@[p]@[x]) == Some(j)
    ||| exists|x: int| 0 <= x < x_hi && find_in(part, khash(#[trigger] olists[t_hi]@[p]@[x]) << lp, olists[t_hi]@[p]@[x]) == Some(j)
}

/// The bit set marks exactly the positions of part `p` found for the keys of every list `p`.
pub open spec fn part_marked(bits: Seq<u64>, olists: Seq<Vec<Vec<i64>>>, part: KeyPart, p: int, lp: u64) -> bool {
    &&& bits.len() == part.keys@.len() / 64 + 1
    &&& forall|j: int| 0 <= j < part.keys@.len() ==> (#[trigger] bit_at(bits, j) == part_hit(olists, part, p, lp, j, olists.len() as int, 0))
}

/// One part-marking task.
pub struct PartMarkTask {
    pub olists: Arc<Vec<Vec<Vec<i64>>>>,
    pub parts: Arc<Vec<KeyPart>>,
    pub p: usize,
    pub lp: u64,
}

impl WorkerTask for PartMarkTask {
    type Output = Vec<u64>;

    open spec fn pre(&self) -> bool {
        &&& 1 <= self.lp <= 16
        &&& self.p < (*self.parts)@.len()
        &&& part_wf((*self.parts)@[self.p as int])
        &&& forall|t: int| 0 <= t < (*self.olists)@.len() ==> self.p < (#[trigger] (*self.olists)@[t])@.len()
    }

    open spec fn post(&self, out: Vec<u64>) -> bool {
        part_marked(out@, (*self.olists)@, (*self.parts)@[self.p as int], self.p as int, self.lp)
    }

    fn declared_rows(&self) -> (u64, u64) {
        let q = self.p as u64;
        (q, if q < u64::MAX { q + 1 } else { q })
    }

    fn run(self) -> (out: Vec<u64>) {
        let olists: &Vec<Vec<Vec<i64>>> = &*self.olists;
        let part: &KeyPart = &self.parts[self.p];
        let (p, lp) = (self.p, self.lp);
        let n = part.keys.len();
        let mut bits: Vec<u64> = vec![0u64; n / 64 + 1];
        proof {
            assert forall|w: int| 0 <= w < bits@.len() implies #[trigger] bits@[w] == 0u64 by {
                assert(vstd::pervasive::cloned(0u64, bits@[w]));
            }
            lemma_bits_below(bits@, n as int);
            crate::agent::omark::lemma_zero_bits(bits@);
        }
        let nt = olists.len();
        let mut t: usize = 0;
        while t < nt
            invariant
                t <= nt, nt == olists@.len(), part_wf(*part), n == part.keys@.len(), bits@.len() == n / 64 + 1, 1 <= lp <= 16,
                forall|t2: int| 0 <= t2 < olists@.len() ==> p < (#[trigger] olists@[t2])@.len(),
                forall|j: int| 0 <= j < n ==> in_bits(bits@, j),
                forall|j: int| 0 <= j < n ==> (#[trigger] bit_at(bits@, j) == part_hit(olists@, *part, p as int, lp, j, t as int, 0)),
            decreases nt - t,
        {
            let l = &olists[t][p];
            let mut x: usize = 0;
            while x < l.len()
                invariant
                    x <= l@.len(), t < nt, nt == olists@.len(), l@ == olists@[t as int]@[p as int]@, 1 <= lp <= 16,
                    forall|t2: int| 0 <= t2 < olists@.len() ==> p < (#[trigger] olists@[t2])@.len(),
                    part_wf(*part), n == part.keys@.len(), bits@.len() == n / 64 + 1,
                    forall|j: int| 0 <= j < n ==> in_bits(bits@, j),
                    forall|j: int| 0 <= j < n ==> (#[trigger] bit_at(bits@, j) == part_hit(olists@, *part, p as int, lp, j, t as int, x as int)),
                decreases l@.len() - x,
            {
                let k = l[x];
                let ghost before = bits@;
                let r = part_find(part, hash_key(k) << lp, k);
                proof { lemma_find_in(*part, khash(k) << lp, k); }
                if let Some(j) = r {
                    test_set(&mut bits, j as u64);
                }
                proof { lemma_part_hit_step(olists@, *part, p as int, lp, t as int, x as int, before, bits@, n as int, r); }
                x = x + 1;
            }
            proof { lemma_part_hit_next(olists@, *part, p as int, lp, t as int, bits@, n as int); }
            t = t + 1;
        }
        bits
    }
}

/// One key of list `p` of output `t` marked.
#[verifier::spinoff_prover]
proof fn lemma_part_hit_step(olists: Seq<Vec<Vec<i64>>>, part: KeyPart, p: int, lp: u64, t: int, x: int,
    before: Seq<u64>, after: Seq<u64>, n: int, r: Option<usize>)
    requires
        0 <= t < olists.len(), 0 <= p < olists[t]@.len(), 0 <= x < olists[t]@[p]@.len(), n == part.keys@.len(),
        before.len() == after.len(),
        forall|j: int| 0 <= j < n ==> in_bits(before, j),
        forall|j: int| 0 <= j < n ==> (#[trigger] bit_at(before, j) == part_hit(olists, part, p, lp, j, t, x)),
        r matches Some(j0) ==> find_in(part, khash(olists[t]@[p]@[x]) << lp, olists[t]@[p]@[x]) == Some(j0 as int)
            && 0 <= j0 < n && bit_at(after, j0 as int)
            && forall|q: int| 0 <= q && q != j0 && #[trigger] bit_at(after, q) != bit_at(before, q) ==> !in_bits(before, q),
        r is None ==> find_in(part, khash(olists[t]@[p]@[x]) << lp, olists[t]@[p]@[x]) is None && after == before,
    ensures
        forall|j: int| 0 <= j < n ==> (#[trigger] bit_at(after, j) == part_hit(olists, part, p, lp, j, t, x + 1)),
        forall|j: int| 0 <= j < n ==> in_bits(after, j),
{
    let k = olists[t]@[p]@[x];
    assert forall|j: int| 0 <= j < n implies (#[trigger] bit_at(after, j) == part_hit(olists, part, p, lp, j, t, x + 1)) by {
        if find_in(part, khash(k) << lp, k) == Some(j) {
            assert(part_hit(olists, part, p, lp, j, t, x + 1));
        } else {
            assert(bit_at(after, j) == bit_at(before, j)) by { assert(in_bits(before, j)); }
            if part_hit(olists, part, p, lp, j, t, x + 1) {
                if exists|x2: int| 0 <= x2 < x + 1 && find_in(part, khash(#[trigger] olists[t]@[p]@[x2]) << lp, olists[t]@[p]@[x2]) == Some(j) {
                    let x2 = choose|x2: int| 0 <= x2 < x + 1 && find_in(part, khash(#[trigger] olists[t]@[p]@[x2]) << lp, olists[t]@[p]@[x2]) == Some(j);
                    assert(x2 < x);
                }
            }
        }
    }
    assert forall|j: int| 0 <= j < n implies in_bits(after, j) by { assert(in_bits(before, j)); }
}

/// All keys of list `p` of output `t` marked: the next output starts.
#[verifier::spinoff_prover]
proof fn lemma_part_hit_next(olists: Seq<Vec<Vec<i64>>>, part: KeyPart, p: int, lp: u64, t: int, bits: Seq<u64>, n: int)
    requires
        0 <= t < olists.len(), 0 <= p < olists[t]@.len(),
        forall|j: int| 0 <= j < n ==> (#[trigger] bit_at(bits, j) == part_hit(olists, part, p, lp, j, t, olists[t]@[p]@.len() as int)),
    ensures
        forall|j: int| 0 <= j < n ==> (#[trigger] bit_at(bits, j) == part_hit(olists, part, p, lp, j, t + 1, 0)),
{
    assert forall|j: int| 0 <= j < n implies (#[trigger] bit_at(bits, j) == part_hit(olists, part, p, lp, j, t + 1, 0)) by {
        if part_hit(olists, part, p, lp, j, t, olists[t]@[p]@.len() as int) {
            if exists|x: int| 0 <= x < olists[t]@[p]@.len() && find_in(part, khash(#[trigger] olists[t]@[p]@[x]) << lp, olists[t]@[p]@[x]) == Some(j) {
                let x = choose|x: int| 0 <= x < olists[t]@[p]@.len() && find_in(part, khash(#[trigger] olists[t]@[p]@[x]) << lp, olists[t]@[p]@[x]) == Some(j);
                assert(part_hit(olists, part, p, lp, j, t + 1, 0));
            } else {
                let (t2, x2) = choose|t2: int, x2: int| 0 <= t2 < t && 0 <= x2 < olists[t2]@[p]@.len()
                    && find_in(part, khash(#[trigger] olists[t2]@[p]@[x2]) << lp, olists[t2]@[p]@[x2]) == Some(j);
                assert(part_hit(olists, part, p, lp, j, t + 1, 0));
            }
        }
        if part_hit(olists, part, p, lp, j, t + 1, 0) {
            let (t2, x2) = choose|t2: int, x2: int| 0 <= t2 < t + 1 && 0 <= x2 < olists[t2]@[p]@.len()
                && find_in(part, khash(#[trigger] olists[t2]@[p]@[x2]) << lp, olists[t2]@[p]@[x2]) == Some(j);
            if t2 < t {
                assert(part_hit(olists, part, p, lp, j, t, olists[t]@[p]@.len() as int));
            } else {
                assert(part_hit(olists, part, p, lp, j, t, olists[t]@[p]@.len() as int));
            }
        }
    }
}

/// The scatter outputs of the `nt` even orders ranges.
pub open spec fn scatters_ok(olists: Seq<Vec<Vec<i64>>>, sv: StoresView, nt: int, lp: u64) -> bool {
    &&& 1 <= nt && olists.len() == nt
    &&& forall|t: int| 0 <= t < nt ==>
            #[trigger] scattered(olists[t]@, ock(sv), split(n_o(sv) as int, nt, t), split(n_o(sv) as int, nt, t + 1), lp)
}

/// The part bit sets of a hashed map.
pub open spec fn hits_ok(hits: Seq<Vec<u64>>, olists: Seq<Vec<Vec<i64>>>, m: SlotMap) -> bool {
    &&& hits.len() == (*m.parts)@.len()
    &&& forall|p: int| 0 <= p < hits.len() ==> #[trigger] part_marked(hits[p]@, olists, (*m.parts)@[p], p, m.lp)
}

/// A key with position `j` in part `p` has an orders row exactly when bit `j` of part `p`'s set is set.
#[verifier::spinoff_prover]
pub proof fn lemma_hit_has_ord(hits: Seq<Vec<u64>>, olists: Seq<Vec<Vec<i64>>>, m: SlotMap, sv: StoresView, nt: int,
    k: i64, p: int, j: int)
    requires
        map_wf(m), !m.dense, !m.ranked, scatters_ok(olists, sv, nt, m.lp), hits_ok(hits, olists, m),
        hpos_of(m, k) == Some((p, j)),
    ensures
        0 <= p < hits.len(), 0 <= j < (*m.parts)@[p].keys@.len(),
        bit_at(hits[p]@, j) == has_ord(sv, k as int),
{
    let n = n_o(sv) as int;
    let part = (*m.parts)@[p];
    lemma_hpos(m, k);
    assert(part_marked(hits[p]@, olists, part, p, m.lp));
    if bit_at(hits[p]@, j) {
        assert(part_hit(olists, part, p, m.lp, j, nt, 0));
        let (t, x) = choose|t: int, x: int| 0 <= t < nt && 0 <= x < olists[t]@[p]@.len()
            && find_in(part, khash(#[trigger] olists[t]@[p]@[x]) << m.lp, olists[t]@[p]@[x]) == Some(j);
        let o = olists[t]@[p]@[x];
        assert(part_wf(part));
        lemma_find_in(part, khash(o) << m.lp, o);
        assert(o == k);
        assert(scattered(olists[t]@, ock(sv), split(n, nt, t), split(n, nt, t + 1), m.lp));
        assert(olists[t]@.len() == pow2n(m.lp));
        let jj = choose|jj: int| split(n, nt, t) <= jj < split(n, nt, t + 1) && #[trigger] ock(sv)[jj] as int == o as int;
        lemma_split(n, nt, t + 1, nt);
        lemma_split(n, nt, 0, t);
        assert(has_ord(sv, k as int));
    }
    if has_ord(sv, k as int) {
        let jj = choose|jj: int| 0 <= jj < n_o(sv) && #[trigger] ock(sv)[jj] as int == k as int;
        let t = lemma_split_find(n, nt, jj);
        assert(scattered(olists[t]@, ock(sv), split(n, nt, t), split(n, nt, t + 1), m.lp));
        assert(ock(sv)[jj] == k);
        assert(in_list(olists[t]@[p]@, k));
        let x = choose|x: int| 0 <= x < olists[t]@[p]@.len() && #[trigger] olists[t]@[p]@[x] == k;
        assert(find_in(part, khash(olists[t]@[p]@[x]) << m.lp, olists[t]@[p]@[x]) == Some(j));
        assert(part_hit(olists, part, p, m.lp, j, nt, 0));
    }
}

} // verus!
