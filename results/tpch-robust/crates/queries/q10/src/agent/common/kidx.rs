//! A hash index from `i64` keys to `i64` values, built in parallel by hash partition, for any key layout.
//!
//! Hash: `h = key * HMUL (mod 2^64)`. Partition: `(h >> psh) & pmask` (the top bits); bucket inside a partition:
//! `(h >> sh) & mask` (the next bits). Each partition (`KPart`) is a bucket table in CSR form: bucket `b` holds the
//! entries `[off[b], off[b + 1])` of the parallel arrays `keys`/`vals`. The index stands for a relation `mem` of
//! (key, value) pairs (`kidx_ok`): every entry is a pair of `mem` (sound), and every pair of `mem` has an entry with
//! its key in its key's bucket (complete). `kidx_get` returns a value paired with the key, or `None` when no pair
//! has the key.
//!
//! Each partition also keeps a bit filter (`bits`): bit `(h >> fsh) & fmask` is set for every key it holds (about
//! 8 bits per entry), so most probes of absent keys end at one cache-resident word.
//!
//! Build: producers (any row ranges) collect their pairs and split them by partition (`split_parts`, a counting
//! sort); then one `PTask` per partition gathers that partition's slices of all producers and sorts them into
//! buckets (`csr_perm`), sized to about one entry per bucket.
//!
//! Dense form (`dn`, chosen by `build_order_index` when the keys span at most about 64 slots per pair): key `k` has
//! slot `k - dlo`, cut into parts of `2^dsh` slots (`DPart`: a value per slot and a presence bit). A probe is one
//! slot read, and keys that ascend give slots that ascend. Each `DTask` fills one part from all producers' pairs.
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::WorkerTask;
use crate::agent::common::csr::*;

verus! {

/// The odd multiplier of the hash (2^64 / golden ratio).
pub const HMUL: u64 = 0x9E37_79B9_7F4A_7C15;

#[verifier::opaque]
pub open spec fn hkey(k: i64) -> u64 { (k as u64).wrapping_mul(HMUL) }

/// The partition of key `k`: `(hkey(k) >> psh) & pmask`.
#[verifier::opaque]
pub open spec fn kpart(k: i64, psh: u64, pmask: u64) -> int { ((hkey(k) >> psh) & pmask) as int }

/// The bucket of key `k` in a partition with shift `sh` and mask `mask`.
#[verifier::opaque]
pub open spec fn kbkt(k: i64, sh: u64, mask: u64) -> int { ((hkey(k) >> sh) & mask) as int }

/// The filter bit of key `k`.
#[verifier::opaque]
pub open spec fn kfb(k: i64, fsh: u64, fmask: u64) -> u64 { (hkey(k) >> fsh) & fmask }

/// Bit `b` of the filter words `bits`.
pub open spec fn fhas(bits: Seq<u64>, b: u64) -> bool { (bits[(b >> 6u64) as int] >> (b & 63u64)) & 1u64 == 1u64 }

/// Setting bit `t` of a word keeps its other bits and sets `t`.
pub proof fn lemma_or_bit(m: u64, t: u64, u: u64)
    requires t < 64, u < 64,
    ensures ((m | (1u64 << t)) >> u) & 1u64 == 1u64 <==> (u == t || (m >> u) & 1u64 == 1u64),
{
    assert(t < 64 && u < 64 ==> ((((m | (1u64 << t)) >> u) & 1u64 == 1u64) <==> (u == t || (m >> u) & 1u64 == 1u64))) by (bit_vector);
}

pub proof fn lemma_and_le(x: u64, m: u64)
    ensures x & m <= m,
{
    assert(x & m <= m) by (bit_vector);
}

/// The filter bit of key `k` (`fsh < 64`).
#[inline(always)]
pub fn key_fb(k: i64, fsh: u64, fmask: u64) -> (r: u64)
    requires fsh < 64,
    ensures r == kfb(k, fsh, fmask), r <= fmask,
    no_unwind
{
    reveal(hkey);
    reveal(kfb);
    let h = (k as u64).wrapping_mul(HMUL);
    proof { lemma_and_le(h >> fsh, fmask); }
    (h >> fsh) & fmask
}

/// The partition and the bucket of key `k` (`psh, sh < 64`).
#[inline(always)]
pub fn key_slots(k: i64, psh: u64, pmask: u64, sh: u64, mask: u64) -> (r: (u64, u64))
    requires psh < 64, sh < 64,
    ensures r.0 as int == kpart(k, psh, pmask), r.0 <= pmask, r.1 as int == kbkt(k, sh, mask), r.1 <= mask,
    no_unwind
{
    reveal(hkey);
    reveal(kpart);
    reveal(kbkt);
    let h = (k as u64).wrapping_mul(HMUL);
    proof {
        lemma_and_le(h >> psh, pmask);
        lemma_and_le(h >> sh, mask);
    }
    ((h >> psh) & pmask, (h >> sh) & mask)
}

/// One partition: buckets `0..=mask`, bucket `b` = entries `[off[b], off[b + 1])`.
pub struct KPart {
    pub kmin: i64,
    pub kmax: i64,
    pub sh: u64,
    pub mask: u64,
    pub fsh: u64,
    pub fmask: u64,
    pub bits: Vec<u64>,
    pub off: Vec<usize>,
    pub keys: Vec<i64>,
    pub vals: Vec<i64>,
}

pub struct KIdx {
    pub psh: u64,
    pub pmask: u64,
    pub parts: Vec<KPart>,
    pub mem: Ghost<spec_fn(i64, i64) -> bool>,
    /// The dense form: `dparts` (slots of `k - dlo`, `2^dsh` per part), all keys in `[dlo, dkmax]`, `dcnt` pairs.
    pub dn: bool,
    pub dlo: i64,
    pub dkmax: i64,
    pub dsh: u64,
    pub dcnt: usize,
    pub dparts: Vec<DPart>,
}

/// A part of the dense form: slot `s` holds a value of its key when presence bit `s` is set.
pub struct DPart {
    pub pres: Vec<u64>,
    pub vals: Vec<i64>,
}

/// The slot offset of key `k >= dlo`.
pub open spec fn doff(k: i64, dlo: i64) -> u64 { (k as int - dlo as int) as u64 }

/// The part of key `k` in the dense form.
pub open spec fn dpidx(k: i64, dlo: i64, dsh: u64) -> int { (doff(k, dlo) >> dsh) as int }

/// The slot of key `k` in its part.
pub open spec fn dsidx(k: i64, dlo: i64, dsh: u64) -> u64 { (doff(k, dlo) - ((doff(k, dlo) >> dsh) << dsh)) as u64 }

/// Key `k` has slot `s` of part `p`.
pub open spec fn dkey(k: i64, dlo: i64, dsh: u64, p: int, s: u64) -> bool {
    k >= dlo && dpidx(k, dlo, dsh) == p && dsidx(k, dlo, dsh) == s
}

/// Part `p` of a dense form of `mem`: a set slot holds a value of its key.
pub open spec fn dpart_ok(dp: DPart, p: int, dlo: i64, dsh: u64, mem: spec_fn(i64, i64) -> bool) -> bool {
    &&& 6 <= dsh <= 30 && dp.vals@.len() == (1u64 << dsh) as int && dp.pres@.len() == ((1u64 << dsh) >> 6u64) as int
    &&& forall|s: u64| (s as int) < dp.vals@.len() && #[trigger] fhas(dp.pres@, s) ==>
            exists|k: i64| #[trigger] dkey(k, dlo, dsh, p, s) && mem(k, dp.vals@[s as int])
}

/// The dense form of `mem`: every pair's key is in range and its slot is set.
pub open spec fn dense_ok(ix: KIdx) -> bool {
    &&& 6 <= ix.dsh <= 30 && 1 <= ix.dparts@.len() < 0x100_0000
    &&& forall|p: int| 0 <= p < ix.dparts@.len() ==> dpart_ok(#[trigger] ix.dparts@[p], p, ix.dlo, ix.dsh, ix.mem@)
    &&& forall|k: i64, v: i64| #[trigger] (ix.mem@)(k, v) ==> ix.dlo <= k <= ix.dkmax
            && dpidx(k, ix.dlo, ix.dsh) < ix.dparts@.len()
            && fhas(ix.dparts@[dpidx(k, ix.dlo, ix.dsh)].pres@, dsidx(k, ix.dlo, ix.dsh))
}

/// The slot arithmetic of an offset `d`: part `d >> sh`, slot `d - ((d >> sh) << sh) < 2^sh`, word of the slot.
pub proof fn lemma_dslot(d: u64, sh: u64)
    requires 6 <= sh <= 30,
    ensures
        ((d >> sh) << sh) <= d,
        (d - ((d >> sh) << sh)) < (1u64 << sh),
        ((d - ((d >> sh) << sh)) as u64 >> 6u64) < ((1u64 << sh) >> 6u64),
{
    assert(((d >> sh) << sh) <= d) by (bit_vector) requires sh < 64;
    assert(((d - ((d >> sh) << sh)) as u64) < (1u64 << sh)) by (bit_vector) requires 6 <= sh <= 30;
    assert((((d - ((d >> sh) << sh)) as u64) >> 6u64) < ((1u64 << sh) >> 6u64)) by (bit_vector) requires 6 <= sh <= 30;
}

/// Equal parts and slots mean equal offsets.
pub proof fn lemma_dslot_inj(a: u64, b: u64, sh: u64)
    requires sh < 64, a >> sh == b >> sh, (a - ((a >> sh) << sh)) as u64 == (b - ((b >> sh) << sh)) as u64,
    ensures a == b,
{
    assert(((a >> sh) << sh) <= a) by (bit_vector) requires sh < 64;
    assert(((b >> sh) << sh) <= b) by (bit_vector) requires sh < 64;
}

/// The part of an offset grows with the offset.
pub proof fn lemma_dpart_mono(a: u64, b: u64, sh: u64)
    requires sh < 64, a <= b,
    ensures a >> sh <= b >> sh,
{
    assert(a <= b ==> a >> sh <= b >> sh) by (bit_vector) requires sh < 64;
}

/// Setting bit `s` sets it and keeps every other bit.
pub proof fn lemma_set_bit(old: Seq<u64>, new: Seq<u64>, s: u64)
    requires (s >> 6u64) < old.len(), new == old.update((s >> 6u64) as int, old[(s >> 6u64) as int] | (1u64 << (s & 63u64))),
    ensures fhas(new, s), forall|b: u64| (b >> 6u64) < old.len() && b != s ==> #[trigger] fhas(new, b) == fhas(old, b),
{
    let w = (s >> 6u64) as int;
    let t = s & 63u64;
    assert(t < 64) by (bit_vector) requires t == s & 63u64;
    lemma_or_bit(old[w], t, t);
    assert forall|b: u64| (b >> 6u64) < old.len() && b != s implies #[trigger] fhas(new, b) == fhas(old, b) by {
        let u = b & 63u64;
        assert(u < 64) by (bit_vector) requires u == b & 63u64;
        if (b >> 6u64) as int == w {
            assert(u != t) by (bit_vector) requires b >> 6u64 == s >> 6u64, b != s, u == b & 63u64, t == s & 63u64;
            lemma_or_bit(old[w], t, u);
        }
    }
}

/// Partition `p` of an index of `mem` (see the module header).
pub open spec fn kpart_ok(pt: KPart, p: int, psh: u64, pmask: u64, mem: spec_fn(i64, i64) -> bool) -> bool {
    let n = pt.keys@.len() as int;
    &&& forall|q: int| 0 <= q < n ==> pt.kmin <= #[trigger] pt.keys@[q] <= pt.kmax
    &&& pt.sh < 64 && pt.mask < 0x4000_0000 && pt.fsh < 64 && pt.fmask < 0x2_0000_0000
    &&& pt.bits@.len() == (pt.fmask >> 6u64) + 1
    &&& forall|q: int| 0 <= q < n ==> fhas(pt.bits@, kfb(#[trigger] pt.keys@[q], pt.fsh, pt.fmask))
    &&& pt.off@.len() == pt.mask + 2 && pt.vals@.len() == n && pt.off@[pt.mask + 1] == n
    &&& forall|b: int, c: int| 0 <= b <= c <= pt.mask + 1 ==> #[trigger] pt.off@[b] <= #[trigger] pt.off@[c]
    &&& forall|q: int| 0 <= q < n ==> mem(#[trigger] pt.keys@[q], pt.vals@[q])
    &&& forall|k: i64, v: i64| #[trigger] mem(k, v) && kpart(k, psh, pmask) == p ==> exists|q: int|
            pt.off@[kbkt(k, pt.sh, pt.mask)] <= q < pt.off@[kbkt(k, pt.sh, pt.mask) + 1] && #[trigger] pt.keys@[q] == k
}

pub open spec fn kidx_ok(ix: KIdx) -> bool {
    &&& ix.psh < 64 && ix.pmask < 0x1_0000
    &&& ix.dn ==> dense_ok(ix)
    &&& !ix.dn ==> ix.parts@.len() == ix.pmask + 1
            && forall|p: int| 0 <= p <= ix.pmask ==> kpart_ok(#[trigger] ix.parts@[p], p, ix.psh, ix.pmask, ix.mem@)
}

/// Key `k` passes the filter of its partition (dense form: its slot is set).
pub open spec fn fpass(ix: KIdx, k: i64) -> bool {
    if ix.dn {
        k >= ix.dlo && dpidx(k, ix.dlo, ix.dsh) < ix.dparts@.len()
            && fhas(ix.dparts@[dpidx(k, ix.dlo, ix.dsh)].pres@, dsidx(k, ix.dlo, ix.dsh))
    } else {
        let pt = ix.parts@[kpart(k, ix.psh, ix.pmask)];
        fhas(pt.bits@, kfb(k, pt.fsh, pt.fmask))
    }
}

/// Every key of the index's relation passes the filter.
pub proof fn lemma_fpass(ix: KIdx, k: i64, v: i64)
    requires kidx_ok(ix), (ix.mem@)(k, v),
    ensures fpass(ix, k),
{
    if ix.dn { return; }
    let p = kpart(k, ix.psh, ix.pmask);
    lemma_and_le(hkey(k) >> ix.psh, ix.pmask);
    reveal(kpart);
    assert(0 <= p <= ix.pmask);
    let pt = ix.parts@[p];
    assert(kpart_ok(pt, p, ix.psh, ix.pmask, ix.mem@));
    let q = choose|q: int| pt.off@[kbkt(k, pt.sh, pt.mask)] <= q < pt.off@[kbkt(k, pt.sh, pt.mask) + 1] && #[trigger] pt.keys@[q] == k;
    lemma_kbkt_le(k, pt.sh, pt.mask);
    assert(pt.off@[0] <= pt.off@[kbkt(k, pt.sh, pt.mask)]);
    assert(pt.off@[kbkt(k, pt.sh, pt.mask) + 1] <= pt.off@[pt.mask + 1]);
    assert(fhas(pt.bits@, kfb(pt.keys@[q], pt.fsh, pt.fmask)));
}

/// The part and slot of key `k` in the dense form, `None` when the key is outside its parts.
#[inline(always)]
fn dense_slot(ix: &KIdx, k: i64) -> (r: Option<(usize, u64)>)
    requires ix.dn, dense_ok(*ix),
    ensures
        r matches Some((p, s)) ==> dkey(k, ix.dlo, ix.dsh, p as int, s) && p < ix.dparts@.len() && s < 0x4000_0000
            && (s as int) < ix.dparts@[p as int].vals@.len() && (s >> 6u64) < ix.dparts@[p as int].pres@.len()
            && (s >> 6u64) < 0x100_0000,
        r is None ==> !(k >= ix.dlo && dpidx(k, ix.dlo, ix.dsh) < ix.dparts@.len()),
    no_unwind
{
    if k < ix.dlo {
        return None;
    }
    let d: u64 = ((k as i128) - (ix.dlo as i128)) as u64;
    let sh = ix.dsh;
    let p = d >> sh;
    if p >= ix.dparts.len() as u64 {
        return None;
    }
    proof { lemma_dslot(d, sh); }
    let s: u64 = d - (p << sh);
    proof {
        assert((1u64 << sh) <= 0x4000_0000) by (bit_vector) requires 6 <= sh <= 30;
        assert(s < 0x4000_0000 ==> (s >> 6u64) < 0x100_0000) by (bit_vector);
        assert(d == doff(k, ix.dlo));
        assert(dpart_ok(ix.dparts@[p as int], p as int, ix.dlo, ix.dsh, ix.mem@));
    }
    Some((p as usize, s))
}

/// Whether `k` passes the filter of its partition (`false`: no pair has the key).
#[inline(always)]
pub fn kidx_maybe(ix: &KIdx, k: i64) -> (r: bool)
    requires kidx_ok(*ix),
    ensures r == fpass(*ix, k),
    no_unwind
{
    if ix.dn {
        return match dense_slot(ix, k) {
            Some((p, s)) => {
                let pt = &ix.dparts[p];
                proof { assert((s & 63u64) < 64) by (bit_vector); }
                let wi: usize = (s >> 6) as usize;
                proof { assert(wi as int == (s >> 6u64) as int); }
                let wv = pt.pres[wi];
                (wv >> (s & 63)) & 1 == 1
            },
            None => false,
        };
    }
    let (pp, _) = key_slots(k, ix.psh, ix.pmask, 0, 0);
    let p = pp as usize;
    let pt = &ix.parts[p];
    proof { assert(kpart_ok(*pt, p as int, ix.psh, ix.pmask, ix.mem@)); }
    let fb = key_fb(k, pt.fsh, pt.fmask);
    let fm = pt.fmask;
    proof {
        assert((fb >> 6u64) <= (fm >> 6u64)) by (bit_vector) requires fb <= fm;
        assert((fb >> 6u64) < 0x1000_0000) by (bit_vector) requires fb <= fm, fm < 0x2_0000_0000u64;
    }
    let wv = pt.bits[(fb >> 6) as usize];
    proof { assert((fb & 63u64) < 64) by (bit_vector); }
    (wv >> (fb & 63)) & 1 == 1
}

/// A value paired with `k` in the index's relation, `None` when there is none.
pub fn kidx_get(ix: &KIdx, k: i64) -> (r: Option<i64>)
    requires kidx_ok(*ix),
    ensures
        r matches Some(v) ==> (ix.mem@)(k, v),
        r is None ==> forall|v: i64| !#[trigger] (ix.mem@)(k, v),
    no_unwind
{
    if ix.dn {
        return match dense_slot(ix, k) {
            Some((p, s)) => {
                let pt = &ix.dparts[p];
                proof { assert((s & 63u64) < 64) by (bit_vector); }
                let wi: usize = (s >> 6) as usize;
                proof { assert(wi as int == (s >> 6u64) as int); }
                let wv = pt.pres[wi];
                if (wv >> (s & 63)) & 1 == 1 {
                    proof {
                        assert(fhas(pt.pres@, s));
                        assert(dpart_ok(*pt, p as int, ix.dlo, ix.dsh, ix.mem@));
                        let k2 = choose|k2: i64| #[trigger] dkey(k2, ix.dlo, ix.dsh, p as int, s) && (ix.mem@)(k2, pt.vals@[s as int]);
                        lemma_dslot_inj(doff(k, ix.dlo), doff(k2, ix.dlo), ix.dsh);
                    }
                    let si: usize = s as usize;
                    proof { assert(si as int == s as int); }
                    Some(pt.vals[si])
                } else {
                    proof {
                        assert(!fhas(pt.pres@, s));
                        assert forall|v: i64| !#[trigger] (ix.mem@)(k, v) by {
                            if (ix.mem@)(k, v) { assert(fhas(ix.dparts@[dpidx(k, ix.dlo, ix.dsh)].pres@, dsidx(k, ix.dlo, ix.dsh))); }
                        }
                    }
                    None
                }
            },
            None => None,
        };
    }
    let (pp, _) = key_slots(k, ix.psh, ix.pmask, 0, 0);
    let p = pp as usize;
    let pt = &ix.parts[p];
    proof { assert(kpart_ok(*pt, p as int, ix.psh, ix.pmask, ix.mem@)); }
    let (_, bb) = key_slots(k, ix.psh, ix.pmask, pt.sh, pt.mask);
    let fb = key_fb(k, pt.fsh, pt.fmask);
    let fm = pt.fmask;
    proof {
        assert((fb >> 6u64) <= (fm >> 6u64)) by (bit_vector) requires fb <= fm;
        assert((fb & 63u64) < 64) by (bit_vector);
        assert((fb >> 6u64) < 0x1000_0000) by (bit_vector) requires fb <= fm, fm < 0x2_0000_0000u64;
    }
    let wv = pt.bits[(fb >> 6) as usize];
    if (wv >> (fb & 63)) & 1 == 0 {
        proof {
            assert(wv == pt.bits@[(fb >> 6u64) as int]);
            assert(!fhas(pt.bits@, fb));
            assert(kpart(k, ix.psh, ix.pmask) == p as int);
            assert forall|v: i64| !#[trigger] (ix.mem@)(k, v) by {
                if (ix.mem@)(k, v) {
                    let y = choose|y: int| pt.off@[kbkt(k, pt.sh, pt.mask)] <= y < pt.off@[kbkt(k, pt.sh, pt.mask) + 1] && #[trigger] pt.keys@[y] == k;
                    assert(pt.off@[kbkt(k, pt.sh, pt.mask) + 1] <= pt.off@[pt.mask + 1]);
                    assert(fhas(pt.bits@, kfb(pt.keys@[y], pt.fsh, pt.fmask)));
                    assert(kfb(pt.keys@[y], pt.fsh, pt.fmask) == fb);
                }
            }
        }
        return None;
    }
    let b = bb as usize;
    let mut q = pt.off[b];
    let e = pt.off[b + 1];
    proof {
        assert(pt.off@[b as int] <= pt.off@[b + 1]);
        assert(pt.off@[b + 1] <= pt.off@[pt.mask + 1]);
    }
    while q < e
        invariant
            kpart_ok(*pt, p as int, ix.psh, ix.pmask, ix.mem@), b as int == kbkt(k, pt.sh, pt.mask), p as int == kpart(k, ix.psh, ix.pmask),
            pt.off@[b as int] <= q <= e, e == pt.off@[b + 1], e <= pt.keys@.len(),
            forall|y: int| pt.off@[b as int] <= y < q ==> pt.keys@[y] != k,
        decreases e - q,
    {
        if pt.keys[q] == k {
            return Some(pt.vals[q]);
        }
        q = q + 1;
    }
    proof {
        assert forall|v: i64| !#[trigger] (ix.mem@)(k, v) by {
            if (ix.mem@)(k, v) {
                let y = choose|y: int| pt.off@[b as int] <= y < pt.off@[b + 1] && #[trigger] pt.keys@[y] == k;
            }
        }
    }
    None
}

// ------------------------------------------------------------------------------------------------ producers

/// A producer's pairs split by partition: partition `p` = entries `[off[p], off[p + 1])`.
pub struct PSplit {
    pub off: Vec<usize>,
    pub keys: Vec<i64>,
    pub vals: Vec<i64>,
    /// Bounds of the keys (`split_rng`).
    pub kmin: i64,
    pub kmax: i64,
    /// The input pairs (`ik[x]`, `iv[x]`) and the source row of each (the producer's own bookkeeping).
    pub ik: Ghost<Seq<i64>>,
    pub iv: Ghost<Seq<i64>>,
    pub rows: Ghost<Seq<int>>,
    /// Entry `q` is input `src[q]`; input `x` is entry `pos[x]`.
    pub src: Ghost<Seq<int>>,
    pub pos: Ghost<Seq<int>>,
}

/// The split is well formed and each slice holds keys of its partition. Opaque: use `lemma_split_slice` and
/// `lemma_split_part`.
#[verifier::opaque]
pub open spec fn split_wf(sp: PSplit, psh: u64, pmask: u64) -> bool {
    let n = sp.keys@.len() as int;
    &&& sp.off@.len() == pmask + 2 && sp.vals@.len() == n && sp.off@[0] == 0 && sp.off@[pmask + 1] == n
    &&& forall|p: int, c: int| 0 <= p <= c <= pmask + 1 ==> #[trigger] sp.off@[p] <= #[trigger] sp.off@[c]
    &&& forall|p: int, q: int| #![trigger sp.off@[p], sp.keys@[q]] 0 <= p <= pmask && sp.off@[p] <= q < sp.off@[p + 1] ==> kpart(sp.keys@[q], psh, pmask) == p
}

/// Every key of the split lies in `[kmin, kmax]`.
pub open spec fn split_rng(sp: PSplit) -> bool {
    forall|q: int| 0 <= q < sp.keys@.len() ==> sp.kmin <= #[trigger] sp.keys@[q] <= sp.kmax
}

/// The bounds of partition `p`'s slice.
pub proof fn lemma_split_slice(sp: PSplit, psh: u64, pmask: u64, p: int)
    requires split_wf(sp, psh, pmask), 0 <= p <= pmask,
    ensures
        sp.off@.len() == pmask + 2, sp.vals@.len() == sp.keys@.len(), sp.off@[0] == 0, sp.off@[pmask + 1] == sp.keys@.len(),
        sp.off@[p] <= sp.off@[p + 1] <= sp.keys@.len(),
{
    reveal(split_wf);
    assert(sp.off@[p] <= sp.off@[p + 1]);
    assert(sp.off@[p + 1] <= sp.off@[pmask + 1]);
}

/// An entry of partition `p`'s slice has a key of partition `p`.
pub proof fn lemma_split_part(sp: PSplit, psh: u64, pmask: u64, p: int, q: int)
    requires split_wf(sp, psh, pmask), 0 <= p <= pmask, sp.off@[p] <= q < sp.off@[p + 1],
    ensures kpart(sp.keys@[q], psh, pmask) == p,
{
    reveal(split_wf);
}

/// The split holds exactly the input pairs `(ik[x], iv[x])`: entry `q` is input `src[q]`, input `x` is entry `pos[x]`
/// (in its partition's slice).
pub open spec fn split_same(sp: PSplit, psh: u64, pmask: u64) -> bool {
    let (ik, iv, src, pos) = (sp.ik@, sp.iv@, sp.src@, sp.pos@);
    &&& src.len() == sp.keys@.len() && pos.len() == ik.len() && iv.len() == ik.len() && sp.rows@.len() == ik.len()
    &&& forall|q: int| #![trigger sp.keys@[q]] #![trigger src[q]] 0 <= q < sp.keys@.len() ==>
            0 <= src[q] < ik.len() && sp.keys@[q] == ik[src[q]] && sp.vals@[q] == iv[src[q]]
    &&& forall|x: int| #![trigger pos[x]] 0 <= x < ik.len() ==>
            sp.off@[kpart(ik[x], psh, pmask)] <= pos[x] < sp.off@[kpart(ik[x], psh, pmask) + 1]
            && sp.keys@[pos[x]] == ik[x] && sp.vals@[pos[x]] == iv[x]
}

/// Splits the pairs `(keys[x], vals[x])` by partition (a stable counting sort).
pub fn split_parts(keys: &Vec<i64>, vals: &Vec<i64>, Ghost(rows): Ghost<Seq<int>>, psh: u64, pmask: u64) -> (sp: PSplit)
    requires keys@.len() == vals@.len(), rows.len() == keys@.len(), psh < 64, pmask < 0x1_0000,
    ensures split_wf(sp, psh, pmask), split_same(sp, psh, pmask), sp.ik@ == keys@, sp.iv@ == vals@, sp.rows@ == rows,
        split_rng(sp),
{
    let n = keys.len();
    let mut bk: Vec<u32> = Vec::with_capacity(n);
    let mut kmin: i64 = i64::MAX;
    let mut kmax: i64 = i64::MIN;
    let mut x: usize = 0;
    while x < n
        invariant n == keys@.len(), x <= n, bk@.len() == x, pmask < 0x1_0000, psh < 64,
            forall|y: int| 0 <= y < x ==> #[trigger] bk@[y] as int == kpart(keys@[y], psh, pmask) && bk@[y] <= pmask,
            forall|y: int| 0 <= y < x ==> kmin <= #[trigger] keys@[y] <= kmax,
        decreases n - x,
    {
        let k = keys[x];
        let (p, _) = key_slots(k, psh, pmask, 0, 0);
        bk.push(p as u32);
        if k < kmin { kmin = k; }
        if k > kmax { kmax = k; }
        x = x + 1;
    }
    let nbk = (pmask + 1) as usize;

    let (off, perm, Ghost(ls)) = csr_perm(&bk, nbk);
    proof { lemma_csr_wf(bk@, nbk as int, off@, perm@, ls); }
    let mut ok: Vec<i64> = Vec::with_capacity(n);
    let mut ov: Vec<i64> = Vec::with_capacity(n);
    let mut q: usize = 0;
    while q < n
        invariant
            n == keys@.len(), n == vals@.len(), q <= n, perm@.len() == n, ok@.len() == q, ov@.len() == q,
            forall|y: int| 0 <= y < n ==> (#[trigger] perm@[y] as int) < n,
            forall|y: int| 0 <= y < q ==> #[trigger] ok@[y] == keys@[perm@[y] as int] && ov@[y] == vals@[perm@[y] as int],
        decreases n - q,
    {
        let x = perm[q];
        ok.push(keys[x]);
        ov.push(vals[x]);
        q = q + 1;
    }
    let ghost src = Seq::new(n as nat, |q: int| perm@[q] as int);
    let ghost pos = Seq::new(n as nat, |x: int| csr_pos(bk@, off@, ls, x));
    let sp = PSplit { off, keys: ok, vals: ov, kmin, kmax, ik: Ghost(keys@), iv: Ghost(vals@), rows: Ghost(rows), src: Ghost(src), pos: Ghost(pos) };
    proof {
        lemma_split_props(bk@, nbk as int, perm@, ls, sp, psh, pmask);
        assert forall|q: int| 0 <= q < sp.keys@.len() implies sp.kmin <= #[trigger] sp.keys@[q] <= sp.kmax by {
            assert(sp.keys@[q] == keys@[perm@[q] as int]);
        }
    }
    sp
}

/// The properties of a split made by a counting sort over partitions.
proof fn lemma_split_props(bk: Seq<u32>, nbk: int, perm: Seq<usize>, ls: Seq<Seq<int>>, sp: PSplit, psh: u64, pmask: u64)
    requires
        sp.rows@.len() == bk.len(),
        csr_ok(bk, nbk, sp.off@, perm, ls), nbk == pmask + 1, sp.ik@.len() == bk.len(), sp.iv@.len() == bk.len(),
        sp.keys@.len() == bk.len(), sp.vals@.len() == bk.len(),
        forall|y: int| 0 <= y < bk.len() ==> #[trigger] bk[y] as int == kpart(sp.ik@[y], psh, pmask),
        forall|y: int| 0 <= y < bk.len() ==> #[trigger] sp.keys@[y] == sp.ik@[perm[y] as int] && sp.vals@[y] == sp.iv@[perm[y] as int],
        sp.src@ == Seq::new(bk.len(), |q: int| perm[q] as int),
        sp.pos@ == Seq::new(bk.len(), |x: int| csr_pos(bk, sp.off@, ls, x)),
    ensures split_wf(sp, psh, pmask), split_same(sp, psh, pmask),
{
    reveal(split_wf);
    let (ik, iv, src, pos) = (sp.ik@, sp.iv@, sp.src@, sp.pos@);
    let off = sp.off@;
    lemma_csr_wf(bk, nbk, off, perm, ls);
    assert forall|p: int, q: int| #![trigger off[p], sp.keys@[q]] 0 <= p <= pmask && off[p] <= q < off[p + 1] implies kpart(sp.keys@[q], psh, pmask) == p by {
        lemma_csr_slot(bk, nbk, off, perm, ls, p, q);
        assert(sp.keys@[q] == ik[perm[q] as int]);
    }
    assert forall|q: int| #![trigger sp.keys@[q]] #![trigger src[q]] 0 <= q < sp.keys@.len() implies
        0 <= src[q] < ik.len() && sp.keys@[q] == ik[src[q]] && sp.vals@[q] == iv[src[q]] by {
        assert(src[q] == perm[q] as int);
        assert(sp.keys@[q] == ik[perm[q] as int]);
    }
    assert forall|x: int| #![trigger pos[x]] 0 <= x < ik.len() implies
        off[kpart(ik[x], psh, pmask)] <= pos[x] < off[kpart(ik[x], psh, pmask) + 1]
        && sp.keys@[pos[x]] == ik[x] && sp.vals@[pos[x]] == iv[x] by {
        let i = lemma_csr_find(bk, nbk, off, perm, ls, x);
        let b = bk[x] as int;
        assert(b == kpart(ik[x], psh, pmask));
        let q = off[b] + i;
        assert(pos[x] == q);
        assert(perm[q] as int == x);
        assert(sp.keys@[q] == ik[perm[q] as int]);
    }
}

// ------------------------------------------------------------------------------------------------ partitions

/// The input of a partition task: the producers' splits, sound for `mem` and together complete for partition `p`.
pub open spec fn ptask_in(outs: Seq<PSplit>, p: int, psh: u64, pmask: u64, mem: spec_fn(i64, i64) -> bool) -> bool {
    &&& psh < 64 && pmask < 0x1_0000 && 0 <= p <= pmask
    &&& forall|t: int| 0 <= t < outs.len() ==> split_wf(#[trigger] outs[t], psh, pmask)
    &&& forall|t: int, q: int| 0 <= t < outs.len() && 0 <= q < outs[t].keys@.len() ==> mem(#[trigger] outs[t].keys@[q], outs[t].vals@[q])
    &&& forall|k: i64, v: i64| #[trigger] mem(k, v) && kpart(k, psh, pmask) == p ==> exists|t: int, q: int|
            0 <= t < outs.len() && outs[t].off@[p] <= q < outs[t].off@[p + 1] && #[trigger] outs[t].keys@[q] == k
}

pub struct PTask {
    pub outs: Arc<Vec<PSplit>>,
    pub p: usize,
    pub psh: u64,
    pub pmask: u64,
    pub mem: Ghost<spec_fn(i64, i64) -> bool>,
}

/// The flat position of producer `u`'s slice entry `y` (`gb[u]` is where producer `u`'s slice starts).
pub open spec fn gpos(os: Seq<PSplit>, gb: Seq<int>, u: int, p: int, y: int) -> int { gb[u] + y - os[u].off@[p] }

/// The gathered entries `fk`/`fv` of partition `p`: sound and of partition `p`; producer `u < t`'s slice entry `y`
/// sits at `gb[u] + (y - pstart(u))`, and so do the first entries `[pstart(t), q)` of producer `t`.
pub open spec fn gather_inv(os: Seq<PSplit>, p: int, psh: u64, pmask: u64, mem: spec_fn(i64, i64) -> bool,
    fk: Seq<i64>, fv: Seq<i64>, gb: Seq<int>, t: int, q: int) -> bool {
    &&& fk.len() == fv.len() && gb.len() == t + 1 && 0 <= t <= os.len()
    &&& forall|x: int| 0 <= x < fk.len() ==> mem(#[trigger] fk[x], fv[x]) && kpart(fk[x], psh, pmask) == p
    &&& forall|u: int, y: int| #![trigger gpos(os, gb, u, p, y)] 0 <= u < t && os[u].off@[p] <= y < os[u].off@[p + 1] ==>
            0 <= gpos(os, gb, u, p, y) < fk.len() && fk[gpos(os, gb, u, p, y)] == os[u].keys@[y]
    &&& t < os.len() ==> os[t].off@[p] <= q && fk.len() == gb[t] + (q - os[t].off@[p])
    &&& t < os.len() ==> forall|y: int| #![trigger gpos(os, gb, t, p, y)] os[t].off@[p] <= y < q ==>
            0 <= gpos(os, gb, t, p, y) < fk.len() && fk[gpos(os, gb, t, p, y)] == os[t].keys@[y]
}

/// Appending producer `t`'s entry `q` keeps the gather invariant.
proof fn lemma_gather_step(os: Seq<PSplit>, p: int, psh: u64, pmask: u64, mem: spec_fn(i64, i64) -> bool,
    fk: Seq<i64>, fv: Seq<i64>, gb: Seq<int>, t: int, q: int)
    requires
        gather_inv(os, p, psh, pmask, mem, fk, fv, gb, t, q), 0 <= t < os.len(), split_wf(os[t], psh, pmask), 0 <= p <= pmask,
        q < os[t].off@[p + 1], os[t].off@[p + 1] <= os[t].keys@.len(), mem(os[t].keys@[q], os[t].vals@[q]),
    ensures gather_inv(os, p, psh, pmask, mem, fk.push(os[t].keys@[q]), fv.push(os[t].vals@[q]), gb, t, q + 1),
{
    let fk2 = fk.push(os[t].keys@[q]);
    let fv2 = fv.push(os[t].vals@[q]);
    lemma_gather_step_a(os, p, psh, pmask, mem, fk, fv, gb, t, q);
}

proof fn lemma_gather_step_a(os: Seq<PSplit>, p: int, psh: u64, pmask: u64, mem: spec_fn(i64, i64) -> bool,
    fk: Seq<i64>, fv: Seq<i64>, gb: Seq<int>, t: int, q: int)
    requires
        gather_inv(os, p, psh, pmask, mem, fk, fv, gb, t, q), 0 <= t < os.len(), split_wf(os[t], psh, pmask), 0 <= p <= pmask,
        q < os[t].off@[p + 1], os[t].off@[p + 1] <= os[t].keys@.len(), mem(os[t].keys@[q], os[t].vals@[q]),
    ensures ({
        let fk2 = fk.push(os[t].keys@[q]);
        let fv2 = fv.push(os[t].vals@[q]);
        &&& forall|x: int| 0 <= x < fk2.len() ==> mem(#[trigger] fk2[x], fv2[x]) && kpart(fk2[x], psh, pmask) == p
        &&& forall|u: int, y: int| #![trigger gpos(os, gb, u, p, y)] 0 <= u < t && os[u].off@[p] <= y < os[u].off@[p + 1] ==>
            0 <= gpos(os, gb, u, p, y) < fk2.len() && fk2[gpos(os, gb, u, p, y)] == os[u].keys@[y]
        &&& os[t].off@[p] <= q + 1 && fk2.len() == gb[t] + (q + 1 - os[t].off@[p])
        &&& forall|y: int| #![trigger gpos(os, gb, t, p, y)] os[t].off@[p] <= y < q + 1 ==>
            0 <= gpos(os, gb, t, p, y) < fk2.len() && fk2[gpos(os, gb, t, p, y)] == os[t].keys@[y]
    }),
{
    lemma_split_slice(os[t], psh, pmask, p);
    let fk2 = fk.push(os[t].keys@[q]);
    let fv2 = fv.push(os[t].vals@[q]);
    assert(gather_inv(os, p, psh, pmask, mem, fk, fv, gb, t, q));
    assert(os[t].off@[p] <= q);
    lemma_split_part(os[t], psh, pmask, p, q);
    assert(fk2.len() == gb[t] + (q + 1 - os[t].off@[p]));
    assert forall|x: int| 0 <= x < fk2.len() implies mem(#[trigger] fk2[x], fv2[x]) && kpart(fk2[x], psh, pmask) == p by {
        if x < fk.len() { assert(fk2[x] == fk[x] && fv2[x] == fv[x]); }
    }
    assert forall|u: int, y: int| #![trigger gpos(os, gb, u, p, y)] 0 <= u < t && os[u].off@[p] <= y < os[u].off@[p + 1] implies
        0 <= gpos(os, gb, u, p, y) < fk2.len() && fk2[gpos(os, gb, u, p, y)] == os[u].keys@[y] by {
        assert(fk[gpos(os, gb, u, p, y)] == os[u].keys@[y]);
    }
    assert forall|y: int| #![trigger gpos(os, gb, t, p, y)] os[t].off@[p] <= y < q + 1 implies
        0 <= gpos(os, gb, t, p, y) < fk2.len() && fk2[gpos(os, gb, t, p, y)] == os[t].keys@[y] by {
        if y < q { assert(fk[gpos(os, gb, t, p, y)] == os[t].keys@[y]); }
    }
    assert(fk2.len() == fv2.len() && gb.len() == t + 1 && 0 <= t <= os.len());
    assert(t < os.len() ==> os[t].off@[p] <= q + 1 && fk2.len() == gb[t] + (q + 1 - os[t].off@[p]));
}

/// Moving to the next producer keeps the gather invariant.
proof fn lemma_gather_next(os: Seq<PSplit>, p: int, psh: u64, pmask: u64, mem: spec_fn(i64, i64) -> bool,
    fk: Seq<i64>, fv: Seq<i64>, gb: Seq<int>, t: int)
    requires
        0 <= t < os.len(), split_wf(os[t], psh, pmask), 0 <= p <= pmask,
        gather_inv(os, p, psh, pmask, mem, fk, fv, gb, t, os[t].off@[p + 1] as int),
        t + 1 < os.len() ==> split_wf(os[t + 1], psh, pmask),
    ensures
        t + 1 < os.len() ==> gather_inv(os, p, psh, pmask, mem, fk, fv, gb.push(fk.len() as int), t + 1, os[t + 1].off@[p] as int),
        t + 1 == os.len() ==> gather_inv(os, p, psh, pmask, mem, fk, fv, gb.push(fk.len() as int), t + 1, 0),
{
    lemma_split_slice(os[t], psh, pmask, p);
    let gb2 = gb.push(fk.len() as int);
    assert forall|u: int, y: int| #![trigger gpos(os, gb2, u, p, y)] 0 <= u < t + 1 && os[u].off@[p] <= y < os[u].off@[p + 1] implies
        0 <= gpos(os, gb2, u, p, y) < fk.len() && fk[gpos(os, gb2, u, p, y)] == os[u].keys@[y] by {
        assert(gb2[u] == gb[u]);
        if u == t {
            assert(fk[gpos(os, gb, t, p, y)] == os[t].keys@[y]);
        } else {
            assert(fk[gpos(os, gb, u, p, y)] == os[u].keys@[y]);
        }
    }
    lemma_split_slice(os[t], psh, pmask, p);
    if t + 1 < os.len() {
        lemma_split_slice(os[t + 1], psh, pmask, p);
        assert(os[t + 1].off@[p] <= os[t + 1].off@[p]);
        assert(fk.len() == gb2[t + 1] + (os[t + 1].off@[p] - os[t + 1].off@[p]));
    }
    assert(gb2.len() == t + 2);
}

impl WorkerTask for PTask {
    type Output = KPart;

    open spec fn pre(&self) -> bool { ptask_in((*self.outs)@, self.p as int, self.psh, self.pmask, self.mem@) }

    open spec fn post(&self, out: KPart) -> bool { kpart_ok(out, self.p as int, self.psh, self.pmask, self.mem@) }

    fn declared_rows(&self) -> (u64, u64) {
        if self.p < 0x1_0000 { (self.p as u64, self.p as u64 + 1) } else { (0, 0) }
    }

    fn run(self) -> (out: KPart) {
        let PTask { outs, p, psh, pmask, mem } = self;
        let ghost mem = mem@;
        let ov: &Vec<PSplit> = &*outs;
        let ghost os = ov@;
        let nt = ov.len();
        // 1. gather partition p of every producer
        // the gather's size, so that its vectors are allocated once (growth by push re-maps memory, and re-maps
        // serialize the threads of the process)
        let mut gn: usize = 0;
        let mut t: usize = 0;
        while t < nt
            invariant nt == ov@.len(), t <= nt, gn <= 0x4000_0000,
            decreases nt - t,
        {
            let o = &ov[t];
            if p < o.off.len() && p + 1 < o.off.len() && o.off[p] <= o.off[p + 1] && o.off[p + 1] - o.off[p] <= 0x4000_0000 - gn {
                gn = gn + (o.off[p + 1] - o.off[p]);
            }
            t = t + 1;
        }
        let mut fk: Vec<i64> = Vec::with_capacity(gn);
        let mut fv: Vec<i64> = Vec::with_capacity(gn);
        let ghost mut gb: Seq<int> = seq![0int];
        proof {
            if nt > 0 { assert(split_wf(os[0], psh, pmask)); lemma_split_slice(os[0], psh, pmask, p as int); }
        }
        t = 0;
        while t < nt
            invariant
                nt == os.len(), os == ov@, t <= nt, ptask_in(os, p as int, psh, pmask, mem),
                t < nt ==> gather_inv(os, p as int, psh, pmask, mem, fk@, fv@, gb, t as int, os[t as int].off@[p as int] as int),
                t == nt ==> gather_inv(os, p as int, psh, pmask, mem, fk@, fv@, gb, t as int, 0),
            decreases nt - t,
        {
            let o = &ov[t];
            proof {
                assert(split_wf(os[t as int], psh, pmask));
                lemma_split_slice(os[t as int], psh, pmask, p as int);
            }
            let a = o.off[p];
            let e = o.off[p + 1];
            let mut q = a;
            while q < e
                invariant
                    nt == os.len(), os == ov@, t < nt, *o == os[t as int], ptask_in(os, p as int, psh, pmask, mem),
                    a == o.off@[p as int], e == o.off@[p + 1], a <= q <= e, e <= o.keys@.len(), o.vals@.len() == o.keys@.len(),
                    gather_inv(os, p as int, psh, pmask, mem, fk@, fv@, gb, t as int, q as int),
                decreases e - q,
            {
                let ghost fk0 = fk@;
                let ghost fv0 = fv@;
                fk.push(o.keys[q]);
                fv.push(o.vals[q]);
                proof {
                    assert(mem(os[t as int].keys@[q as int], os[t as int].vals@[q as int]));
                    lemma_gather_step(os, p as int, psh, pmask, mem, fk0, fv0, gb, t as int, q as int);
                }
                q = q + 1;
            }
            proof {
                lemma_gather_next(os, p as int, psh, pmask, mem, fk@, fv@, gb, t as int);
                gb = gb.push(fk@.len() as int);
                if t + 1 < nt { assert(split_wf(os[t + 1], psh, pmask)); }
            }
            t = t + 1;
        }
        // 2. the bucket table of the gathered pairs
        let (out, Ghost(src)) = build_part(&fk, &fv, psh);
        proof {
            lemma_part_props(os, p as int, psh, pmask, mem, fk@, fv@, gb, out, src);
        }
        out
    }
}

/// A bucket table of the pairs `(fk[y], fv[y])` (see `build_part`): entry `q` is pair `src[q]`, every pair's key has
/// an entry in its key's bucket, the buckets are ordered slices and the filter holds every key.
pub open spec fn part_of(pt: KPart, fk: Seq<i64>, fv: Seq<i64>, src: Seq<int>) -> bool {
    let m = fk.len() as int;
    let n = pt.keys@.len() as int;
    &&& part_shape(pt) && pt.vals@.len() == n && fv.len() == m && src.len() == n
    &&& forall|q: int| 0 <= q < n ==> 0 <= #[trigger] src[q] < m && pt.keys@[q] == fk[src[q]] && pt.vals@[q] == fv[src[q]]
    &&& forall|y: int| 0 <= y < m ==> #[trigger] in_bucket(pt, fk[y])
}

/// Key `k` has an entry in its bucket.
pub open spec fn in_bucket(pt: KPart, k: i64) -> bool {
    exists|q: int| pt.off@[kbkt(k, pt.sh, pt.mask)] <= q < pt.off@[kbkt(k, pt.sh, pt.mask) + 1] && #[trigger] pt.keys@[q] == k
}

/// What a lookup needs of a bucket table: bucket `b` is the ordered slice `[off[b], off[b + 1])` of `keys`, and the
/// filter holds every key.
pub open spec fn part_shape(pt: KPart) -> bool {
    &&& pt.sh < 64 && pt.mask < 0x4000_0000 && pt.fsh < 64 && pt.fmask < 0x2_0000_0000
    &&& pt.bits@.len() == (pt.fmask >> 6u64) + 1
    &&& forall|q: int| 0 <= q < pt.keys@.len() ==> fhas(pt.bits@, kfb(#[trigger] pt.keys@[q], pt.fsh, pt.fmask))
    &&& pt.off@.len() == pt.mask + 2 && pt.off@[pt.mask + 1] == pt.keys@.len()
    &&& forall|b: int, c: int| 0 <= b <= c <= pt.mask + 1 ==> #[trigger] pt.off@[b] <= #[trigger] pt.off@[c]
    &&& forall|q: int| 0 <= q < pt.keys@.len() ==> pt.kmin <= #[trigger] pt.keys@[q] <= pt.kmax
}

/// Some entry of `keys[lo..hi)` is `k`.
pub open spec fn has_entry(keys: Seq<i64>, lo: int, hi: int, k: i64) -> bool {
    exists|z: int| lo <= z < hi && #[trigger] keys[z] == k
}

/// The bucket table of the pairs `(fk[y], fv[y])`: `2^cb >= m` buckets (`cb <= 30`) on the hash bits below the
/// partition bits `psh` when they fit, a stable counting sort into the buckets (one entry per pair), and the filter
/// (8 bits per bucket, at least one word). `src[q]` is the pair of entry `q`.
pub fn build_part(fk: &Vec<i64>, fv: &Vec<i64>, psh: u64) -> (r: (KPart, Ghost<Seq<int>>))
    requires fk@.len() == fv@.len(), psh < 64,
    ensures part_of(r.0, fk@, fv@, r.1@),
{
    let m = fk.len();
    let mut cb: u64 = 0;
    while cb < 30 && ((1usize << cb) as usize) < m
        invariant cb <= 30,
        decreases 30 - cb,
    {
        cb = cb + 1;
    }
    proof {
        assert(cb <= 30 ==> (1u64 << cb) >= 1 && (1u64 << cb) <= 0x4000_0000) by (bit_vector);
    }
    let mask: u64 = ((1u64 << cb) - 1) as u64;
    let sh: u64 = if psh >= cb { psh - cb } else { 0 };
    let nbk = (mask + 1) as usize;
    let mut fb: Vec<u32> = Vec::with_capacity(m);
    let mut x: usize = 0;
    while x < m
        invariant m == fk@.len(), x <= m, fb@.len() == x, mask < 0x4000_0000, sh < 64, nbk == mask + 1,
            forall|y: int| 0 <= y < x ==> #[trigger] fb@[y] as int == kbkt(fk@[y], sh, mask) && fb@[y] <= mask,
        decreases m - x,
    {
        let (_, b) = key_slots(fk[x], 0, 0, sh, mask);
        fb.push(b as u32);
        x = x + 1;
    }
    let (off, perm, Ghost(ls)) = csr_perm(&fb, nbk);
    proof { lemma_csr_wf(fb@, nbk as int, off@, perm@, ls); }
    let mut keys: Vec<i64> = Vec::with_capacity(m);
    let mut vals: Vec<i64> = Vec::with_capacity(m);
    let mut q: usize = 0;
    while q < m
        invariant
            m == fk@.len(), m == fv@.len(), q <= m, perm@.len() == m, keys@.len() == q, vals@.len() == q,
            forall|y: int| 0 <= y < m ==> (#[trigger] perm@[y] as int) < m,
            forall|y: int| 0 <= y < q ==> #[trigger] keys@[y] == fk@[perm@[y] as int] && vals@[y] == fv@[perm@[y] as int],
        decreases m - q,
    {
        let y = perm[q];
        keys.push(fk[y]);
        vals.push(fv[y]);
        q = q + 1;
    }
    let fbits: u64 = cb + 3;
    proof {
        assert(fbits <= 33 ==> (1u64 << fbits) >= 1 && (1u64 << fbits) <= 0x2_0000_0000) by (bit_vector);
    }
    let fmask: u64 = if fbits < 6 { 63 } else { ((1u64 << fbits) - 1) as u64 };
    let fsh: u64 = if psh >= fbits { psh - fbits } else { 0 };
    let bits = build_filter(&keys, fsh, fmask);
    let mut kmin: i64 = i64::MAX;
    let mut kmax: i64 = i64::MIN;
    let mut z: usize = 0;
    while z < keys.len()
        invariant z <= keys@.len(), forall|q2: int| 0 <= q2 < z ==> kmin <= #[trigger] keys@[q2] <= kmax,
        decreases keys@.len() - z,
    {
        let k = keys[z];
        if k < kmin { kmin = k; }
        if k > kmax { kmax = k; }
        z = z + 1;
    }
    let out = KPart { kmin, kmax, sh, mask, fsh, fmask, bits, off, keys, vals };
    let ghost src = Seq::new(m as nat, |q2: int| perm@[q2] as int);
    proof {
        lemma_flat_part(out, fk@, fv@, fb@, nbk as int, perm@, ls, src);
    }
    (out, Ghost(src))
}

proof fn lemma_flat_part(out: KPart, fk: Seq<i64>, fv: Seq<i64>, fb: Seq<u32>, nbk: int, perm: Seq<usize>, ls: Seq<Seq<int>>,
    src: Seq<int>)
    requires
        out.sh < 64, out.mask < 0x4000_0000, nbk == out.mask + 1, fb.len() == fk.len(), fv.len() == fk.len(),
        forall|y: int| 0 <= y < fb.len() ==> #[trigger] fb[y] as int == kbkt(fk[y], out.sh, out.mask),
        csr_ok(fb, nbk, out.off@, perm, ls),
        out.keys@.len() == fk.len(), out.vals@.len() == fk.len(),
        forall|y: int| 0 <= y < fk.len() ==> #[trigger] out.keys@[y] == fk[perm[y] as int] && out.vals@[y] == fv[perm[y] as int],
        out.fsh < 64, out.fmask < 0x2_0000_0000, out.bits@.len() == (out.fmask >> 6u64) + 1,
        forall|q: int| 0 <= q < out.keys@.len() ==> fhas(out.bits@, kfb(#[trigger] out.keys@[q], out.fsh, out.fmask)),
        forall|q: int| 0 <= q < out.keys@.len() ==> out.kmin <= #[trigger] out.keys@[q] <= out.kmax,
        src.len() == fk.len(), forall|q: int| 0 <= q < fk.len() ==> #[trigger] src[q] == perm[q] as int,
    ensures part_of(out, fk, fv, src),
{
    let off = out.off@;
    lemma_csr_wf(fb, nbk, off, perm, ls);
    assert(part_shape(out));
    assert forall|q: int| 0 <= q < fk.len() implies 0 <= #[trigger] src[q] < fk.len() && out.keys@[q] == fk[src[q]]
        && out.vals@[q] == fv[src[q]] by {
        let x = perm[q] as int;
        assert(x < fb.len());
        assert(out.keys@[q] == fk[x] && out.vals@[q] == fv[x]);
    }
    assert forall|y: int| 0 <= y < fk.len() implies #[trigger] in_bucket(out, fk[y]) by {
        let i = lemma_csr_find(fb, nbk, off, perm, ls, y);
        let b = fb[y] as int;
        let q = off[b] + i;
        assert(out.keys@[q] == fk[perm[q] as int]);
        assert(out.keys@[q] == fk[y]);
    }
}

/// The bucket table of the distinct keys of the pairs `(fk[y], fv[y])`: as `build_part`, but each bucket keeps only
/// the first pair of each key (one entry per distinct key; the pairs of a hot key cost one entry).
pub fn build_part_distinct(fk: &Vec<i64>, fv: &Vec<i64>, psh: u64) -> (r: (KPart, Ghost<Seq<int>>))
    requires fk@.len() == fv@.len(), psh < 64,
    ensures part_of(r.0, fk@, fv@, r.1@),
{
    let m = fk.len();
    let mut cb: u64 = 0;
    while cb < 30 && ((1usize << cb) as usize) < m
        invariant cb <= 30,
        decreases 30 - cb,
    {
        cb = cb + 1;
    }
    proof {
        assert(cb <= 30 ==> (1u64 << cb) >= 1 && (1u64 << cb) <= 0x4000_0000) by (bit_vector);
    }
    let mask: u64 = ((1u64 << cb) - 1) as u64;
    let sh: u64 = if psh >= cb { psh - cb } else { 0 };
    let nbk = (mask + 1) as usize;
    let mut fb: Vec<u32> = Vec::with_capacity(m);
    let mut x: usize = 0;
    while x < m
        invariant m == fk@.len(), x <= m, fb@.len() == x, mask < 0x4000_0000, sh < 64, nbk == mask + 1,
            forall|y: int| 0 <= y < x ==> #[trigger] fb@[y] as int == kbkt(fk@[y], sh, mask) && fb@[y] <= mask,
        decreases m - x,
    {
        let (_, b) = key_slots(fk[x], 0, 0, sh, mask);
        fb.push(b as u32);
        x = x + 1;
    }
    let (off, perm, Ghost(ls)) = csr_perm(&fb, nbk);
    proof { lemma_csr_wf(fb@, nbk as int, off@, perm@, ls); }
    // the distinct keys of each bucket, in bucket order
    let mut off2: Vec<usize> = Vec::with_capacity(nbk + 1);
    off2.push(0);
    let mut keys: Vec<i64> = Vec::with_capacity(m);
    let mut vals: Vec<i64> = Vec::with_capacity(m);
    let ghost mut src: Seq<int> = Seq::empty();
    let mut b: usize = 0;
    while b < nbk
        invariant
            m == fk@.len(), m == fv@.len(), fb@.len() == m, nbk == mask + 1, mask < 0x4000_0000, b <= nbk,
            csr_ok(fb@, nbk as int, off@, perm@, ls), off@.len() == nbk + 1, perm@.len() == m,
            forall|y: int| 0 <= y < m ==> (#[trigger] perm@[y] as int) < m,
            forall|y: int| 0 <= y < m ==> (#[trigger] fb@[y] as int) < nbk,
            off2@.len() == b + 1, off2@[0] == 0, off2@[b as int] == keys@.len(),
            forall|b1: int, b2: int| 0 <= b1 <= b2 <= b ==> #[trigger] off2@[b1] <= #[trigger] off2@[b2],
            keys@.len() == vals@.len(), keys@.len() == src.len(),
            forall|z: int| 0 <= z < keys@.len() ==> 0 <= #[trigger] src[z] < m && keys@[z] == fk@[src[z]] && vals@[z] == fv@[src[z]],
            forall|y: int| 0 <= y < m && (#[trigger] fb@[y] as int) < b ==>
                has_entry(keys@, off2@[fb@[y] as int] as int, off2@[fb@[y] + 1] as int, fk@[y]),
        decreases nbk - b,
    {
        let s = keys.len();
        let ghost (k0, v0, s0, o0) = (keys@, vals@, src, off2@);
        proof { lemma_csr_wf(fb@, nbk as int, off@, perm@, ls); }
        let e = off[b + 1];
        let mut q = off[b];
        proof { assert(off@[b as int] <= off@[b + 1] <= off@[nbk as int]); }
        while q < e
            invariant
                m == fk@.len(), m == fv@.len(), perm@.len() == m, off@[b as int] <= q <= e, e <= m, e == off@[b + 1],
                forall|y: int| 0 <= y < m ==> (#[trigger] perm@[y] as int) < m,
                s == k0.len(), keys@.len() >= s, keys@.len() == vals@.len(), keys@.len() == src.len(),
                forall|z: int| 0 <= z < s ==> #[trigger] keys@[z] == k0[z] && vals@[z] == v0[z] && src[z] == s0[z],
                forall|z: int| 0 <= z < keys@.len() ==> 0 <= #[trigger] src[z] < m && keys@[z] == fk@[src[z]] && vals@[z] == fv@[src[z]],
                forall|q2: int| off@[b as int] <= q2 < q ==> has_entry(keys@, s as int, keys@.len() as int, #[trigger] fk@[perm@[q2] as int]),
            decreases e - q,
        {
            let y = perm[q];
            let k = fk[y];
            let mut z = s;
            while z < keys.len() && keys[z] != k
                invariant s <= z <= keys@.len(),
                decreases keys@.len() - z,
            {
                z = z + 1;
            }
            let ghost (k1, v1, s1) = (keys@, vals@, src);
            if z == keys.len() {
                keys.push(k);
                vals.push(fv[y]);
                proof { src = src.push(y as int); }
            }
            proof {
                assert(keys@[z as int] == k);
                assert forall|z2: int| 0 <= z2 < keys@.len() implies 0 <= #[trigger] src[z2] < m && keys@[z2] == fk@[src[z2]]
                    && vals@[z2] == fv@[src[z2]] by {
                    if z2 < k1.len() { assert(src[z2] == s1[z2] && keys@[z2] == k1[z2] && vals@[z2] == v1[z2]); }
                }
                assert forall|z2: int| 0 <= z2 < s implies #[trigger] keys@[z2] == k0[z2] && vals@[z2] == v0[z2] && src[z2] == s0[z2] by {
                    assert(keys@[z2] == k1[z2] && vals@[z2] == v1[z2] && src[z2] == s1[z2]);
                }
                assert forall|q2: int| off@[b as int] <= q2 < q + 1 implies has_entry(keys@, s as int, keys@.len() as int, #[trigger] fk@[perm@[q2] as int]) by {
                    if q2 < q {
                        let w = choose|w: int| s <= w < k1.len() && #[trigger] k1[w] == fk@[perm@[q2] as int];
                        assert(keys@[w] == k1[w]);
                    } else {
                        assert(keys@[z as int] == fk@[perm@[q2] as int]);
                    }
                }
            }
            q = q + 1;
        }
        off2.push(keys.len());
        proof {
            assert forall|i: int| 0 <= i <= b implies #[trigger] off2@[i] == o0[i] by {}
            lemma_bucket_done(fk@, fb@, nbk as int, off@, perm@, ls, k0, o0, keys@, off2@, b as int);
        }
        b = b + 1;
    }
    let fbits: u64 = cb + 3;
    proof {
        assert(fbits <= 33 ==> (1u64 << fbits) >= 1 && (1u64 << fbits) <= 0x2_0000_0000) by (bit_vector);
    }
    let fmask: u64 = if fbits < 6 { 63 } else { ((1u64 << fbits) - 1) as u64 };
    let fsh: u64 = if psh >= fbits { psh - fbits } else { 0 };
    let bits = build_filter(&keys, fsh, fmask);
    // the smallest and the largest key (`kmin > kmax` when there is none)
    let mut kmin: i64 = i64::MAX;
    let mut kmax: i64 = i64::MIN;
    let mut z: usize = 0;
    while z < keys.len()
        invariant z <= keys@.len(), forall|q: int| 0 <= q < z ==> kmin <= #[trigger] keys@[q] <= kmax,
        decreases keys@.len() - z,
    {
        let k = keys[z];
        if k < kmin { kmin = k; }
        if k > kmax { kmax = k; }
        z = z + 1;
    }
    let out = KPart { kmin, kmax, sh, mask, fsh, fmask, bits, off: off2, keys, vals };
    proof {
        assert forall|y: int| 0 <= y < m implies (#[trigger] fb@[y] as int) == kbkt(fk@[y], out.sh, out.mask) by {}
        lemma_part_built(out, fk@, fv@, fb@, src);
    }
    (out, Ghost(src))
}

/// The finished table is a bucket table of the pairs.
proof fn lemma_part_built(out: KPart, fk: Seq<i64>, fv: Seq<i64>, fb: Seq<u32>, src: Seq<int>)
    requires
        part_shape(out), out.vals@.len() == out.keys@.len(), fv.len() == fk.len(), src.len() == out.keys@.len(),
        fb.len() == fk.len(), out.off@.len() == out.mask + 2,
        forall|z: int| 0 <= z < out.keys@.len() ==> 0 <= #[trigger] src[z] < fk.len() && out.keys@[z] == fk[src[z]]
            && out.vals@[z] == fv[src[z]],
        forall|y: int| 0 <= y < fk.len() ==> (#[trigger] fb[y] as int) == kbkt(fk[y], out.sh, out.mask),
        forall|y: int| 0 <= y < fk.len() && (#[trigger] fb[y] as int) < out.mask + 1 ==>
            has_entry(out.keys@, out.off@[fb[y] as int] as int, out.off@[fb[y] + 1] as int, fk[y]),
    ensures part_of(out, fk, fv, src),
{
    assert forall|y: int| 0 <= y < fk.len() implies #[trigger] in_bucket(out, fk[y]) by {
        let c = fb[y] as int;
        lemma_kbkt_le(fk[y], out.sh, out.mask);
        assert(has_entry(out.keys@, out.off@[c] as int, out.off@[c + 1] as int, fk[y]));
        let z = choose|z: int| out.off@[c] <= z < out.off@[c + 1] && #[trigger] out.keys@[z] == fk[y];
    }
}

/// After bucket `b`: every pair of the buckets up to `b` has an entry in its bucket.
proof fn lemma_bucket_done(fk: Seq<i64>, fb: Seq<u32>, nbk: int, off: Seq<usize>, perm: Seq<usize>, ls: Seq<Seq<int>>,
    k0: Seq<i64>, o0: Seq<usize>, keys: Seq<i64>, off2: Seq<usize>, b: int)
    requires
        csr_ok(fb, nbk, off, perm, ls), fb.len() == fk.len(), 0 <= b < nbk,
        o0.len() == b + 1, o0[b] == k0.len(), off2.len() == b + 2, off2[b + 1] == keys.len(),
        forall|i: int| 0 <= i <= b ==> #[trigger] off2[i] == o0[i], keys.len() >= k0.len(),
        forall|z: int| 0 <= z < k0.len() ==> #[trigger] keys[z] == k0[z],
        forall|y: int| 0 <= y < fk.len() ==> (#[trigger] fb[y] as int) < nbk,
        forall|b1: int, b2: int| 0 <= b1 <= b2 <= b ==> #[trigger] o0[b1] <= #[trigger] o0[b2],
        forall|y: int| 0 <= y < fk.len() && (#[trigger] fb[y] as int) < b ==> has_entry(k0, o0[fb[y] as int] as int, o0[fb[y] + 1] as int, fk[y]),
        forall|q2: int| off[b] <= q2 < off[b + 1] ==> has_entry(keys, k0.len() as int, keys.len() as int, #[trigger] fk[perm[q2] as int]),
    ensures
        forall|b1: int, b2: int| 0 <= b1 <= b2 <= b + 1 ==> #[trigger] off2[b1] <= #[trigger] off2[b2],
        forall|y: int| 0 <= y < fk.len() && (#[trigger] fb[y] as int) < b + 1 ==>
            has_entry(keys, off2[fb[y] as int] as int, off2[fb[y] + 1] as int, fk[y]),
{
    assert forall|b1: int, b2: int| 0 <= b1 <= b2 <= b + 1 implies #[trigger] off2[b1] <= #[trigger] off2[b2] by {
        if b2 <= b {
            assert(off2[b1] == o0[b1] && off2[b2] == o0[b2]);
        } else if b1 <= b {
            assert(off2[b1] == o0[b1]);
            assert(o0[b1] <= o0[b]);
        }
    }
    assert forall|y: int| 0 <= y < fk.len() && (#[trigger] fb[y] as int) < b + 1 implies
        has_entry(keys, off2[fb[y] as int] as int, off2[fb[y] + 1] as int, fk[y]) by {
        let c = fb[y] as int;
        if c < b {
            assert(off2[c] == o0[c] && off2[c + 1] == o0[c + 1]);
            let w = choose|w: int| o0[c] <= w < o0[c + 1] && #[trigger] k0[w] == fk[y];
            assert(o0[c + 1] <= o0[b]);
            assert(keys[w] == k0[w]);
        } else {
            let i = lemma_csr_find(fb, nbk, off, perm, ls, y);
            let q2 = off[b] + i;
            assert(perm[q2] as int == y);
            assert(has_entry(keys, k0.len() as int, keys.len() as int, fk[perm[q2] as int]));
            assert(c == b);
            assert(off2[c] == o0[c]);
        }
    }
}

/// Entry `q` is the first entry of key `k` in its bucket.
pub open spec fn first_at(pt: KPart, k: i64, q: int) -> bool {
    let b = kbkt(k, pt.sh, pt.mask);
    &&& pt.off@[b] <= q < pt.off@[b + 1] && pt.keys@[q] == k
    &&& forall|y: int| pt.off@[b] <= y < q ==> #[trigger] pt.keys@[y] != k
}

/// A key has at most one first entry.
pub proof fn lemma_first_unique(pt: KPart, k: i64, q1: int, q2: int)
    requires first_at(pt, k, q1), first_at(pt, k, q2),
    ensures q1 == q2,
{
    if q1 < q2 { assert(pt.keys@[q1] != k); }
    if q2 < q1 { assert(pt.keys@[q2] != k); }
}

/// A key's bucket is a bucket of the table.
pub proof fn lemma_kbkt_le(k: i64, sh: u64, mask: u64)
    ensures 0 <= kbkt(k, sh, mask) <= mask,
{
    reveal(kbkt);
    lemma_and_le(hkey(k) >> sh, mask);
}

/// A first entry is an entry of the table.
pub proof fn lemma_first_in(pt: KPart, k: i64, q: int)
    requires part_shape(pt), first_at(pt, k, q),
    ensures 0 <= q < pt.keys@.len(),
{
    lemma_kbkt_le(k, pt.sh, pt.mask);
    let b = kbkt(k, pt.sh, pt.mask);
    assert(pt.off@[0] <= pt.off@[b]);
    assert(pt.off@[b + 1] <= pt.off@[pt.mask + 1]);
}

/// The first entry of key `k` in its bucket, `None` when its bucket has no entry of `k`.
pub fn kpart_first(pt: &KPart, k: i64) -> (r: Option<usize>)
    requires part_shape(*pt),
    ensures
        r matches Some(q) ==> first_at(*pt, k, q as int) && q < pt.keys@.len(),
        r is None ==> forall|y: int| pt.off@[kbkt(k, pt.sh, pt.mask)] <= y < pt.off@[kbkt(k, pt.sh, pt.mask) + 1]
            ==> #[trigger] pt.keys@[y] != k,
    no_unwind
{
    let (_, bb) = key_slots(k, 0, 0, pt.sh, pt.mask);
    let fb = key_fb(k, pt.fsh, pt.fmask);
    let fm = pt.fmask;
    proof {
        assert((fb >> 6u64) <= (fm >> 6u64)) by (bit_vector) requires fb <= fm;
        assert((fb & 63u64) < 64) by (bit_vector);
        assert((fb >> 6u64) < 0x1000_0000) by (bit_vector) requires fb <= fm, fm < 0x2_0000_0000u64;
    }
    let b = bb as usize;
    proof {
        assert(pt.off@[b as int] <= pt.off@[b + 1]);
        assert(pt.off@[b + 1] <= pt.off@[pt.mask + 1]);
    }
    let wv = pt.bits[(fb >> 6) as usize];
    if (wv >> (fb & 63)) & 1 == 0 {
        proof {
            assert(wv == pt.bits@[(fb >> 6u64) as int]);
            assert(!fhas(pt.bits@, fb));
            assert forall|y: int| pt.off@[b as int] <= y < pt.off@[b + 1] implies #[trigger] pt.keys@[y] != k by {
                if pt.keys@[y] == k {
                    assert(fhas(pt.bits@, kfb(pt.keys@[y], pt.fsh, pt.fmask)));
                }
            }
        }
        return None;
    }
    let mut q = pt.off[b];
    let e = pt.off[b + 1];
    while q < e
        invariant
            part_shape(*pt), b as int == kbkt(k, pt.sh, pt.mask), pt.off@[b as int] <= q <= e, e == pt.off@[b + 1],
            e <= pt.keys@.len(),
            forall|y: int| pt.off@[b as int] <= y < q ==> #[trigger] pt.keys@[y] != k,
        decreases e - q,
    {
        if pt.keys[q] == k {
            return Some(q);
        }
        q = q + 1;
    }
    None
}

/// The filter words of `keys`: bit `kfb(k)` set for every key.
fn build_filter(keys: &Vec<i64>, fsh: u64, fmask: u64) -> (r: Vec<u64>)
    requires fsh < 64, fmask < 0x2_0000_0000,
    ensures
        r@.len() == (fmask >> 6u64) + 1,
        forall|q: int| 0 <= q < keys@.len() ==> fhas(r@, kfb(#[trigger] keys@[q], fsh, fmask)),
{
    proof { assert((fmask >> 6u64) < 0x1000_0000) by (bit_vector) requires fmask < 0x2_0000_0000u64; }
    let nw = ((fmask >> 6) + 1) as usize;
    let mut bits: Vec<u64> = vec![0u64; nw];
    let n = keys.len();
    let mut q: usize = 0;
    while q < n
        invariant
            n == keys@.len(), q <= n, bits@.len() == nw, nw == (fmask >> 6u64) + 1, fsh < 64, fmask < 0x2_0000_0000,
            forall|y: int| 0 <= y < q ==> fhas(bits@, kfb(#[trigger] keys@[y], fsh, fmask)),
        decreases n - q,
    {
        let b = key_fb(keys[q], fsh, fmask);
        proof { assert((b >> 6u64) < 0x1000_0000) by (bit_vector) requires b <= fmask, fmask < 0x2_0000_0000u64; }
        let w = (b >> 6) as usize;
        let t = b & 63;
        proof {
            assert((b >> 6u64) <= (fmask >> 6u64)) by (bit_vector) requires b <= fmask;
            assert(t < 64) by (bit_vector) requires t == b & 63u64;
        }
        let ghost old_bits = bits@;
        bits.set(w, bits[w] | (1u64 << t));
        proof {
            assert forall|y: int| 0 <= y < q + 1 implies fhas(bits@, kfb(#[trigger] keys@[y], fsh, fmask)) by {
                let c = kfb(keys@[y], fsh, fmask);
                let cw = (c >> 6u64) as int;
                let ct = c & 63u64;
                assert(ct < 64) by (bit_vector) requires ct == c & 63u64;
                if cw == w as int {
                    lemma_or_bit(old_bits[w as int], t, ct);
                    if y == q { assert(c == b); assert(ct == t); }
                }
            }
        }
        q = q + 1;
    }
    bits
}

proof fn lemma_part_props(os: Seq<PSplit>, p: int, psh: u64, pmask: u64, mem: spec_fn(i64, i64) -> bool,
    fk: Seq<i64>, fv: Seq<i64>, gb: Seq<int>, out: KPart, src: Seq<int>)
    requires
        ptask_in(os, p, psh, pmask, mem), gather_inv(os, p, psh, pmask, mem, fk, fv, gb, os.len() as int, 0),
        part_of(out, fk, fv, src),
    ensures kpart_ok(out, p, psh, pmask, mem),
{
    let off = out.off@;
    assert forall|q: int| 0 <= q < out.keys@.len() implies mem(#[trigger] out.keys@[q], out.vals@[q]) by {
        let x = src[q];
        assert(out.keys@[q] == fk[x]);
        assert(mem(fk[x], fv[x]));
    }
    assert forall|k: i64, v: i64| #[trigger] mem(k, v) && kpart(k, psh, pmask) == p implies exists|q: int|
        off[kbkt(k, out.sh, out.mask)] <= q < off[kbkt(k, out.sh, out.mask) + 1] && #[trigger] out.keys@[q] == k by {
        let (t, y) = choose|t: int, y: int| 0 <= t < os.len() && os[t].off@[p] <= y < os[t].off@[p + 1] && #[trigger] os[t].keys@[y] == k;
        let x = gpos(os, gb, t, p, y);
        assert(fk[x] == os[t].keys@[y]);
        assert(fk[x] == k);
        assert(in_bucket(out, fk[x]));
    }
}

// ------------------------------------------------------------------------------------------------ the build

/// The index of `mem` from producer splits that are sound and together complete for every partition: one
/// `PTask` per partition.
pub fn build_kidx(outs: Vec<PSplit>, psh: u64, pmask: u64, Ghost(mem): Ghost<spec_fn(i64, i64) -> bool>,
    dispatch: &mut crate::gendb_entry::parallel::Dispatch) -> (ix: KIdx)
    requires psh < 64, pmask < 0x1_0000, forall|p: int| 0 <= p <= pmask ==> #[trigger] ptask_in(outs@, p, psh, pmask, mem),
    ensures kidx_ok(ix), ix.mem@ == mem, ix.psh == psh, ix.pmask == pmask,
{
    let arc = Arc::new(outs);
    let np = (pmask + 1) as usize;
    let mut tasks: Vec<PTask> = Vec::with_capacity(np);
    let mut p: usize = 0;
    while p < np
        invariant
            np == pmask + 1, pmask < 0x1_0000, psh < 64, p <= np, tasks@.len() == p, (*arc)@ == outs@,
            forall|q: int| 0 <= q <= pmask ==> #[trigger] ptask_in(outs@, q, psh, pmask, mem),
            forall|q: int| 0 <= q < p ==> (#[trigger] tasks@[q]).pre() && tasks@[q].p == q && tasks@[q].psh == psh
                && tasks@[q].pmask == pmask && tasks@[q].mem@ == mem,
        decreases np - p,
    {
        let task = PTask { outs: arc.clone(), p, psh, pmask, mem: Ghost(mem) };
        proof { assert(ptask_in(outs@, p as int, psh, pmask, mem)); }
        tasks.push(task);
        p = p + 1;
    }
    let ghost tv = tasks@;
    let parts = match crate::gendb_entry::parallel::fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { proof { assert(false); } Vec::new() },
    };
    proof {
        assert forall|q: int| 0 <= q <= pmask implies kpart_ok(#[trigger] parts@[q], q, psh, pmask, mem) by {
            assert(tv[q].post(parts@[q]));
        }
    }
    KIdx { psh, pmask, parts, mem: Ghost(mem), dn: false, dlo: 0, dkmax: 0, dsh: 6, dcnt: 0, dparts: Vec::new() }
}

// ------------------------------------------------------------------------------------------------ the dense form

/// Every producer pair is a pair of `mem`.
pub open spec fn outs_sound(outs: Seq<PSplit>, mem: spec_fn(i64, i64) -> bool) -> bool {
    &&& forall|t: int| 0 <= t < outs.len() ==> (#[trigger] outs[t]).vals@.len() == outs[t].keys@.len()
    &&& forall|t: int, q: int| 0 <= t < outs.len() && 0 <= q < outs[t].keys@.len() ==> mem(#[trigger] outs[t].keys@[q], outs[t].vals@[q])
}

/// The slots of part `p` of the producer pairs `(t, q)` with `q < qe` (of producer `t`) are set.
pub open spec fn dcov(outs: Seq<PSplit>, pres: Seq<u64>, p: int, dlo: i64, dsh: u64, t: int, qe: int) -> bool {
    forall|q: int| 0 <= q < qe && q < outs[t].keys@.len() && outs[t].keys@[q] >= dlo && dpidx(#[trigger] outs[t].keys@[q], dlo, dsh) == p
        ==> fhas(pres, dsidx(outs[t].keys@[q], dlo, dsh))
}

/// The set slots of part `p` hold values of their keys.
pub open spec fn dsound(pres: Seq<u64>, vals: Seq<i64>, p: int, dlo: i64, dsh: u64, mem: spec_fn(i64, i64) -> bool) -> bool {
    forall|s: u64| (s as int) < vals.len() && #[trigger] fhas(pres, s) ==>
        exists|k: i64| #[trigger] dkey(k, dlo, dsh, p, s) && mem(k, vals[s as int])
}

/// One part of the dense form: the slots of the producer pairs whose key falls in part `p`.
pub struct DTask {
    pub outs: Arc<Vec<PSplit>>,
    pub p: u64,
    pub dlo: i64,
    pub dsh: u64,
    pub mem: Ghost<spec_fn(i64, i64) -> bool>,
}

impl WorkerTask for DTask {
    type Output = DPart;

    open spec fn pre(&self) -> bool {
        &&& 6 <= self.dsh <= 30 && self.p < 0x100_0000 && outs_sound((*self.outs)@, self.mem@)
    }

    open spec fn post(&self, out: DPart) -> bool {
        &&& dpart_ok(out, self.p as int, self.dlo, self.dsh, self.mem@)
        &&& forall|t: int| 0 <= t < (*self.outs)@.len() ==> #[trigger] dcov((*self.outs)@, out.pres@, self.p as int, self.dlo, self.dsh, t,
                (*self.outs)@[t].keys@.len() as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        if self.p < 0x100_0000 { (self.p, self.p + 1) } else { (0, 0) }
    }

    fn run(self) -> (out: DPart) {
        let DTask { outs, p, dlo, dsh, mem } = self;
        let ghost mem = mem@;
        let ov: &Vec<PSplit> = &*outs;
        let ghost os = ov@;
        let nt = ov.len();
        proof {
            assert((1u64 << dsh) <= 0x4000_0000) by (bit_vector) requires 6 <= dsh <= 30;
            assert(((1u64 << dsh) >> 6u64) <= (1u64 << dsh)) by (bit_vector);
        }
        let w = (1u64 << dsh) as usize;
        let nw = ((1u64 << dsh) >> 6) as usize;
        let mut vals: Vec<i64> = vec![0i64; w];
        let mut pres: Vec<u64> = vec![0u64; nw];
        proof {
            assert forall|s: u64| (s as int) < vals@.len() && #[trigger] fhas(pres@, s) implies
                exists|k: i64| #[trigger] dkey(k, dlo, dsh, p as int, s) && mem(k, vals@[s as int]) by {
                lemma_dslot_word(s, dsh);
                assert(pres@[(s >> 6u64) as int] == 0u64);
                let u = s & 63u64;
                assert((0u64 >> u) & 1u64 == 0u64) by (bit_vector);
            }
        }
        let mut t: usize = 0;
        while t < nt
            invariant
                nt == os.len(), os == ov@, t <= nt, 6 <= dsh <= 30, outs_sound(os, mem),
                vals@.len() == w, w as int == (1u64 << dsh) as int, pres@.len() == nw, nw as int == ((1u64 << dsh) >> 6u64) as int,
                dsound(pres@, vals@, p as int, dlo, dsh, mem),
                forall|t2: int| 0 <= t2 < t ==> #[trigger] dcov(os, pres@, p as int, dlo, dsh, t2, os[t2].keys@.len() as int),
            decreases nt - t,
        {
            let o = &ov[t];
            let n = o.keys.len();
            proof { assert(os[t as int].vals@.len() == os[t as int].keys@.len()); }
            let mut q: usize = 0;
            while q < n
                invariant
                    nt == os.len(), os == ov@, t < nt, *o == os[t as int], n == o.keys@.len(), o.vals@.len() == n, q <= n,
                    6 <= dsh <= 30, outs_sound(os, mem),
                    vals@.len() == w, w as int == (1u64 << dsh) as int, pres@.len() == nw, nw as int == ((1u64 << dsh) >> 6u64) as int,
                    dsound(pres@, vals@, p as int, dlo, dsh, mem),
                    forall|t2: int| 0 <= t2 < t ==> #[trigger] dcov(os, pres@, p as int, dlo, dsh, t2, os[t2].keys@.len() as int),
                    dcov(os, pres@, p as int, dlo, dsh, t as int, q as int),
                decreases n - q,
            {
                let k = o.keys[q];
                if k >= dlo {
                    let d: u64 = ((k as i128) - (dlo as i128)) as u64;
                    proof { assert(d == doff(k, dlo)); }
                    if (d >> dsh) == p {
                        proof { lemma_dslot(d, dsh); }
                        let s: u64 = d - ((d >> dsh) << dsh);
                        let v = o.vals[q];
                        let wi = (s >> 6) as usize;
                        let ghost (pres0, vals0) = (pres@, vals@);
                        proof {
                            assert((s & 63u64) < 64) by (bit_vector);
                            assert(mem(os[t as int].keys@[q as int], os[t as int].vals@[q as int]));
                        }
                        vals.set(s as usize, v);
                        pres.set(wi, pres[wi] | (1u64 << (s & 63)));
                        proof {
                            lemma_set_bit(pres0, pres@, s);
                            assert(dkey(k, dlo, dsh, p as int, s));
                            assert forall|s2: u64| (s2 as int) < vals@.len() && #[trigger] fhas(pres@, s2) implies
                                exists|k2: i64| #[trigger] dkey(k2, dlo, dsh, p as int, s2) && mem(k2, vals@[s2 as int]) by {
                                if s2 == s {
                                    assert(dkey(k, dlo, dsh, p as int, s2) && mem(k, vals@[s2 as int]));
                                } else {
                                    assert((s2 >> 6u64) < pres0.len()) by {
                                        lemma_dslot_word(s2, dsh);
                                    }
                                    assert(fhas(pres0, s2));
                                    assert(vals@[s2 as int] == vals0[s2 as int]);
                                }
                            }
                            lemma_dcov_grow(os, pres0, pres@, p as int, dlo, dsh, t as int, s, nt as int);
                            assert forall|t2: int| 0 <= t2 < t implies #[trigger] dcov(os, pres@, p as int, dlo, dsh, t2, os[t2].keys@.len() as int) by {
                                assert(dcov(os, pres0, p as int, dlo, dsh, t2, os[t2].keys@.len() as int));
                            }
                            assert(dcov(os, pres@, p as int, dlo, dsh, t as int, q + 1)) by {
                                assert(dcov(os, pres@, p as int, dlo, dsh, t as int, q as int));
                                assert(fhas(pres@, s));
                            }
                        }
                    }
                }
                q = q + 1;
            }
            proof { assert(dcov(os, pres@, p as int, dlo, dsh, t as int, os[t as int].keys@.len() as int)); }
            t = t + 1;
        }
        DPart { pres, vals }
    }
}

/// A slot below `2^sh` lies in one of the `2^sh / 64` words.
pub proof fn lemma_dslot_word(s: u64, sh: u64)
    requires 6 <= sh <= 30, (s as int) < (1u64 << sh) as int,
    ensures (s >> 6u64) < ((1u64 << sh) >> 6u64),
{
    assert((s >> 6u64) < ((1u64 << sh) >> 6u64)) by (bit_vector) requires 6 <= sh <= 30, s < (1u64 << sh);
}

/// Setting a bit keeps every covered slot set.
proof fn lemma_dcov_grow(os: Seq<PSplit>, pres0: Seq<u64>, pres: Seq<u64>, p: int, dlo: i64, dsh: u64, t: int, s: u64, nt: int)
    requires
        (s >> 6u64) < pres0.len(), pres == pres0.update((s >> 6u64) as int, pres0[(s >> 6u64) as int] | (1u64 << (s & 63u64))),
        nt == os.len(), 6 <= dsh <= 30, pres0.len() == ((1u64 << dsh) >> 6u64) as int,
    ensures
        forall|t2: int, qe: int| 0 <= t2 < nt && #[trigger] dcov(os, pres0, p, dlo, dsh, t2, qe) ==> dcov(os, pres, p, dlo, dsh, t2, qe),
{
    lemma_set_bit(pres0, pres, s);
    assert forall|t2: int, qe: int| 0 <= t2 < nt && #[trigger] dcov(os, pres0, p, dlo, dsh, t2, qe) implies dcov(os, pres, p, dlo, dsh, t2, qe) by {
        assert forall|q: int| 0 <= q < qe && q < os[t2].keys@.len() && os[t2].keys@[q] >= dlo
            && dpidx(#[trigger] os[t2].keys@[q], dlo, dsh) == p implies fhas(pres, dsidx(os[t2].keys@[q], dlo, dsh)) by {
            let b = dsidx(os[t2].keys@[q], dlo, dsh);
            assert(fhas(pres0, b));
            lemma_dslot(doff(os[t2].keys@[q], dlo), dsh);
        }
    }
}

/// The dense form of `mem` from producer splits that are sound and together complete, with every key in
/// `[dlo, dkmax]` and `(dkmax - dlo) >> dsh < np`: one `DTask` per part.
pub fn build_dense(outs: Vec<PSplit>, psh: u64, pmask: u64, Ghost(mem): Ghost<spec_fn(i64, i64) -> bool>, dlo: i64, dkmax: i64,
    dsh: u64, np: usize, dcnt: usize, dispatch: &mut crate::gendb_entry::parallel::Dispatch) -> (ix: KIdx)
    requires
        psh < 64, pmask < 0x1_0000, forall|p: int| 0 <= p <= pmask ==> #[trigger] ptask_in(outs@, p, psh, pmask, mem),
        6 <= dsh <= 30, 1 <= np < 0x100_0000, dlo <= dkmax, (doff(dkmax, dlo) >> dsh) < np,
        forall|t: int, q: int| 0 <= t < outs@.len() && 0 <= q < outs@[t].keys@.len() ==> dlo <= #[trigger] outs@[t].keys@[q] <= dkmax,
    ensures kidx_ok(ix), ix.mem@ == mem, ix.psh == psh, ix.pmask == pmask,
{
    let ghost os = outs@;
    proof {
        assert forall|t: int| 0 <= t < os.len() implies (#[trigger] os[t]).vals@.len() == os[t].keys@.len() by {
            assert(ptask_in(os, 0, psh, pmask, mem));
            assert(split_wf(os[t], psh, pmask));
            lemma_split_slice(os[t], psh, pmask, 0);
        }
        assert(ptask_in(os, 0, psh, pmask, mem));
    }
    let arc = Arc::new(outs);
    let mut tasks: Vec<DTask> = Vec::with_capacity(np);
    let mut p: usize = 0;
    while p < np
        invariant
            p <= np, np < 0x100_0000, tasks@.len() == p, (*arc)@ == os, 6 <= dsh <= 30, outs_sound(os, mem),
            forall|q: int| 0 <= q < p ==> (#[trigger] tasks@[q]).pre() && tasks@[q].p == q && tasks@[q].dlo == dlo
                && tasks@[q].dsh == dsh && tasks@[q].mem@ == mem && (*tasks@[q].outs)@ == os,
        decreases np - p,
    {
        tasks.push(DTask { outs: arc.clone(), p: p as u64, dlo, dsh, mem: Ghost(mem) });
        p = p + 1;
    }
    let ghost tv = tasks@;
    let dparts = match crate::gendb_entry::parallel::fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { proof { assert(false); } Vec::new() },
    };
    let ix = KIdx { psh, pmask, parts: Vec::new(), mem: Ghost(mem), dn: true, dlo, dkmax, dsh, dcnt, dparts };
    proof {
        assert forall|q: int| 0 <= q < np implies dpart_ok(#[trigger] ix.dparts@[q], q, dlo, dsh, mem) by {
            assert(tv[q].post(dparts@[q]));
        }
        assert forall|k: i64, v: i64| #[trigger] mem(k, v) implies dlo <= k <= dkmax && dpidx(k, dlo, dsh) < np
            && fhas(ix.dparts@[dpidx(k, dlo, dsh)].pres@, dsidx(k, dlo, dsh)) by {
            let pk = kpart(k, psh, pmask);
            lemma_and_le(hkey(k) >> psh, pmask);
            reveal(kpart);
            assert(0 <= pk <= pmask);
            assert(ptask_in(os, pk, psh, pmask, mem));
            let (t, q) = choose|t: int, q: int| 0 <= t < os.len() && os[t].off@[pk] <= q < os[t].off@[pk + 1] && #[trigger] os[t].keys@[q] == k;
            assert(split_wf(os[t], psh, pmask));
            lemma_split_slice(os[t], psh, pmask, pk);
            assert(dlo <= os[t].keys@[q] <= dkmax);
            lemma_dpart_mono(doff(k, dlo), doff(dkmax, dlo), dsh);
            let dp = dpidx(k, dlo, dsh);
            assert(tv[dp].post(dparts@[dp]));
            assert(dcov(os, dparts@[dp].pres@, dp, dlo, dsh, t, os[t].keys@.len() as int));
        }
    }
    ix
}

/// The number of pairs of the index (saturating at `2^28`).
pub fn kidx_len(ix: &KIdx) -> (n: usize)
    ensures n <= 0x1000_0000,
{
    if ix.dn {
        return if ix.dcnt < 0x1000_0000 { ix.dcnt } else { 0x1000_0000 };
    }
    let mut n: usize = 0;
    let mut p: usize = 0;
    while p < ix.parts.len()
        invariant p <= ix.parts@.len(), n <= 0x1000_0000,
        decreases ix.parts@.len() - p,
    {
        let k = ix.parts[p].keys.len();
        n = if k < 0x1000_0000 - n { n + k } else { 0x1000_0000 };
        p = p + 1;
    }
    n
}

/// The order index of the producer splits: the dense form when their keys span fewer than `64 * pairs + extra`
/// slots and fewer than `2^28` (2 GB of values), else the hash form. Cost model: the dense form zeroes 8 bytes and
/// a bit per slot (about 1 ns) and fills a slot per pair; the hash form costs tens of ns per pair to build and a
/// cache miss or more per probe, while dense probes of ascending keys read ascending slots. `extra`: slots the
/// caller's probes pay for (a few ns saved per probe). `nt`: the parallel tasks the dense form may use (at most 8 parts:
/// each part task reads every pair).
pub fn build_order_index(outs: Vec<PSplit>, psh: u64, pmask: u64, Ghost(mem): Ghost<spec_fn(i64, i64) -> bool>, nt: usize,
    extra: usize, dispatch: &mut crate::gendb_entry::parallel::Dispatch) -> (ix: KIdx)
    requires
        psh < 64, pmask < 0x1_0000, 1 <= nt, forall|p: int| 0 <= p <= pmask ==> #[trigger] ptask_in(outs@, p, psh, pmask, mem),
        forall|t: int| 0 <= t < outs@.len() ==> split_rng(#[trigger] outs@[t]),
    ensures kidx_ok(ix), ix.mem@ == mem, ix.psh == psh, ix.pmask == pmask,
{
    let ghost os = outs@;
    // pairs and key bounds of all producers
    let mut cnt: usize = 0;
    let mut kmin: i64 = i64::MAX;
    let mut kmax: i64 = i64::MIN;
    let mut t: usize = 0;
    while t < outs.len()
        invariant
            t <= outs@.len(), outs@ == os, cnt <= 0x1000_0000,
            forall|t2: int| 0 <= t2 < os.len() ==> split_rng(#[trigger] os[t2]),
            forall|t2: int, q: int| 0 <= t2 < t && 0 <= q < os[t2].keys@.len() ==> kmin <= #[trigger] os[t2].keys@[q] <= kmax,
        decreases outs@.len() - t,
    {
        let o = &outs[t];
        let n = o.keys.len();
        if n > 0 {
            if o.kmin < kmin { kmin = o.kmin; }
            if o.kmax > kmax { kmax = o.kmax; }
        }
        cnt = if n < 0x1000_0000 - cnt { cnt + n } else { 0x1000_0000 };
        proof {
            assert(split_rng(os[t as int]));
            assert forall|t2: int, q: int| 0 <= t2 < t + 1 && 0 <= q < os[t2].keys@.len() implies kmin <= #[trigger] os[t2].keys@[q] <= kmax by {
                if t2 == t as int { assert(os[t2].kmin <= os[t2].keys@[q] <= os[t2].kmax); }
            }
        }
        t = t + 1;
    }
    if cnt > 0 && kmin <= kmax {
        let range: i128 = (kmax as i128) - (kmin as i128);
        if range < 64 * (cnt as i128) + (extra as i128) + 4096 && range < 0x1000_0000 {
            let ndt: u64 = if nt < 8 { nt as u64 } else { 8 };
            let r: u64 = range as u64;
            let mut dsh: u64 = 12;
            while dsh < 30 && (r >> dsh) >= ndt
                invariant 12 <= dsh <= 30,
                decreases 30 - dsh,
            {
                dsh = dsh + 1;
            }
            proof {
                assert(r == doff(kmax, kmin));
                assert((r >> dsh) < 8) by {
                    if dsh < 30 { assert((r >> dsh) < ndt); } else { assert((r >> 30u64) < 8) by (bit_vector) requires r < 0x1000_0000u64; }
                }
            }
            let np = ((r >> dsh) + 1) as usize;
            proof {
                assert forall|t2: int, q: int| 0 <= t2 < os.len() && 0 <= q < os[t2].keys@.len() implies
                    kmin <= #[trigger] os[t2].keys@[q] <= kmax by {}
            }
            return build_dense(outs, psh, pmask, Ghost(mem), kmin, kmax, dsh, np, cnt, dispatch);
        }
    }
    build_kidx(outs, psh, pmask, Ghost(mem), dispatch)
}

} // verus!
