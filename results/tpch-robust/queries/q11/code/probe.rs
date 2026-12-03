//! The supplier probe of the scan (`scan::Probe`) for every layout of the supplier keys:
//! - dense keys (`s_suppkey = s_suppkey[0] + row`, checked by `supp::supplier_bits`): the row bitmap is already
//!   the exact key bitmap (`lemma_dense_kbits`);
//! - keys in a range of at most `RANGE_PER_SUPPLIER` keys per supplier: an exact bitmap over `[kmin, kmax]`
//!   (`offset_bits`, one pass over the suppliers);
//! - keys spread wider: the keys of the qualifying suppliers in hash buckets (sorted instead, for a binary search,
//!   when a bucket would hold more than `MAX_BUCKET` keys) and a filter bitmap of `2^(64 - shift)` slots, about
//!   `SLOTS_PER_KEY` per qualifying key, with the slot of every qualifying key set (`hashed_filter`).
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::stores::StoresView;
use crate::agent::model::*;
use crate::agent::supp::*;
use crate::agent::scan::{bits_ok, kbits_ok, hashed_ok, sorted_ok, hprobe_ok, bucket_has, slot, pslot, fslot, hash_slot,
    hash_pslot, Probe, probe_ok};
use crate::agent::common::bitmap::{bit_at, wbit, lemma_set_bit, lemma_zero_word};
use crate::agent::common::kset::{has_key, incr, kset_has, sort_unique};
use crate::agent::part::{PartTask, PartOut, part_ok, part_of, lemma_part_has};
use crate::agent::common::msort::pairs;
use crate::agent::filter::Sorted;
use crate::gendb_entry::parallel::WorkerTask;

verus! {

/// Suppliers' key range covered by an exact bitmap: at most this many keys per supplier (4 bytes of bitmap per
/// supplier).
pub const RANGE_PER_SUPPLIER: usize = 32;

/// Filter slots per qualifying supplier key (a false hit costs one bucket search).
pub const SLOTS_PER_KEY: usize = 8;

/// The most keys in one hash bucket: with a larger bucket (keys that collide in the hash), the qualifying keys are
/// sorted and searched by bisection instead, so a lookup costs at most `MAX_BUCKET` or `log2(keys)` steps.
pub const MAX_BUCKET: usize = 64;

/// Some supplier row before `b` has key `s` and lies in a nation named `p`.
pub open spec fn seen(sv: StoresView, p: Seq<u8>, b: int, s: int) -> bool {
    exists|x: int| 0 <= x < b && #[trigger] s_keys(sv)[x] == s && supp_ok(sv, p, x)
}

/// With dense keys, the row bitmap is the exact key bitmap.
pub proof fn lemma_dense_kbits(words: Seq<u64>, sv: StoresView, p: Seq<u8>, base: int)
    requires
        stores_wf(sv), keys_ok(sv), bits_ok(words, supp_n(sv) as int, sv, p), words.len() >= 1,
        dense_range(sv, base, 0, supp_n(sv) as int),
    ensures kbits_ok(words, base, supp_n(sv) as int, sv, p),
{
    let ns = supp_n(sv) as int;
    assert forall|o: int| 0 <= o < ns implies #[trigger] bit_at(words, o) == key_ok(sv, p, base + o) by {
        assert(s_keys(sv)[o] == base + o);
        if key_ok(sv, p, base + o) {
            let b = choose|b: int| 0 <= b < supp_n(sv) && #[trigger] s_keys(sv)[b] == base + o && supp_ok(sv, p, b);
            assert(s_keys(sv)[b] == base + b);
        }
    }
    assert forall|s: int| #[trigger] key_ok(sv, p, s) implies base <= s < base + ns by {
        let b = choose|b: int| 0 <= b < supp_n(sv) && #[trigger] s_keys(sv)[b] == s && supp_ok(sv, p, b);
        assert(s_keys(sv)[b] == base + b);
    }
}

/// Whether supplier row `b` lies in a nation named `p` (`want`: the nations' keys, strictly increasing).
#[inline(always)]
pub fn supp_hit(snk: &'static [i64], b: usize, want: &Vec<i64>, nwant: usize, mask: u64,
    Ghost(sv): Ghost<StoresView>, Ghost(p): Ghost<Seq<u8>>) -> (r: bool)
    requires
        snk@ == s_nks(sv), b < supp_n(sv), stores_wf(sv),
        want_ok(sv, p, want@), nwant == want@.len(), incr(want@), mask_ok(mask, want@),
    ensures r == supp_ok(sv, p, b as int),
    no_unwind
{
    let nk = snk[b];
    proof {
        lemma_supp_ok_want(sv, p, want@, b as int);
        assert(in_want(want@, nk as int) == has_key(want@, nk as int));
        if 0 <= nk && nk < 64 {
            assert(wbit(mask, (nk as u64) as int) <==> in_want(want@, nk as int));
        }
    }
    if 0 <= nk && nk < 64 { (mask >> (nk as u64)) & 1u64 == 1u64 } else { kset_has(want, nwant, nk) }
}

/// Whether supplier row `b` lies in a nation named `p`, by the row bitmap.
#[inline(always)]
pub fn row_hit(rows: &Vec<u64>, b: usize, Ghost(sv): Ghost<StoresView>, Ghost(p): Ghost<Seq<u8>>) -> (r: bool)
    requires bits_ok(rows@, supp_n(sv) as int, sv, p), b < supp_n(sv),
    ensures r == supp_ok(sv, p, b as int),
{
    proof {
        assert(b / 64 < rows@.len()) by (nonlinear_arith) requires b < supp_n(sv), 64 * rows@.len() >= supp_n(sv);
        assert(bit_at(rows@, b as int) == supp_ok(sv, p, b as int));
    }
    (rows[b / 64] >> ((b % 64) as u64)) & 1u64 == 1u64
}

/// The smallest and the largest supplier key.
pub fn key_range(skeys: &'static [i64], ns: usize, Ghost(sv): Ghost<StoresView>) -> (r: (i64, i64))
    requires skeys@ == s_keys(sv), ns == supp_n(sv), ns >= 1,
    ensures r.0 <= r.1, forall|b: int| 0 <= b < ns ==> r.0 <= #[trigger] s_keys(sv)[b] <= r.1,
{
    let mut lo = skeys[0];
    let mut hi = skeys[0];
    let mut b: usize = 1;
    while b < ns
        invariant
            skeys@ == s_keys(sv), ns == supp_n(sv), 1 <= b <= ns, lo <= hi,
            forall|x: int| 0 <= x < b ==> lo <= #[trigger] s_keys(sv)[x] <= hi,
        decreases ns - b,
    {
        let k = skeys[b];
        if k < lo { lo = k; }
        if k > hi { hi = k; }
        b = b + 1;
    }
    (lo, hi)
}

/// Set bit `o` of `words`.
fn set_bit(words: &mut Vec<u64>, o: usize)
    requires o < 64 * old(words)@.len(),
    ensures
        final(words)@.len() == old(words)@.len(),
        forall|x: int| 0 <= x < 64 * old(words)@.len() ==> #[trigger] bit_at(final(words)@, x) == (x == o || bit_at(old(words)@, x)),
{
    let ghost w0 = words@;
    let i = o / 64;
    let b: u64 = (o % 64) as u64;
    let w = words[i];
    words.set(i, w | (1u64 << b));
    proof {
        lemma_set_bit(w, b);
        assert forall|x: int| 0 <= x < 64 * w0.len() implies #[trigger] bit_at(words@, x) == (x == o || bit_at(w0, x)) by {
            if x / 64 == i as int {
                if x != o {
                    assert(x % 64 != o % 64) by {
                        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x, 64);
                        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(o as int, 64);
                    }
                    let c = (x % 64) as u64;
                    assert(wbit(w | (1u64 << b), c as int) == wbit(w, c as int));
                }
            } else {
                assert(words@[x / 64] == w0[x / 64]);
            }
        }
    }
}

/// The exact bitmap over the keys `kmin .. kmin + nbits` (every supplier key among them).
pub fn offset_bits(skeys: &'static [i64], ns: usize, kmin: i64, nbits: usize, rows: &Vec<u64>,
    Ghost(sv): Ghost<StoresView>, Ghost(p): Ghost<Seq<u8>>) -> (words: Vec<u64>)
    requires
        stores_wf(sv), skeys@ == s_keys(sv), ns == supp_n(sv), bits_ok(rows@, ns as int, sv, p),
        forall|b: int| 0 <= b < ns ==> kmin <= #[trigger] s_keys(sv)[b] < kmin + nbits,
        nbits <= 0x4000_0000_0000_0000,
    ensures kbits_ok(words@, kmin as int, nbits as int, sv, p),
{
    let nw = nbits / 64 + 1;
    let mut words: Vec<u64> = vec![0u64; nw];
    proof {
        lemma_zero_word();
        assert forall|o: int| 0 <= o < nbits implies !#[trigger] bit_at(words@, o) by {
            assert(o / 64 < nw);
            assert(words@[o / 64] == 0u64);
            assert(wbit(0u64, (o % 64) as u64 as int) == false);
        }
    }
    let mut b: usize = 0;
    while b < ns
        invariant
            stores_wf(sv), skeys@ == s_keys(sv), ns == supp_n(sv), b <= ns, bits_ok(rows@, ns as int, sv, p),
            forall|x: int| 0 <= x < ns ==> kmin <= #[trigger] s_keys(sv)[x] < kmin + nbits,
            nbits <= 0x4000_0000_0000_0000, words@.len() == nw, nw == nbits / 64 + 1,
            forall|o: int| 0 <= o < nbits ==> #[trigger] bit_at(words@, o) == seen(sv, p, b as int, kmin + o),
        decreases ns - b,
    {
        let hit = row_hit(rows, b, Ghost(sv), Ghost(p));
        let ghost w0 = words@;
        let k = skeys[b];
        proof {
            assert(kmin <= s_keys(sv)[b as int] < kmin + nbits);
        }
        let o = (k as i128 - kmin as i128) as usize;
        if hit {
            set_bit(&mut words, o);
        }
        proof {
            assert forall|x: int| 0 <= x < nbits implies #[trigger] bit_at(words@, x) == seen(sv, p, b + 1, kmin + x) by {
                assert(bit_at(w0, x) == seen(sv, p, b as int, kmin + x));
                if seen(sv, p, b as int, kmin + x) {
                    let y = choose|y: int| 0 <= y < b && #[trigger] s_keys(sv)[y] == kmin + x && supp_ok(sv, p, y);
                    assert(seen(sv, p, b + 1, kmin + x));
                }
                if seen(sv, p, b + 1, kmin + x) {
                    let y = choose|y: int| 0 <= y < b + 1 && #[trigger] s_keys(sv)[y] == kmin + x && supp_ok(sv, p, y);
                    if y < b { assert(seen(sv, p, b as int, kmin + x)); }
                }
                if hit && x == o {
                    assert(s_keys(sv)[b as int] == kmin + x);
                }
            }
        }
        b = b + 1;
    }
    proof {
        assert forall|o: int| 0 <= o < nbits implies #[trigger] bit_at(words@, o) == key_ok(sv, p, kmin + o) by {
            assert(seen(sv, p, ns as int, kmin + o) == key_ok(sv, p, kmin + o));
        }
        assert forall|s: int| #[trigger] key_ok(sv, p, s) implies kmin <= s < kmin + nbits by {
            let x = choose|x: int| 0 <= x < supp_n(sv) && #[trigger] s_keys(sv)[x] == s && supp_ok(sv, p, x);
        }
    }
    words
}

/// The filter bitmap of `nw` words with the slot `fslot(key, shift, fmix)` of every key of `qk` set, and the number
/// of keys whose slot was already set.
fn fill_filter(qk: &Vec<i64>, nq: usize, shift: u64, top: u64, nw: usize, fmix: bool) -> (r: (Vec<u64>, usize))
    requires
        nq == qk@.len(), 34 <= shift <= 52,
        top == 0xFFFF_FFFF_FFFF_FFFFu64 >> shift, top < 64 * nw, top < 0x4000_0000u64,
    ensures
        r.0@.len() == nw, r.1 <= nq,
        forall|x: int| 0 <= x < nq ==> #[trigger] bit_at(r.0@, fslot(qk@[x], shift, fmix)),
{
    let mut words: Vec<u64> = vec![0u64; nw];
    let mut dup: usize = 0;
    let mut i: usize = 0;
    while i < nq
        invariant
            nq == qk@.len(), i <= nq, words@.len() == nw, 34 <= shift <= 52, dup <= i,
            top == 0xFFFF_FFFF_FFFF_FFFFu64 >> shift, top < 64 * nw, top < 0x4000_0000u64,
            forall|x: int| 0 <= x < i ==> #[trigger] bit_at(words@, fslot(qk@[x], shift, fmix)),
        decreases nq - i,
    {
        let h = if fmix { hash_pslot(qk[i], shift) } else { hash_slot(qk[i], shift) };
        let ghost w0 = words@;
        proof {
            crate::agent::scan::lemma_slot_in(qk@[i as int], shift, nw as int);
            assert(h < 0x4000_0000u64);
            assert((h as usize) as int == h as int);
            assert((h as usize) / 64 < nw) by (nonlinear_arith) requires (h as usize) < 64 * nw;
        }
        let hu = h as usize;
        let was = (words[hu / 64] >> ((hu % 64) as u64)) & 1u64;
        if was == 1u64 {
            dup = dup + 1;
        }
        set_bit(&mut words, hu);
        proof {
            assert forall|x: int| 0 <= x < i + 1 implies #[trigger] bit_at(words@, fslot(qk@[x], shift, fmix)) by {
                crate::agent::scan::lemma_slot_in(qk@[x], shift, nw as int);
                if x < i { assert(bit_at(w0, fslot(qk@[x], shift, fmix))); }
            }
        }
        i = i + 1;
    }
    (words, dup)
}

/// The most keys in one of the `np` buckets `[offs[b], offs[b + 1])`.
fn largest_bucket(offs: &Vec<usize>, np: usize) -> (big: usize)
    requires offs@.len() == np + 1,
{
    let mut big: usize = 0;
    let mut b: usize = 0;
    while b < np
        invariant offs@.len() == np + 1, b <= np,
        decreases np - b,
    {
        let lo = offs[b];
        let hi = offs[b + 1];
        if hi > lo && hi - lo > big {
            big = hi - lo;
        }
        b = b + 1;
    }
    big
}

/// The hashed filter: the filter bitmap, shift and hash (`fmix`), and the keys of the qualifying suppliers in
/// `2^qlg` hash buckets (`keys`, `offsets`, `qlg`), or, when a bucket would hold more than `MAX_BUCKET` keys,
/// strictly increasing (the flag `bsearch`).
pub fn hashed_filter(skeys: &'static [i64], ns: usize, rows: &Vec<u64>,
    Ghost(sv): Ghost<StoresView>, Ghost(p): Ghost<Seq<u8>>) -> (r: (Vec<u64>, u64, bool, Vec<i64>, Vec<usize>, u64, bool))
    requires
        stores_wf(sv), skeys@ == s_keys(sv), ns == supp_n(sv), bits_ok(rows@, ns as int, sv, p),
    ensures hprobe_ok(r.0@, r.1, r.2, r.3@, r.4@, r.5, r.6, sv, p),
{
    // the qualifying keys
    let mut qk: Vec<i64> = Vec::new();
    let mut b: usize = 0;
    while b < ns
        invariant
            stores_wf(sv), skeys@ == s_keys(sv), ns == supp_n(sv), b <= ns, bits_ok(rows@, ns as int, sv, p),
            forall|s: int| #[trigger] has_key(qk@, s) == seen(sv, p, b as int, s),
        decreases ns - b,
    {
        let hit = row_hit(rows, b, Ghost(sv), Ghost(p));
        let ghost q0 = qk@;
        if hit {
            qk.push(skeys[b]);
        }
        proof {
            assert forall|s: int| #[trigger] has_key(qk@, s) == seen(sv, p, b + 1, s) by {
                if has_key(q0, s) {
                    let i = choose|i: int| 0 <= i < q0.len() && #[trigger] q0[i] as int == s;
                    assert(qk@[i] == q0[i]);
                }
                if has_key(qk@, s) {
                    let i = choose|i: int| 0 <= i < qk@.len() && #[trigger] qk@[i] as int == s;
                    if i < q0.len() { assert(q0[i] == qk@[i]); }
                }
                if seen(sv, p, b as int, s) {
                    let y = choose|y: int| 0 <= y < b && #[trigger] s_keys(sv)[y] == s && supp_ok(sv, p, y);
                    assert(seen(sv, p, b + 1, s));
                }
                if seen(sv, p, b + 1, s) {
                    let y = choose|y: int| 0 <= y < b + 1 && #[trigger] s_keys(sv)[y] == s && supp_ok(sv, p, y);
                    if y < b { assert(seen(sv, p, b as int, s)); }
                }
                if hit {
                    assert(qk@[q0.len() as int] == s_keys(sv)[b as int]);
                }
            }
        }
        b = b + 1;
    }
    let nq = qk.len();
    // 2^lg filter slots: at least SLOTS_PER_KEY per key, at least 2^12, at most 2^30
    let mut lg: u64 = 12;
    while lg < 30 && ((1u64 << lg) / (SLOTS_PER_KEY as u64)) < nq as u64
        invariant 12 <= lg <= 30,
        decreases 30 - lg,
    {
        lg = lg + 1;
    }
    let shift: u64 = 64 - lg;
    proof {
        assert((0xFFFF_FFFF_FFFF_FFFFu64 >> shift) < 0x4000_0000u64) by (bit_vector) requires 34 <= shift <= 52;
    }
    let top: u64 = 0xFFFF_FFFF_FFFF_FFFFu64 >> shift;
    let nw: usize = (top / 64 + 1) as usize;
    proof {
        assert(top < 64 * nw) by (nonlinear_arith) requires nw == top / 64 + 1;
    }
    // the filter by the plain hash; rebuilt with the premixed hash when more than half of the keys found their slot
    // already set (keys that share the top bits of their product with the multiplier)
    let (w0, dup) = fill_filter(&qk, nq, shift, top, nw, false);
    let fmix = nq >= 16 && dup > nq / 2;
    let words = if fmix { fill_filter(&qk, nq, shift, top, nw, true).0 } else { w0 };
    // 2^qlg buckets, about one key each
    let mut qlg: u64 = 1;
    while qlg < 24 && ((1u64 << qlg) as usize) < nq
        invariant 1 <= qlg <= 24,
        decreases 24 - qlg,
    {
        qlg = qlg + 1;
    }
    proof {
        assert((1u64 << qlg) <= 0x100_0000u64) by (bit_vector) requires 1 <= qlg <= 24;
    }
    let np: usize = (1u64 << qlg) as usize;
    let zeros: Vec<i128> = vec![0i128; nq];
    let ghost src = pairs(zeros@, qk@, 0, nq as int);
    let ghost qkv = qk@;
    let qc = qk.clone();
    proof {
        assert(qc@ == qk@);
    }
    let task = PartTask { list: Sorted { v: zeros, k: qc, n: nq }, lg: qlg, np };
    let po = task.run();
    let ghost pov = po;
    let PartOut { v: _, k: qkeys, n: _, offs: qoffs, src: _ } = po;
    proof {
        assert(part_ok(pov, np as int, qlg));
        assert forall|s: i64| #[trigger] key_ok(sv, p, s as int)
            == bucket_has(qkeys@, qoffs@, pslot(s, (64 - qlg) as u64), s as int) by {
            let b = pslot(s, (64 - qlg) as u64);
            crate::agent::scan::lemma_slot_bucket(s, qlg);
            assert(has_key(qkv, s as int) == seen(sv, p, ns as int, s as int));
            assert(seen(sv, p, ns as int, s as int) == key_ok(sv, p, s as int));
            let part = part_of(src, b, qlg);
            assert(pairs(pov.v@, qkeys@, qoffs@[b] as int, qoffs@[b + 1] as int) == part);
            lemma_part_has(src, b, qlg, s as int);
            if bucket_has(qkeys@, qoffs@, b, s as int) {
                let i = choose|i: int| qoffs@[b] <= i < qoffs@[b + 1] && #[trigger] qkeys@[i] as int == s as int;
                assert(part[i - qoffs@[b]].1 == s as int);
                let j = choose|j: int| 0 <= j < src.len() && #[trigger] src[j].1 == s as int;
                assert(qkv[j] as int == s as int);
            }
            if key_ok(sv, p, s as int) {
                let j = choose|j: int| 0 <= j < qkv.len() && #[trigger] qkv[j] as int == s as int;
                assert(src[j].1 == s as int);
                let i = choose|i: int| 0 <= i < part.len() && #[trigger] part[i].1 == s as int;
                assert(qkeys@[qoffs@[b] + i] as int == s as int);
            }
        }
        assert forall|s: i64| #[trigger] key_ok(sv, p, s as int) implies bit_at(words@, fslot(s, shift, fmix)) by {
            assert(has_key(qkv, s as int) == seen(sv, p, ns as int, s as int));
            let j = choose|j: int| 0 <= j < qkv.len() && #[trigger] qkv[j] as int == s as int;
            assert(qkv[j] == s);
        }
    }
    if largest_bucket(&qoffs, np) > MAX_BUCKET {
        let qs = sort_unique(&qk);
        proof {
            assert forall|s: i64| #[trigger] key_ok(sv, p, s as int) == has_key(qs@, s as int) by {
                assert(has_key(qs@, s as int) == has_key(qkv, s as int));
                assert(has_key(qkv, s as int) == seen(sv, p, ns as int, s as int));
                assert(seen(sv, p, ns as int, s as int) == key_ok(sv, p, s as int));
            }
            assert forall|s: i64| #[trigger] key_ok(sv, p, s as int) implies bit_at(words@, fslot(s, shift, fmix)) by {
                assert(has_key(qkv, s as int) == seen(sv, p, ns as int, s as int));
                let j = choose|j: int| 0 <= j < qkv.len() && #[trigger] qkv[j] as int == s as int;
                assert(qkv[j] == s);
            }
        }
        return (words, shift, fmix, qs, qoffs, qlg, true);
    }
    (words, shift, fmix, qkeys, qoffs, qlg, false)
}

} // verus!
