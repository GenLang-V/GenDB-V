//! The key map: what the lineitem scan needs to know about a part key, built from the part tasks' buckets.
//!
//! Positions come from multiplicative hashes of the key folded to fewer bits (`k ^ (k >> 32)`, `k`: the key as 64
//! bits), so keys with zero low bits or structure only in high bits (packed pairs, sharded ids, strides) still spread:
//! 1. a blocked Bloom filter (`cb`, `CB_WORDS` words, 512 KiB, small enough to stay in a core's L2 cache while the
//!    scan streams `l_partkey` past it), addressed by `hf(x)`: the low 32 folded bits times a 32-bit odd constant (one
//!    32x32 multiplication per key, cheap in the scan's vector loop): word `hword(x)` = product bits 16..31 (the top
//!    of the 32-bit multiplicative hash), bits `hb1(x)`, `hb2(x)` = product bits 32.. and 38..; `hhit(cb, x)`. Keys
//!    whose folds agree share their positions: that only adds filter candidates, which the table rejects;
//! 2. the keys are split into `nparts(lp) = 2^lp` partitions by the top `lp` bits of the filter word (`hpart`), so
//!    partition `p` owns the filter words `p * seg_len(lp) ..` (its segment) and has its own table from key to branch
//!    code (`Sub`, `common::key_tags`: open addressing, home slot from the top bits of the full 64-bit hash `hx(x)`,
//!    which keeps distinct keys distinct).
//!
//! The partitions are built by parallel tasks (`build::BuildTask`, each reading its partition's bucket of every part
//! task); the calling thread joins the segments into the filter (`assemble`).
//!
//! `kbit(sv, ps, k, x)`: some part row with key `x` satisfies branch `k`. The part key is a primary key, so for a
//! lineitem row this is "its part satisfies branch `k`" (`scan::lemma_kbit_part`).
use vstd::prelude::*;
use vstd::arithmetic::power2::{pow2, lemma2_to64};
use vstd::bits::{lemma_u64_shr_is_div, lemma_u64_shl_is_mul, lemma_u64_low_bits_mask_is_mod, lemma_u64_pow2_no_overflow, low_bits_mask};
use crate::gendb_entry::stores::StoresView;
use crate::spec::ast::Literal;
use crate::agent::tables::*;
use crate::agent::line::*;
use crate::agent::parts::*;
use crate::agent::common::bits::*;
use crate::agent::common::key_tags::*;

verus! {

/// Words of the Bloom filter (512 KiB): the hash's top 16 bits pick the word.
pub const CB_WORDS: usize = 65536;

/// The multiplier of the table hash (2^64 / golden ratio, odd).
pub const HASH_MUL: u64 = 0x9e37_79b9_7f4a_7c15;

/// The multiplier of the filter hash (2^32 / golden ratio, odd).
pub const FILTER_MUL: u64 = 0x9e37_79b1;

/// The two's-complement bits of a key (only hashed, never compared).
pub open spec fn kbits(x: i64) -> u64 { #[verifier::truncate] (x as u64) }

/// The table hash of key `x`: its folded bits times the 64-bit multiplier (a bijection of the key).
pub open spec fn hx(x: i64) -> u64 { (kbits(x) ^ (kbits(x) >> 32u64)).wrapping_mul(HASH_MUL) }

/// The filter hash of key `x`: the low 32 folded bits times the 32-bit multiplier (a 64-bit product).
pub open spec fn hf(x: i64) -> u64 { ((kbits(x) ^ (kbits(x) >> 32u64)) & 0xffff_ffffu64).wrapping_mul(FILTER_MUL) }

/// The filter word of key `x` (product bits 16..31) and its two bits (product bits 32..37 and 38..43).
pub open spec fn hword(x: i64) -> int { ((hf(x) >> 16u64) & 65535u64) as int }
pub open spec fn hb1(x: i64) -> u64 { (hf(x) >> 32u64) & 63u64 }
pub open spec fn hb2(x: i64) -> u64 { (hf(x) >> 38u64) & 63u64 }

/// Both filter bits of key `x` are set.
pub open spec fn hhit(cb: Seq<u64>, x: i64) -> bool {
    bit(cb[hword(x)], hb1(x)) && bit(cb[hword(x)], hb2(x))
}

/// Partitions (`2^lp`) and the filter words of one partition (`2^(16 - lp)`).
pub open spec fn nparts(lp: u64) -> int { pow2(lp as nat) as int }
pub open spec fn seg_len(lp: u64) -> int { pow2((16 - lp) as nat) as int }

/// The partition of key `x` (the top `lp` bits of its filter word) and its word inside the partition's segment.
pub open spec fn hpart(lp: u64, x: i64) -> int { hword(x) / seg_len(lp) }
pub open spec fn hlocal(lp: u64, x: i64) -> int { hword(x) % seg_len(lp) }

/// Both filter bits of key `x` are set in its partition's segment.
pub open spec fn seghit(seg: Seq<u64>, lp: u64, x: i64) -> bool {
    bit(seg[hlocal(lp, x)], hb1(x)) && bit(seg[hlocal(lp, x)], hb2(x))
}

/// The table home of key `x` for a table of `mm + 1` home slots: table hash bits `sh ..`.
pub open spec fn thome(sh: u64, mm: u64) -> spec_fn(i64) -> int { |x: i64| ((hx(x) >> sh) & mm) as int }

/// The table hash of a key, as the scan and the build compute it.
#[inline(always)]
pub fn hx_exec(x: i64) -> (h: u64)
    ensures h == hx(x),
    no_unwind
{
    let k = #[verifier::truncate] (x as u64);
    (k ^ (k >> 32u64)).wrapping_mul(HASH_MUL)
}

/// The filter hash of a key, as the scan and the build compute it.
#[inline(always)]
pub fn hf_exec(x: i64) -> (h: u64)
    ensures h == hf(x),
    no_unwind
{
    let k = #[verifier::truncate] (x as u64);
    ((k ^ (k >> 32u64)) & 0xffff_ffffu64).wrapping_mul(FILTER_MUL)
}

/// The filter word and bits of a key are inside the filter and the word.
pub proof fn lemma_hword(x: i64)
    ensures 0 <= hword(x) < CB_WORDS, hb1(x) < 64, hb2(x) < 64,
{
    let h = hf(x);
    assert((h >> 16u64) & 65535u64 < 65536u64) by (bit_vector);
    assert((h >> 32u64) & 63u64 < 64u64) by (bit_vector);
    assert((h >> 38u64) & 63u64 < 64u64) by (bit_vector);
}

/// The segments of the partitions tile the filter.
pub proof fn lemma_seg(lp: u64)
    requires lp <= 6,
    ensures
        seg_len(lp) * nparts(lp) == CB_WORDS, 1024 <= seg_len(lp) <= 65536, 1 <= nparts(lp) <= 64,
{
    lemma2_to64();
    if lp == 0 {
        assert(seg_len(lp) == 65536 && nparts(lp) == 1);
    } else if lp == 1 {
        assert(seg_len(lp) == 32768 && nparts(lp) == 2);
    } else if lp == 2 {
        assert(seg_len(lp) == 16384 && nparts(lp) == 4);
    } else if lp == 3 {
        assert(seg_len(lp) == 8192 && nparts(lp) == 8);
    } else if lp == 4 {
        assert(seg_len(lp) == 4096 && nparts(lp) == 16);
    } else if lp == 5 {
        assert(seg_len(lp) == 2048 && nparts(lp) == 32);
    } else {
        assert(seg_len(lp) == 1024 && nparts(lp) == 64);
    }
}

/// A key's filter word is its partition's segment start plus its word in the segment.
pub proof fn lemma_split_word(lp: u64, x: i64)
    requires lp <= 6,
    ensures
        hword(x) == hpart(lp, x) * seg_len(lp) + hlocal(lp, x),
        0 <= hpart(lp, x) < nparts(lp), 0 <= hlocal(lp, x) < seg_len(lp),
{
    lemma_hword(x);
    lemma_seg(lp);
    let a = hword(x);
    let s = seg_len(lp);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(a, s);
    vstd::arithmetic::mul::lemma_mul_is_commutative(s, a / s);
    vstd::arithmetic::div_mod::lemma_mod_pos_bound(a, s);
    vstd::arithmetic::div_mod::lemma_div_pos_is_pos(a, s);
    if a / s >= nparts(lp) {
        vstd::arithmetic::mul::lemma_mul_inequality(nparts(lp), a / s, s);
        assert(nparts(lp) * s == s * nparts(lp)) by (nonlinear_arith);
    }
}

/// The partition and the segment word of the key whose filter hash is `h`; `c == 16 - lp`.
#[inline(always)]
pub fn hsplit(h: u64, c: u64, Ghost(lp): Ghost<u64>, Ghost(x): Ghost<i64>) -> (r: (usize, usize))
    requires h == hf(x), lp <= 6, c == 16 - lp,
    ensures r.0 as int == hpart(lp, x), r.1 as int == hlocal(lp, x), r.0 < nparts(lp), r.1 < seg_len(lp),
    no_unwind
{
    let a = (h >> 16u64) & 65535u64;
    proof {
        assert((h >> 16u64) & 65535u64 < 65536u64) by (bit_vector);
        lemma_u64_shr_is_div(a, c);
        lemma_u64_pow2_no_overflow(c as nat);
        lemma_u64_shl_is_mul(1u64, c);
        lemma_u64_low_bits_mask_is_mod(a, c as nat);
        lemma_split_word(lp, x);
    }
    let s = 1u64 << c;
    proof {
        assert(s as int == pow2(c as nat));
        assert(low_bits_mask(c as nat) == pow2(c as nat) - 1);
        assert((s - 1) as u64 == low_bits_mask(c as nat) as u64);
    }
    ((a >> c) as usize, (a & (s - 1)) as usize)
}

/// A table home is below `mm + 1`.
pub proof fn lemma_thome(sh: u64, mm: u64)
    ensures forall|x: i64| #[trigger] (thome(sh, mm))(x) <= mm as int,
{
    assert forall|x: i64| #[trigger] (thome(sh, mm))(x) <= mm as int by {
        let h = hx(x);
        assert((h >> sh) & mm <= mm) by (bit_vector);
    }
}

/// Part row `r` exists and satisfies some branch.
pub open spec fn anyp(sv: StoresView, ps: Seq<Literal>) -> spec_fn(int) -> bool {
    |r: int| r < n_p(sv) && (pcond(sv, ps, 0, r) || pcond(sv, ps, 1, r) || pcond(sv, ps, 2, r))
}

/// Some part row with key `x` satisfies branch `k`.
pub open spec fn kbit(sv: StoresView, ps: Seq<Literal>, k: int, x: int) -> bool {
    exists|a: int| 0 <= a < n_p(sv) && #[trigger] p_key(sv)[a] as int == x && pcond(sv, ps, k, a)
}

/// Some part row with key `x` satisfies some branch.
pub open spec fn qkey(sv: StoresView, ps: Seq<Literal>, x: i64) -> bool {
    kbit(sv, ps, 0, x as int) || kbit(sv, ps, 1, x as int) || kbit(sv, ps, 2, x as int)
}

/// The branch code of three branch bits: bit `k` for branch `k`.
pub open spec fn code3(b0: bool, b1: bool, b2: bool) -> u8 {
    (if b0 { 1u8 } else { 0u8 }) | (if b1 { 2u8 } else { 0u8 }) | (if b2 { 4u8 } else { 0u8 })
}

/// The branch code of key `x`.
pub open spec fn code(sv: StoresView, ps: Seq<Literal>, x: i64) -> u8 {
    code3(kbit(sv, ps, 0, x as int), kbit(sv, ps, 1, x as int), kbit(sv, ps, 2, x as int))
}

/// The bits of a branch code; a code is nonzero exactly when some bit is set.
pub proof fn lemma_code3(b0: bool, b1: bool, b2: bool)
    ensures
        (code3(b0, b1, b2) & 1u8 != 0u8) == b0,
        (code3(b0, b1, b2) & 2u8 != 0u8) == b1,
        (code3(b0, b1, b2) & 4u8 != 0u8) == b2,
        (code3(b0, b1, b2) != 0u8) == (b0 || b1 || b2),
{
    let x0: u8 = if b0 { 1u8 } else { 0u8 };
    let x1: u8 = if b1 { 2u8 } else { 0u8 };
    let x2: u8 = if b2 { 4u8 } else { 0u8 };
    assert((x0 == 0u8 || x0 == 1u8) && (x1 == 0u8 || x1 == 2u8) && (x2 == 0u8 || x2 == 4u8) ==> {
        &&& ((x0 | x1 | x2) & 1u8 != 0u8) == (x0 == 1u8)
        &&& ((x0 | x1 | x2) & 2u8 != 0u8) == (x1 == 2u8)
        &&& ((x0 | x1 | x2) & 4u8 != 0u8) == (x2 == 4u8)
        &&& ((x0 | x1 | x2) != 0u8) == (x0 == 1u8 || x1 == 2u8 || x2 == 4u8)
    }) by (bit_vector);
}

/// A listed row's key satisfies branch `k` exactly when the row does (the part key is a primary key).
pub proof fn lemma_kbit_row(sv: StoresView, ps: Seq<Literal>, k: int, a: int)
    requires keys_unique(p_key(sv)), 0 <= a < n_p(sv),
    ensures kbit(sv, ps, k, p_key(sv)[a] as int) == pcond(sv, ps, k, a),
{
    if kbit(sv, ps, k, p_key(sv)[a] as int) {
        let b = choose|b: int| 0 <= b < n_p(sv) && #[trigger] p_key(sv)[b] as int == p_key(sv)[a] as int && pcond(sv, ps, k, b);
        if b != a {
            assert(p_key(sv)[b] == p_key(sv)[a]);
        }
    }
}

// ------------------------------------------------------------------------------------------------ the key lists

/// The part tasks' buckets (`2^lp` per task): each key with its (nonzero) branch code, in its partition's bucket,
/// and every key with a branch bit listed by some task in its partition's bucket.
pub open spec fn lists_ok(outs: Seq<PartOut>, lp: u64, sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& lp <= 6
    &&& forall|t: int| 0 <= t < outs.len() ==> (#[trigger] outs[t]).bk@.len() == nparts(lp)
        && outs[t].bc@.len() == nparts(lp)
    &&& forall|t: int, p: int| 0 <= t < outs.len() && 0 <= p < nparts(lp) ==>
        (#[trigger] outs[t].bk@[p])@.len() == outs[t].bc@[p]@.len()
    &&& forall|t: int, p: int, i: int| 0 <= t < outs.len() && 0 <= p < nparts(lp) && 0 <= i < outs[t].bk@[p]@.len() ==>
        outs[t].bc@[p]@[i] == code(sv, ps, #[trigger] outs[t].bk@[p]@[i]) && outs[t].bc@[p]@[i] != 0u8
        && hpart(lp, outs[t].bk@[p]@[i]) == p
    &&& forall|x: i64| #[trigger] qkey(sv, ps, x) ==>
        exists|t: int, i: int| 0 <= t < outs.len() && 0 <= i < outs[t].bk@[hpart(lp, x)]@.len()
            && #[trigger] outs[t].bk@[hpart(lp, x)]@[i] == x
    &&& forall|t: int| 0 <= t < outs.len() ==> prange_ok((#[trigger] outs[t]).bk@, outs[t].kl, outs[t].kh)
}

/// The task of the part pass whose words hold row `a`.
proof fn lemma_find_task(nw: int, nt: int, a: int, t: int) -> (u: int)
    requires 1 <= nt, 0 <= nw, 0 <= a < 64 * nw, 0 <= t < nt, a < 64 * split_at(nw, nt, t + 1),
    ensures 0 <= u <= t, 64 * split_at(nw, nt, u) <= a < 64 * split_at(nw, nt, u + 1),
    decreases t,
{
    lemma_split(nw, nt, t);
    if 64 * split_at(nw, nt, t) <= a {
        t
    } else {
        lemma_find_task(nw, nt, a, t - 1)
    }
}

/// The buckets of a complete part pass satisfy `lists_ok`.
pub proof fn lemma_lists(outs: Seq<PartOut>, nt: int, lp: u64, sv: StoresView, ps: Seq<Literal>)
    requires ptasks_ok(outs, nt, lp, sv, ps), model_ok(sv), lp <= 6,
    ensures lists_ok(outs, lp, sv, ps),
{
    let nw = nwords(n_p(sv) as int);
    assert forall|t: int| 0 <= t < outs.len() implies prange_ok((#[trigger] outs[t]).bk@, outs[t].kl, outs[t].kh) by {
        assert(pout_ok(outs[t], lp, sv, ps, split_at(nw, nt, t), split_at(nw, nt, t + 1)));
    }
    assert forall|t: int| 0 <= t < outs.len() implies (#[trigger] outs[t]).bk@.len() == nparts(lp)
        && outs[t].bc@.len() == nparts(lp) by {
        assert(pout_ok(outs[t], lp, sv, ps, split_at(nw, nt, t), split_at(nw, nt, t + 1)));
        reveal(plist_ok);
    }
    assert forall|t: int, p: int| 0 <= t < outs.len() && 0 <= p < nparts(lp) implies
        (#[trigger] outs[t].bk@[p])@.len() == outs[t].bc@[p]@.len() by {
        assert(pout_ok(outs[t], lp, sv, ps, split_at(nw, nt, t), split_at(nw, nt, t + 1)));
        reveal(plist_ok);
        assert(outs[t].bk@[p]@.len() == outs[t].bc@[p]@.len());
    }
    assert forall|t: int, p: int, i: int| 0 <= t < outs.len() && 0 <= p < nparts(lp) && 0 <= i < outs[t].bk@[p]@.len() implies
        outs[t].bc@[p]@[i] == code(sv, ps, #[trigger] outs[t].bk@[p]@[i]) && outs[t].bc@[p]@[i] != 0u8
        && hpart(lp, outs[t].bk@[p]@[i]) == p by {
        assert(pout_ok(outs[t], lp, sv, ps, split_at(nw, nt, t), split_at(nw, nt, t + 1)));
        reveal(plist_ok);
        assert(outs[t].bk@[p]@[i] == outs[t].bk@[p]@[i]);
    }
    assert forall|x: i64| #[trigger] qkey(sv, ps, x) implies
        exists|t: int, i: int| 0 <= t < outs.len() && 0 <= i < outs[t].bk@[hpart(lp, x)]@.len()
            && #[trigger] outs[t].bk@[hpart(lp, x)]@[i] == x by {
        let k = if kbit(sv, ps, 0, x as int) { 0int } else if kbit(sv, ps, 1, x as int) { 1int } else { 2int };
        let a = choose|a: int| 0 <= a < n_p(sv) && #[trigger] p_key(sv)[a] as int == x as int && pcond(sv, ps, k, a);
        assert((anyp(sv, ps))(a));
        lemma_split(nw, nt, nt - 1);
        assert(n_p(sv) <= 64 * nw);
        let t = lemma_find_task(nw, nt, a, nt - 1);
        assert(pout_ok(outs[t], lp, sv, ps, split_at(nw, nt, t), split_at(nw, nt, t + 1)));
        reveal(plist_ok);
        assert(p_key(sv)[a] == x);
        assert(blisted(outs[t].bk@, lp, x));
        let q = hpart(lp, x);
        let i = choose|i: int| 0 <= i < outs[t].bk@[q]@.len() && #[trigger] outs[t].bk@[q]@[i] == x;
        assert(outs[t].bk@[hpart(lp, x)]@[i] == x);
    }
}

/// No bucket holds a key: no key has a branch bit.
pub proof fn lemma_lists_empty(outs: Seq<PartOut>, lp: u64, sv: StoresView, ps: Seq<Literal>)
    requires
        lists_ok(outs, lp, sv, ps),
        forall|t: int, p: int| 0 <= t < outs.len() && 0 <= p < nparts(lp) ==> (#[trigger] outs[t].bk@[p])@.len() == 0,
    ensures forall|x: i64| !#[trigger] qkey(sv, ps, x),
{
    assert forall|x: i64| !#[trigger] qkey(sv, ps, x) by {
        if qkey(sv, ps, x) {
            lemma_split_word(lp, x);
            let (t, i) = choose|t: int, i: int| 0 <= t < outs.len() && 0 <= i < outs[t].bk@[hpart(lp, x)]@.len()
                && #[trigger] outs[t].bk@[hpart(lp, x)]@[i] == x;
            assert(outs[t].bk@[hpart(lp, x)]@.len() == 0);
        }
    }
}

/// The number of listed keys (saturating).
pub fn listed_count(outs: &Vec<PartOut>, Ghost(lp): Ghost<u64>, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (r: usize)
    requires lists_ok(outs@, lp, sv, ps),
    ensures r == 0 ==> forall|t: int, p: int| 0 <= t < outs@.len() && 0 <= p < nparts(lp) ==> (#[trigger] outs@[t].bk@[p])@.len() == 0,
{
    let mut t: usize = 0;
    let mut nk: usize = 0;
    while t < outs.len()
        invariant
            lists_ok(outs@, lp, sv, ps), t <= outs@.len(),
            nk == 0 ==> forall|u: int, p: int| 0 <= u < t && 0 <= p < nparts(lp) ==> (#[trigger] outs@[u].bk@[p])@.len() == 0,
        decreases outs@.len() - t,
    {
        let bk = &outs[t].bk;
        let ghost nk0 = nk;
        let mut p: usize = 0;
        while p < bk.len()
            invariant
                lists_ok(outs@, lp, sv, ps), t < outs@.len(), *bk == outs@[t as int].bk, bk@.len() == nparts(lp), p <= bk@.len(),
                nk0 == 0 ==> forall|u: int, q: int| 0 <= u < t && 0 <= q < nparts(lp) ==> (#[trigger] outs@[u].bk@[q])@.len() == 0,
                nk == 0 ==> nk0 == 0 && forall|q: int| 0 <= q < p ==> (#[trigger] outs@[t as int].bk@[q])@.len() == 0,
            decreases bk@.len() - p,
        {
            let n = bk[p].len();
            nk = if nk > usize::MAX - n { usize::MAX } else { nk + n };
            p = p + 1;
        }
        t = t + 1;
    }
    nk
}

// ------------------------------------------------------------------------------------------------ the map

/// The table of one partition (`small`), or for `2^31` keys or more (beyond any memory) its key list.
pub struct Sub {
    pub small: bool,
    pub slots: Vec<(i64, u8)>,
    pub n: usize,
    pub m: usize,
    pub mm: u64,
    pub sh: u64,
    pub cap: usize,
    pub keys: Vec<i64>,
    pub codes: Vec<u8>,
}

/// The table (or list) of partition `p`: every key of the partition with a branch bit, each with its key's code.
pub open spec fn sub_ok(s: Sub, lp: u64, p: int, sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& s.small ==> {
        &&& s.mm as int == s.m - 1 && 1 <= s.m <= 0x4000_0000 && s.sh < 64
        &&& s.n == s.slots@.len()
        &&& tags_wf(s.slots@, s.m as int, s.cap as int, thome(s.sh, s.mm))
        &&& forall|i: int| 0 <= i < s.slots@.len() && occ(s.slots@, i) ==> #[trigger] s.slots@[i].1 == code(sv, ps, s.slots@[i].0)
        &&& forall|x: i64| #[trigger] qkey(sv, ps, x) && hpart(lp, x) == p ==> tags_key(s.slots@, x)
    }
    &&& !s.small ==> {
        &&& s.keys@.len() == s.codes@.len()
        &&& forall|j: int| 0 <= j < s.keys@.len() ==> #[trigger] s.codes@[j] == code(sv, ps, s.keys@[j])
        &&& forall|x: i64| #[trigger] qkey(sv, ps, x) && hpart(lp, x) == p ==>
            exists|j: int| 0 <= j < s.keys@.len() && #[trigger] s.keys@[j] == x
    }
}

/// The code of `key` from a key list (0 when it is not listed), by a linear search.
pub fn list_get(keys: &Vec<i64>, codes: &Vec<u8>, key: i64, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (tag: u8)
    requires
        keys@.len() == codes@.len(),
        forall|j: int| 0 <= j < keys@.len() ==> #[trigger] codes@[j] == code(sv, ps, keys@[j]),
    ensures
        tag == code(sv, ps, key) || (tag == 0u8 && forall|j: int| 0 <= j < keys@.len() ==> #[trigger] keys@[j] != key),
    no_unwind
{
    let n = keys.len();
    let mut i: usize = 0;
    while i < n
        invariant
            n == keys@.len(), keys@.len() == codes@.len(), i <= n,
            forall|j: int| 0 <= j < keys@.len() ==> #[trigger] codes@[j] == code(sv, ps, keys@[j]),
            forall|j: int| 0 <= j < i ==> #[trigger] keys@[j] != key,
        decreases n - i,
    {
        if keys[i] == key {
            return codes[i];
        }
        i = i + 1;
    }
    0
}

/// What a build task makes for partition `p`: its filter segment and its table.
pub struct BuildOut {
    pub seg: Vec<u64>,
    pub sub: Sub,
}

/// The segment of partition `p` holds the filter bits of every key of the partition with a branch bit.
pub open spec fn seg_ok(seg: Seq<u64>, lp: u64, p: int, sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& seg.len() == seg_len(lp)
    &&& forall|x: i64| #[trigger] qkey(sv, ps, x) && hpart(lp, x) == p ==> seghit(seg, lp, x)
}

/// The key map. Hashed (`!dense`): the filter, and per partition its build output (`parts[p].sub` is its table).
/// Dense: the keys `dmin ..= dmax` in chunks of `2^dsh` keys (`dch`), each with a bit and a code byte per key.
/// `code_first`: the tables are small enough to stay in the caches (always for the dense map), so the scan looks up
/// a candidate's code before reading its row.
pub struct KeyMap {
    pub cb: Vec<u64>,
    pub lp: u64,
    pub c: u64,
    pub parts: Vec<BuildOut>,
    pub code_first: bool,
    pub dense: bool,
    pub dmin: i64,
    pub dmax: i64,
    pub dsh: u64,
    pub dmask: u64,
    pub dch: Vec<DenseOut>,
}

/// One chunk of the dense map: a code byte (`dc`) and a bit (`bm`) for each of `2^dsh` consecutive keys.
pub struct DenseOut {
    pub bm: Vec<u64>,
    pub dc: Vec<u8>,
}

/// Keys per chunk of the dense map.
pub open spec fn dl(dsh: u64) -> int { pow2(dsh as nat) as int }

/// The key of entry `i` of chunk `j`.
pub open spec fn dkey(dmin: i64, dsh: u64, j: int, i: int) -> int { dmin + j * dl(dsh) + i }

/// The entries of chunk `j`: each code is 0 or the code of its key (a key up to `dmax`); a nonzero code has its bit.
pub open spec fn chunk_ok(ch: DenseOut, dmin: i64, dmax: i64, dsh: u64, j: int, sv: StoresView, ps: Seq<Literal>)
    -> bool {
    &&& ch.dc@.len() == dl(dsh) && ch.bm@.len() * 64 == dl(dsh)
    &&& forall|i: int| 0 <= i < ch.dc@.len() ==> #[trigger] ch.dc@[i] == 0u8
        || (dkey(dmin, dsh, j, i) <= dmax && ch.dc@[i] == code(sv, ps, dkey(dmin, dsh, j, i) as i64))
}

/// Chunk `j` holds every key of its range with a branch bit: its code and its bit.
pub open spec fn chunk_full(ch: DenseOut, dmin: i64, dsh: u64, j: int, sv: StoresView, ps: Seq<Literal>) -> bool {
    forall|x: i64| #[trigger] qkey(sv, ps, x) && dmin <= x && (x - dmin) / dl(dsh) == j ==>
        ch.dc@[(x - dmin) % dl(dsh)] == code(sv, ps, x)
        && word_bit(ch.bm@, (x - dmin) % dl(dsh))
}

/// The shape of the dense map: chunk sizes, and a chunk for every key of `dmin ..= dmax`.
pub open spec fn dense_shape(km: KeyMap) -> bool {
    &&& km.dmin <= km.dmax && km.dmax - km.dmin < 0x800_0000
    &&& 6 <= km.dsh <= 27 && km.dmask as int == dl(km.dsh) - 1
    &&& (km.dmax - km.dmin) / dl(km.dsh) < km.dch@.len()
    &&& forall|j: int| 0 <= j < km.dch@.len() ==> (#[trigger] km.dch@[j]).dc@.len() == dl(km.dsh)
        && km.dch@[j].bm@.len() * 64 == dl(km.dsh)
}

/// The dense map holds every key with a branch bit.
pub open spec fn dense_ok(km: KeyMap, sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& dense_shape(km)
    &&& forall|x: i64| #[trigger] qkey(sv, ps, x) ==> km.dmin <= x <= km.dmax
    &&& forall|j: int| 0 <= j < km.dch@.len() ==> chunk_ok(#[trigger] km.dch@[j], km.dmin, km.dmax, km.dsh, j, sv, ps)
        && chunk_full(km.dch@[j], km.dmin, km.dsh, j, sv, ps)
}

/// The dense map's bit of key `x` is set.
pub open spec fn dhit(km: KeyMap, x: i64) -> bool {
    &&& km.dmin <= x <= km.dmax
    &&& word_bit(km.dch@[(x - km.dmin) / dl(km.dsh)].bm@, (x - km.dmin) % dl(km.dsh))
}

/// What the scan's filter probe needs of the key map.
pub open spec fn probe_ok(km: KeyMap) -> bool {
    if km.dense { dense_shape(km) } else { km.cb@.len() == CB_WORDS }
}

/// Table slots (16 bytes each) up to which the tables count as cache-resident (4 MiB: a share of a core's L2 and
/// the L3 that the scan's streams leave free).
pub const CACHED_SLOTS: usize = 262_144;

/// The key map holds every key with a branch bit (`dense_ok`, or `hash_ok`).
pub open spec fn keymap_ok(km: KeyMap, sv: StoresView, ps: Seq<Literal>) -> bool {
    if km.dense { dense_ok(km, sv, ps) } else { hash_ok(km, sv, ps) }
}

/// The filter holds every key with a branch bit; partition `p`'s table holds every such key of the partition.
pub open spec fn hash_ok(km: KeyMap, sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& km.lp <= 6 && km.c == 16 - km.lp
    &&& km.cb@.len() == CB_WORDS
    &&& forall|x: i64| #[trigger] qkey(sv, ps, x) ==> hhit(km.cb@, x)
    &&& km.parts@.len() == nparts(km.lp)
    &&& forall|p: int| 0 <= p < km.parts@.len() ==> sub_ok(#[trigger] km.parts@[p].sub, km.lp, p, sv, ps)
}

/// The filter of the partitions' segments, in partition order.
pub fn assemble(parts: Vec<BuildOut>, lp: u64, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (km: KeyMap)
    requires
        lp <= 6, parts@.len() == nparts(lp),
        forall|p: int| 0 <= p < parts@.len() ==> seg_ok((#[trigger] parts@[p]).seg@, lp, p, sv, ps)
            && sub_ok(parts@[p].sub, lp, p, sv, ps),
    ensures keymap_ok(km, sv, ps),
{
    proof { lemma_seg(lp); }
    let ghost s = seg_len(lp);
    let np = parts.len();
    let sl = 65536usize / np;
    proof {
        assert(sl as int == s) by (nonlinear_arith) requires s * (np as int) == 65536int, sl as int == 65536int / (np as int), 1 <= np;
    }
    let mut cb: Vec<u64> = Vec::with_capacity(CB_WORDS);
    let mut p: usize = 0;
    while p < np
        invariant
            lp <= 6, np == parts@.len(), np == nparts(lp), sl == s, s == seg_len(lp), s * np == CB_WORDS, 1024 <= s,
            forall|q: int| 0 <= q < parts@.len() ==> seg_ok((#[trigger] parts@[q]).seg@, lp, q, sv, ps),
            p <= np, cb@.len() == p * s,
            forall|w: int| 0 <= w < cb@.len() ==> #[trigger] cb@[w] == parts@[w / s].seg@[w % s],
        decreases np - p,
    {
        let seg = &parts[p].seg;
        proof { assert(seg@.len() == s); }
        let ghost c0 = cb@;
        cb.extend_from_slice(seg.as_slice());
        proof {
            assert(cb@ == c0 + seg@);
            assert forall|w: int| 0 <= w < cb@.len() implies #[trigger] cb@[w] == parts@[w / s].seg@[w % s] by {
                if w < p * s {
                    assert(cb@[w] == c0[w]);
                } else {
                    let j = w - p * s;
                    assert(0 <= j < s);
                    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(w, s, p as int, j);
                    assert(cb@[w] == seg@[j]);
                }
            }
        }
        proof {
            assert((p + 1) * s == p * s + s) by (nonlinear_arith);
        }
        p = p + 1;
    }
    proof {
        assert(cb@.len() == CB_WORDS) by (nonlinear_arith) requires cb@.len() == np * s, s * np == CB_WORDS;
        assert forall|x: i64| #[trigger] qkey(sv, ps, x) implies hhit(cb@, x) by {
            lemma_hword(x);
            lemma_split_word(lp, x);
            let q = hpart(lp, x);
            let w = hword(x);
            assert(seg_ok(parts@[q].seg@, lp, q, sv, ps));
            assert(seghit(parts@[q].seg@, lp, x));
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(w, s, q, hlocal(lp, x));
            assert(cb@[w] == parts@[q].seg@[hlocal(lp, x)]);
        }
    }
    // the tables' slots, against the cache-resident bound
    let mut slots: usize = 0;
    let mut q: usize = 0;
    while q < np
        invariant np == parts@.len(), q <= np,
        decreases np - q,
    {
        let sub = &parts[q].sub;
        let n = if sub.small { sub.n } else { CACHED_SLOTS + 1 };
        slots = if slots > CACHED_SLOTS || n > CACHED_SLOTS { CACHED_SLOTS + 1 } else { slots + n };
        q = q + 1;
    }
    KeyMap { cb, lp, c: 16 - lp, parts, code_first: slots <= CACHED_SLOTS, dense: false, dmin: 0, dmax: 0, dsh: 0,
        dmask: 0, dch: Vec::new() }
}

// ------------------------------------------------------------------------------------------------ building blocks

/// Sets the two filter bits of key `x` in its segment `seg` (`c == 16 - lp`); every probe that held still does.
pub fn seg_add(seg: &mut Vec<u64>, x: i64, c: u64, Ghost(lp): Ghost<u64>)
    requires old(seg)@.len() == seg_len(lp), lp <= 6, c == 16 - lp,
    ensures
        final(seg)@.len() == seg_len(lp),
        seghit(final(seg)@, lp, x),
        forall|y: i64| #[trigger] seghit(old(seg)@, lp, y) ==> seghit(final(seg)@, lp, y),
{
    let ghost s0 = seg@;
    let h = hf_exec(x);
    let (_, j) = hsplit(h, c, Ghost(lp), Ghost(x));
    proof { lemma_hword(x); }
    let b1 = (h >> 32u64) & 63u64;
    let b2 = (h >> 38u64) & 63u64;
    seg.set(j, seg[j] | (1u64 << b1) | (1u64 << b2));
    proof {
        let w0 = s0[j as int];
        assert(seg@[j as int] == (w0 | (1u64 << b1)) | (1u64 << b2));
        assert forall|u: u64| u < 64 implies #[trigger] bit(seg@[j as int], u) == (u == b2 || u == b1 || bit(w0, u)) by {
            lemma_bit_or_set(w0 | (1u64 << b1), b2, u);
            lemma_bit_or_set(w0, b1, u);
        }
        assert forall|y: i64| #[trigger] seghit(s0, lp, y) implies seghit(seg@, lp, y) by {
            lemma_hword(y);
            lemma_split_word(lp, y);
            if hlocal(lp, y) == j as int {
                assert(bit(seg@[j as int], hb1(y)));
                assert(bit(seg@[j as int], hb2(y)));
            }
        }
    }
}

/// Adds key `x` with its branch code `tag` (nonzero) to a table; what it held before it still holds.
pub fn table_add(slots: &mut Vec<(i64, u8)>, x: i64, tag: u8, sh: u64, mm: u64,
    Ghost(m): Ghost<int>, Ghost(cap): Ghost<int>, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    requires
        tags_wf(old(slots)@, m, cap, thome(sh, mm)), mm as int == m - 1, 1 <= m <= 0x4000_0000, sh < 64,
        occ_count(old(slots)@, 0, old(slots)@.len() as int) < cap,
        tag != 0u8, tag == code(sv, ps, x),
        forall|i: int| 0 <= i < old(slots)@.len() && occ(old(slots)@, i) ==> #[trigger] old(slots)@[i].1 == code(sv, ps, old(slots)@[i].0),
    ensures
        tags_wf(final(slots)@, m, cap, thome(sh, mm)),
        occ_count(final(slots)@, 0, final(slots)@.len() as int) == occ_count(old(slots)@, 0, old(slots)@.len() as int) + 1,
        forall|i: int| 0 <= i < final(slots)@.len() && occ(final(slots)@, i) ==> #[trigger] final(slots)@[i].1 == code(sv, ps, final(slots)@[i].0),
        tags_key(final(slots)@, x),
        forall|y: i64| #[trigger] tags_key(old(slots)@, y) ==> tags_key(final(slots)@, y),
{
    let ghost s0 = slots@;
    let h = hx_exec(x);
    proof {
        lemma_thome(sh, mm);
        assert((h >> sh) & mm <= mm) by (bit_vector);
    }
    let hm = ((h >> sh) & mm) as usize;
    proof {
        assert(hm as int == (thome(sh, mm))(x));
    }
    tags_put(slots, x, tag, hm, Ghost(m), Ghost(cap), Ghost(thome(sh, mm)));
    proof {
        let s1 = slots@;
        assert forall|i: int| 0 <= i < s1.len() && occ(s1, i) implies #[trigger] s1[i].1 == code(sv, ps, s1[i].0) by {
            if s1[i] != (x, tag) {
                assert(occ(s0, i) && s1[i] == s0[i]);
            }
        }
        let pi = choose|pi: int| 0 <= pi < s1.len() && occ(s1, pi) && #[trigger] s1[pi] == (x, tag);
        assert(s1[pi].0 == x);
        assert forall|y: i64| #[trigger] tags_key(s0, y) implies tags_key(s1, y) by {
            let q = choose|q: int| 0 <= q < s0.len() && occ(s0, q) && #[trigger] s0[q].0 == y;
            assert(s1[q] == s0[q]);
        }
    }
}

/// An empty home slot: no slot holds the key (every occupied slot is reached from its key's home through occupied
/// slots).
pub proof fn lemma_empty_home(slots: Seq<(i64, u8)>, m: int, cap: int, home: spec_fn(i64) -> int, key: i64)
    requires tags_wf(slots, m, cap, home), !occ(slots, home(key)),
    ensures !tags_key(slots, key),
{
    if tags_key(slots, key) {
        let i = choose|i: int| 0 <= i < slots.len() && occ(slots, i) && #[trigger] slots[i].0 == key;
        assert(home(slots[i].0) <= i);
        if home(key) < i {
            assert(occ(slots, i) && occ(slots, home(key)));
        }
    }
}

/// The tag in the home slot of `key` (1 for a partition kept as a list): 0 only when no part row with key `key`
/// satisfies a branch. One read of the table, without a branch on its value, so that a loop over many keys has
/// their table reads in flight together.
#[inline(always)]
pub fn home_tag(km: &KeyMap, key: i64, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (t: u8)
    requires keymap_ok(*km, sv, ps),
    ensures t == 0u8 ==> !qkey(sv, ps, key),
    no_unwind
{
    if km.dense {
        return dense_code(km, key, Ghost(sv), Ghost(ps));
    }
    let (p, _) = hsplit(hf_exec(key), km.c, Ghost(km.lp), Ghost(key));
    let s = &km.parts[p].sub;
    proof {
        assert(sub_ok(km.parts@[p as int].sub, km.lp, p as int, sv, ps));
        lemma_thome(s.sh, s.mm);
    }
    if !s.small {
        return 1;
    }
    let h = hx_exec(key);
    let sh = s.sh;
    let mm = s.mm;
    proof {
        assert((h >> sh) & mm <= mm) by (bit_vector);
    }
    let hm = ((h >> sh) & mm) as usize;
    proof {
        assert(hm as int == (thome(sh, mm))(key));
        if s.slots[hm as int].1 == 0u8 {
            lemma_empty_home(s.slots@, s.m as int, s.cap as int, thome(sh, mm), key);
        }
    }
    s.slots[hm].1
}

/// The branch code of `key` (0 for a key without a qualifying part), from its partition's table.
#[inline(always)]
pub fn key_code(km: &KeyMap, key: i64, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (tag: u8)
    requires keymap_ok(*km, sv, ps),
    ensures
        tag != 0u8 ==> tag == code(sv, ps, key),
        tag == 0u8 ==> !qkey(sv, ps, key),
    no_unwind
{
    if km.dense {
        return dense_code(km, key, Ghost(sv), Ghost(ps));
    }
    let (p, _) = hsplit(hf_exec(key), km.c, Ghost(km.lp), Ghost(key));
    let h = hx_exec(key);
    let s = &km.parts[p].sub;
    proof {
        assert(sub_ok(km.parts@[p as int].sub, km.lp, p as int, sv, ps));
        lemma_thome(s.sh, s.mm);
    }
    if !s.small {
        let tag = list_get(&s.keys, &s.codes, key, Ghost(sv), Ghost(ps));
        proof {
            if tag == 0u8 && qkey(sv, ps, key) {
                let j = choose|j: int| 0 <= j < s.keys@.len() && #[trigger] s.keys@[j] == key;
            }
            lemma_code3(kbit(sv, ps, 0, key as int), kbit(sv, ps, 1, key as int), kbit(sv, ps, 2, key as int));
        }
        return tag;
    }
    let sh = s.sh;
    let mm = s.mm;
    proof {
        assert((h >> sh) & mm <= mm) by (bit_vector);
    }
    let hm = ((h >> sh) & mm) as usize;
    proof { assert(hm as int == (thome(sh, mm))(key)); }
    let tag = tags_get(&s.slots, s.n, key, hm, Ghost(s.m as int), Ghost(s.cap as int), Ghost(thome(sh, mm)));
    proof {
        if tag != 0u8 {
            let i = choose|i: int| 0 <= i < s.slots@.len() && occ(s.slots@, i) && #[trigger] s.slots@[i] == (key, tag);
            assert(s.slots@[i].1 == code(sv, ps, s.slots@[i].0));
        }
    }
    tag
}

// ------------------------------------------------------------------------------------------------ the dense map

/// The chunk and the entry of key offset `off`: `off / 2^dsh` and `off % 2^dsh`.
pub proof fn lemma_dsplit(off: u64, dsh: u64, dmask: u64)
    requires dsh < 64, dmask as int == dl(dsh) - 1,
    ensures
        (off >> dsh) as int == off as int / dl(dsh),
        (off & dmask) as int == off as int % dl(dsh),
        dl(dsh) > 0,
{
    lemma_u64_shr_is_div(off, dsh);
    lemma_u64_low_bits_mask_is_mod(off, dsh as nat);
    vstd::arithmetic::power2::lemma_pow2_pos(dsh as nat);
    lemma_u64_pow2_no_overflow(dsh as nat);
    assert(low_bits_mask(dsh as nat) as u64 == dmask);
}

/// A shift right or a mask does not grow a word.
pub proof fn lemma_shr_and_le(a: u64, b: u64, m: u64)
    ensures a >> b <= a, a & m <= a,
{
    assert(a >> b <= a) by (bit_vector);
    assert(a & m <= a) by (bit_vector);
}

/// The word and the bit of entry `e`: `e / 64` and `e % 64`.
pub proof fn lemma_wsplit(e: u64)
    ensures (e >> 6u64) as int == e as int / 64, (e & 63u64) as int == e as int % 64,
{
    assert(e >> 6u64 == e / 64) by (bit_vector);
    assert(e & 63u64 == e % 64) by (bit_vector);
}

/// The dense map's code of `key` (0 outside `dmin ..= dmax`).
#[inline(always)]
pub fn dense_code(km: &KeyMap, key: i64, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (tag: u8)
    requires km.dense, dense_ok(*km, sv, ps),
    ensures
        tag != 0u8 ==> tag == code(sv, ps, key),
        tag == 0u8 ==> !qkey(sv, ps, key),
    no_unwind
{
    if key < km.dmin || key > km.dmax {
        return 0;
    }
    let off = (key - km.dmin) as u64;
    proof {
        lemma_dsplit(off, km.dsh, km.dmask);
        let l = dl(km.dsh) as int;
        vstd::arithmetic::div_mod::lemma_div_is_ordered(off as int, km.dmax - km.dmin, l);
        vstd::arithmetic::div_mod::lemma_mod_pos_bound(off as int, l);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(off as int, l);
        vstd::arithmetic::div_mod::lemma_div_pos_is_pos(off as int, l);
        lemma_shr_and_le(off, km.dsh, km.dmask);
    }
    let j = (off >> km.dsh) as usize;
    let e = (off & km.dmask) as usize;
    let ch = &km.dch[j];
    proof { assert(chunk_ok(*ch, km.dmin, km.dmax, km.dsh, j as int, sv, ps)); }
    let t = ch.dc[e];
    proof {
        let l = dl(km.dsh) as int;
        assert(dkey(km.dmin, km.dsh, j as int, e as int) == key) by (nonlinear_arith)
            requires off as int == key - km.dmin, j as int == off as int / l, e as int == off as int % l,
                off as int == l * (off as int / l) + off as int % l,
                dkey(km.dmin, km.dsh, j as int, e as int) == km.dmin + j * l + e;
        if qkey(sv, ps, key) {
            assert(chunk_full(*ch, km.dmin, km.dsh, j as int, sv, ps));
            lemma_code3(kbit(sv, ps, 0, key as int), kbit(sv, ps, 1, key as int), kbit(sv, ps, 2, key as int));
        }
    }
    t
}

/// 1 when the dense map's bit of `key` is set (branch-free; a key outside `dmin ..= dmax` reads entry 0).
#[inline(always)]
pub fn dense_bit(km: &KeyMap, key: i64) -> (b: u64)
    requires km.dense, dense_shape(*km),
    ensures b == (if dhit(*km, key) { 1u64 } else { 0u64 }),
    no_unwind
{
    let inr = key >= km.dmin && key <= km.dmax;
    let off: u64 = if inr { (key - km.dmin) as u64 } else { 0 };
    proof {
        lemma_shr_and_le(off, km.dsh, km.dmask);
    }
    let j = (off >> km.dsh) as usize;
    let e = off & km.dmask;
    proof {
        lemma_dsplit(off, km.dsh, km.dmask);
        let l = dl(km.dsh) as int;
        vstd::arithmetic::div_mod::lemma_div_pos_is_pos(off as int, l);
        vstd::arithmetic::div_mod::lemma_div_is_ordered(off as int, km.dmax - km.dmin, l);
        vstd::arithmetic::div_mod::lemma_mod_pos_bound(off as int, l);
        lemma_wsplit(e);
        assert(l >= 64) by {
            vstd::arithmetic::power2::lemma_pow2_adds(6, (km.dsh - 6) as nat);
            vstd::arithmetic::power2::lemma_pow2_pos((km.dsh - 6) as nat);
            lemma2_to64();
        }
        assert(km.dch@[j as int].bm@.len() * 64 == l);
        vstd::arithmetic::div_mod::lemma_div_is_ordered(e as int, l - 1, 64);
        assert((l - 1) / 64 < km.dch@[j as int].bm@.len()) by (nonlinear_arith)
            requires km.dch@[j as int].bm@.len() * 64 == l, l >= 64;
    }
    let w = km.dch[j].bm[(e >> 6u64) as usize];
    let s = e & 63u64;
    let b = (w >> s) & 1u64;
    proof {
        assert(b == 0u64 || b == 1u64) by (bit_vector) requires b == (w >> s) & 1u64;
        if inr {
            let l = dl(km.dsh) as int;
            assert(off as int == key - km.dmin);
            assert(j as int == (key - km.dmin) / l);
            assert(e as int == (key - km.dmin) % l);
            assert(s as int == e as int % 64);
            assert(w == km.dch@[j as int].bm@[e as int / 64]);
            assert(word_bit(km.dch@[j as int].bm@, e as int) == bit(w, s));
            assert(bit(w, s) == (b == 1u64));
        }
    }
    if inr { b } else { 0 }
}

} // verus!
