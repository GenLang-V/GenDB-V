//! The filter of the window rows' part keys (lazy plan; `keymap::Filter`: a main filter of `mask + 1` bits, then a
//! pre-filter of 2^22 bits), built without a private copy of the filter per task:
//! 1. `EmitTask`s over chunk ranges cut at even shares of the window rows: the mix of each window row's part key,
//!    counting-sorted by bucket, once for the bucket of its main-filter word and once for the bucket of its
//!    pre-filter word (buckets of 2^qm words over the main filter, of 2^qp words over the pre-filter: about two per
//!    worker in each, since each region receives one mix of every row);
//! 2. `SetTask`s, one per bucket: the words of the bucket, set from that bucket's slice of every emit task;
//! 3. the words, bucket after bucket.
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::agent::tables::*;
use crate::agent::line::*;
use crate::agent::bounds::*;
use crate::agent::scan::*;
use crate::agent::plan::{balanced_cuts, cuts_ok, lemma_cuts_le, lemma_cut_find, lemma_chunk_mono, lemma_row_chunk,
    lemma_or_keeps, PRE_BITS};
use crate::agent::common::bits::*;
use crate::agent::common::tz::{tz64, tz_table_array, tz_table};
use vstd::arithmetic::power2::{pow2, lemma2_to64, lemma_pow2_pos, lemma_pow2_strictly_increases};
use vstd::bits::{lemma_u64_shr_is_div, lemma_u64_shl_is_mul};
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse, lemma_div_is_ordered, lemma_mod_pos_bound};
use crate::agent::common::keymap::{Filter, filter_wf, passes, hkey, mix_exec, fhas, fsub, fpos, psub, ppos, fmw, fwords,
    lemma_fwords, PRE_WORDS};

verus! {

/// The main-filter word and the pre-filter word of mix `h`, among the words of the filter.
pub open spec fn wm(h: u64, mask: u64) -> int { ((h & mask) >> 6u64) as int }
pub open spec fn wp(h: u64, mask: u64) -> int { fmw(mask) + ((h >> 48u64) & 0xffffu64) as int }

/// The bucket of word `w`.
pub open spec fn bk(w: int, q: u64) -> int { w / pow2q(q) }

/// `h` is in `v`.
pub open spec fn in_vec(v: Seq<u64>, h: u64) -> bool {
    exists|j: int| 0 <= j < v.len() && #[trigger] v[j] == h
}

/// The main-filter bits and the pre-filter bits of mix `h` in word `x`.
pub open spec fn mbits(x: u64, h: u64) -> bool { bit(x, h & 63u64) && bit(x, (h >> 30u64) & 63u64) }
pub open spec fn pbits(x: u64, h: u64) -> bool {
    bit(x, (h >> 42u64) & 63u64) && bit(x, (h >> 36u64) & 63u64) && bit(x, (h >> 24u64) & 63u64)
}

/// The words `lo..` held in `out` have the bits of mix `h` whose word lies in `lo..hi`.
pub open spec fn set_ok(out: Seq<u64>, lo: int, hi: int, mask: u64, h: u64) -> bool {
    &&& (lo <= wm(h, mask) < hi ==> mbits(out[wm(h, mask) - lo], h))
    &&& (lo <= wp(h, mask) < hi ==> pbits(out[wp(h, mask) - lo], h))
}

/// The filter's shape: `mask + 1` main bits (at least 2^12, below 2^31), 2^22 pre-filter bits.
pub open spec fn shape_ok(mask: u64) -> bool {
    &&& 4095 <= mask < 0x8000_0000 && mask & 63 == 63
}

/// The sizes of a filter of this shape.
proof fn lemma_shape(mask: u64)
    requires shape_ok(mask),
    ensures
        64 <= fmw(mask) <= 0x200_0000, 64 * fmw(mask) == mask + 1,
        fwords(mask, 0x3f_ffff) == fmw(mask) + PRE_WORDS, fwords(mask, 0x3f_ffff) <= 0x201_0000,
{
    assert(0x3f_ffffu64 < 0x40_0000 && 0x3f_ffffu64 & 63u64 == 63u64 && 0x3f_ffffu64 >> 6u64 == 0xffffu64) by (bit_vector);
    lemma_fwords(mask, 0x3f_ffff);
}

/// 2^q for q < 32.
proof fn lemma_pow2q(q: u64)
    requires q < 32,
    ensures 1 <= pow2q(q) <= 0x8000_0000, (1u64 << q) as int == pow2q(q),
{
    lemma_pow2_pos(q as nat);
    lemma2_to64();
    if q < 31 { lemma_pow2_strictly_increases(q as nat, 31); }
    lemma_u64_shl_is_mul(1, q);
}

/// Words that keep every set bit keep the bits of every mix.
proof fn lemma_set_keep(o0: Seq<u64>, o1: Seq<u64>, lo: int, hi: int, mask: u64, h: u64)
    requires
        o1.len() == o0.len(), hi - lo <= o0.len(),
        forall|j: int, u: u64| 0 <= j < o0.len() && u < 64 && #[trigger] bit(o0[j], u) ==> bit(o1[j], u),
        set_ok(o0, lo, hi, mask, h),
    ensures set_ok(o1, lo, hi, mask, h),
{
    assert(h & 63u64 < 64 && (h >> 30u64) & 63u64 < 64 && (h >> 42u64) & 63u64 < 64 && (h >> 36u64) & 63u64 < 64
        && (h >> 24u64) & 63u64 < 64) by (bit_vector);
    if lo <= wm(h, mask) < hi {
        let j = wm(h, mask) - lo;
        assert(bit(o0[j], h & 63u64));
        assert(bit(o0[j], (h >> 30u64) & 63u64));
    }
    if lo <= wp(h, mask) < hi {
        let j = wp(h, mask) - lo;
        assert(bit(o0[j], (h >> 42u64) & 63u64));
        assert(bit(o0[j], (h >> 36u64) & 63u64));
        assert(bit(o0[j], (h >> 24u64) & 63u64));
    }
}

/// The word positions of a mix: below the filter's words.
proof fn lemma_wpos(h: u64, mask: u64)
    requires shape_ok(mask),
    ensures
        0 <= wm(h, mask) < fmw(mask), fmw(mask) <= wp(h, mask) < fwords(mask, 0x3f_ffff),
        64 <= fmw(mask) <= 0x200_0000, fwords(mask, 0x3f_ffff) <= 0x201_0000,
{
    lemma_shape(mask);
    let x = (h & mask) >> 6u64;
    assert(x <= mask >> 6u64) by (bit_vector) requires x == (h & mask) >> 6u64;
    assert((h >> 48u64) & 0xffffu64 < 0x1_0000) by (bit_vector);
}

/// The word positions of a mix and their buckets (below `nb`).
proof fn lemma_words(h: u64, mask: u64, q: u64, nb: int)
    requires shape_ok(mask), q < 32, nb == bk(fwords(mask, 0x3f_ffff) - 1, q) + 1,
    ensures
        0 <= wm(h, mask) < fmw(mask), fmw(mask) <= wp(h, mask) < fwords(mask, 0x3f_ffff),
        64 <= fmw(mask) <= 0x200_0000, fwords(mask, 0x3f_ffff) <= 0x201_0000,
        0 <= bk(wm(h, mask), q) < nb, 0 <= bk(wp(h, mask), q) < nb,
{
    lemma_wpos(h, mask);
    lemma_pow2q(q);
    let top = fwords(mask, 0x3f_ffff) - 1;
    lemma_div_is_ordered(wm(h, mask), top, pow2q(q));
    lemma_div_is_ordered(wp(h, mask), top, pow2q(q));
    lemma_div_is_ordered(0, wm(h, mask), pow2q(q));
}

/// The bucket of a word by shifting.
proof fn lemma_bk_shr(x: u64, q: u64)
    requires q < 32,
    ensures (x >> q) as int == bk(x as int, q),
{
    lemma_u64_shr_is_div(x, q);
}

/// A word lies in its bucket's range.
proof fn lemma_bucket(w: int, q: u64)
    requires 0 <= w, q < 32,
    ensures bk(w, q) * pow2q(q) <= w < (bk(w, q) + 1) * pow2q(q), pow2q(q) >= 1, bk(w, q) >= 0,
{
    lemma_pow2q(q);
    let p = pow2q(q);
    lemma_fundamental_div_mod(w, p);
    lemma_mod_pos_bound(w, p);
    lemma_div_is_ordered(0, w, p);
    let d = w / p;
    assert(d * p <= w < (d + 1) * p) by (nonlinear_arith) requires w == p * d + w % p, 0 <= w % p < p;
}

pub open spec fn pow2q(q: u64) -> int { pow2(q as nat) as int }

/// The end of bucket `u`'s words.
pub open spec fn bhi(u: int, q: u64, nw: int) -> int { if (u + 1) * pow2q(q) < nw { (u + 1) * pow2q(q) } else { nw } }

/// A shift is a product.
proof fn lemma_shl(s: u64, q: u64)
    requires s <= 0x1_0000, q < 32,
    ensures (s << q) as int == s * pow2q(q), pow2q(q) >= 1, pow2q(q) <= 0x8000_0000, s * pow2q(q) <= 0x8000_0000_0000,
{
    lemma_pow2q(q);
    assert(s * pow2q(q) <= 0x1_0000 * 0x8000_0000) by (nonlinear_arith) requires s <= 0x1_0000, pow2q(q) <= 0x8000_0000, pow2q(q) >= 1;
    lemma_u64_shl_is_mul(s, q);
}

/// A word between the bounds of bucket `u` lies in bucket `u`.
proof fn lemma_in_bucket(i: int, u: int, q: u64)
    requires 0 <= u, q < 32, u * pow2q(q) <= i < (u + 1) * pow2q(q),
    ensures bk(i, q) == u,
{
    lemma_pow2q(q);
    let p = pow2q(q);
    assert((u + 1) * p == u * p + p) by (nonlinear_arith);
    assert(i == p * u + (i - u * p)) by (nonlinear_arith);
    lemma_fundamental_div_mod_converse(i, p, u, i - u * p);
}

/// The filter bits of key `k` set in `words` make it pass.
proof fn lemma_fhas_of(words: Seq<u64>, mask: u64, k: i64)
    requires
        shape_ok(mask), words.len() == fwords(mask, 0x3f_ffff),
        mbits(words[wm(hkey(k), mask)], hkey(k)), pbits(words[wp(hkey(k), mask)], hkey(k)),
    ensures fhas(words, mask, 0x3f_ffff, k),
{
    let h = hkey(k);
    lemma_wpos(h, mask);
    let i = h & mask;
    assert(i / 64 == (h & mask) >> 6u64 && i % 64 == h & 63u64) by (bit_vector)
        requires i == h & mask, mask & 63 == 63;
    assert(fpos(k, mask) == i as int);
    assert(fsub(k) == (h >> 30u64) & 63u64);
    let x = (h >> 42u64) & 0x3f_ffffu64;
    assert(x / 64 == (h >> 48u64) & 0xffffu64 && x % 64 == (h >> 42u64) & 63u64) by (bit_vector)
        requires x == (h >> 42u64) & 0x3f_ffffu64;
    assert(ppos(k, 0x3f_ffff) == x as int);
}

// ------------------------------------------------------------------------------------------------ buckets

/// The buckets of 2^q words over `n` words.
pub open spec fn nbk(n: int, q: u64) -> int { bk(n - 1, q) + 1 }

/// The bucket layout: `nbk(fmw(mask), qm)` buckets of 2^qm words over the main filter, then `nbk(PRE_WORDS, qp)`
/// buckets of 2^qp words over the pre-filter.
pub open spec fn nbm(mask: u64, qm: u64) -> int { nbk(fmw(mask), qm) }
pub open spec fn nbt(mask: u64, qm: u64, qp: u64) -> int { nbm(mask, qm) + nbk(PRE_WORDS as int, qp) }

/// The bucket of the main word and of the pre-filter word of mix `h`.
pub open spec fn bm(h: u64, mask: u64, qm: u64) -> int { bk(wm(h, mask), qm) }
pub open spec fn bp(h: u64, mask: u64, qm: u64, qp: u64) -> int { nbm(mask, qm) + bk(wp(h, mask) - fmw(mask), qp) }

/// The words of bucket `s`: `blo..bhi2`.
pub open spec fn blo(s: int, mask: u64, qm: u64, qp: u64) -> int {
    if s < nbm(mask, qm) { s * pow2q(qm) } else { fmw(mask) + (s - nbm(mask, qm)) * pow2q(qp) }
}
pub open spec fn bhi2(s: int, mask: u64, qm: u64, qp: u64) -> int {
    if s < nbm(mask, qm) { bhi(s, qm, fmw(mask)) } else { fmw(mask) + bhi(s - nbm(mask, qm), qp, PRE_WORDS as int) }
}

/// The bucket of word `i`.
pub open spec fn wb(i: int, mask: u64, qm: u64, qp: u64) -> int {
    if i < fmw(mask) { bk(i, qm) } else { nbm(mask, qm) + bk(i - fmw(mask), qp) }
}

pub open spec fn layout_ok(mask: u64, qm: u64, qp: u64) -> bool {
    &&& shape_ok(mask) && qm < 32 && qp < 32
    &&& nbt(mask, qm, qp) <= 0x2_0000
}

/// The buckets of `n` words: bucket `u < nbk` lies inside `0..n` and holds the words `u * 2^q..bhi`.
proof fn lemma_nbk(n: int, q: u64, u: int)
    requires 1 <= n <= 0x1_0000_0000, q < 32, 0 <= u < nbk(n, q),
    ensures
        u * pow2q(q) < n, u * pow2q(q) < bhi(u, q, n) <= n, bhi(u, q, n) <= (u + 1) * pow2q(q),
        1 <= nbk(n, q) <= n,
{
    lemma_bucket(n - 1, q);
    lemma_div_is_ordered(n - 1, n - 1, pow2q(q));
    assert(u * pow2q(q) <= bk(n - 1, q) * pow2q(q)) by (nonlinear_arith) requires u <= bk(n - 1, q), pow2q(q) >= 1;
    assert((u + 1) * pow2q(q) == u * pow2q(q) + pow2q(q)) by (nonlinear_arith);
    assert(bk(n - 1, q) <= n - 1) by {
        assert(bk(n - 1, q) * pow2q(q) >= bk(n - 1, q)) by (nonlinear_arith) requires bk(n - 1, q) >= 0, pow2q(q) >= 1;
    }
}

/// The buckets of a mix's two words, and the words in their buckets' ranges.
proof fn lemma_mix_buckets(h: u64, mask: u64, qm: u64, qp: u64)
    requires layout_ok(mask, qm, qp),
    ensures
        0 <= bm(h, mask, qm) < nbm(mask, qm), nbm(mask, qm) <= bp(h, mask, qm, qp) < nbt(mask, qm, qp),
        blo(bm(h, mask, qm), mask, qm, qp) <= wm(h, mask) < bhi2(bm(h, mask, qm), mask, qm, qp),
        blo(bp(h, mask, qm, qp), mask, qm, qp) <= wp(h, mask) < bhi2(bp(h, mask, qm, qp), mask, qm, qp),
        0 <= wm(h, mask) < fmw(mask), fmw(mask) <= wp(h, mask) < fwords(mask, 0x3f_ffff),
{
    lemma_wpos(h, mask);
    lemma_shape(mask);
    lemma_pow2q(qm);
    lemma_pow2q(qp);
    let nm = fmw(mask);
    let a = wm(h, mask);
    let b = wp(h, mask) - nm;
    lemma_div_is_ordered(a, nm - 1, pow2q(qm));
    lemma_div_is_ordered(0, a, pow2q(qm));
    lemma_div_is_ordered(b, PRE_WORDS as int - 1, pow2q(qp));
    lemma_div_is_ordered(0, b, pow2q(qp));
    lemma_bucket(a, qm);
    lemma_bucket(b, qp);
    lemma_nbk(nm, qm, bk(a, qm));
    lemma_nbk(PRE_WORDS as int, qp, bk(b, qp));
}

/// The bucket of a word lies in the layout, and the word in its bucket's range.
proof fn lemma_word_bucket(i: int, mask: u64, qm: u64, qp: u64)
    requires layout_ok(mask, qm, qp), 0 <= i < fwords(mask, 0x3f_ffff),
    ensures
        0 <= wb(i, mask, qm, qp) < nbt(mask, qm, qp),
        blo(wb(i, mask, qm, qp), mask, qm, qp) <= i < bhi2(wb(i, mask, qm, qp), mask, qm, qp),
{
    lemma_shape(mask);
    lemma_pow2q(qm);
    lemma_pow2q(qp);
    let nm = fmw(mask);
    if i < nm {
        lemma_div_is_ordered(i, nm - 1, pow2q(qm));
        lemma_div_is_ordered(0, i, pow2q(qm));
        lemma_bucket(i, qm);
        lemma_nbk(nm, qm, bk(i, qm));
    } else {
        lemma_div_is_ordered(i - nm, PRE_WORDS as int - 1, pow2q(qp));
        lemma_div_is_ordered(0, i - nm, pow2q(qp));
        lemma_bucket(i - nm, qp);
        lemma_nbk(PRE_WORDS as int, qp, bk(i - nm, qp));
    }
}

/// The ranges of the buckets follow each other: bucket `s` ends where bucket `s + 1` starts; the last ends at the
/// filter's end.
proof fn lemma_bucket_ranges(s: int, mask: u64, qm: u64, qp: u64)
    requires layout_ok(mask, qm, qp), 0 <= s < nbt(mask, qm, qp),
    ensures
        0 <= blo(s, mask, qm, qp) < bhi2(s, mask, qm, qp) <= fwords(mask, 0x3f_ffff),
        s + 1 < nbt(mask, qm, qp) ==> bhi2(s, mask, qm, qp) == blo(s + 1, mask, qm, qp),
        s + 1 == nbt(mask, qm, qp) ==> bhi2(s, mask, qm, qp) == fwords(mask, 0x3f_ffff),
        forall|i: int| blo(s, mask, qm, qp) <= i < bhi2(s, mask, qm, qp) ==> #[trigger] wb(i, mask, qm, qp) == s,
{
    lemma_shape(mask);
    lemma_pow2q(qm);
    lemma_pow2q(qp);
    let nm = fmw(mask);
    let n1 = nbm(mask, qm);
    if s < n1 {
        lemma_nbk(nm, qm, s);
        if s + 1 < n1 {
            lemma_nbk(nm, qm, s + 1);
        } else {
            // the last main bucket ends at nm
            lemma_bucket(nm - 1, qm);
            assert((s + 1) * pow2q(qm) == s * pow2q(qm) + pow2q(qm)) by (nonlinear_arith);
            assert(s == bk(nm - 1, qm));
            assert(bhi(s, qm, nm) == nm);
            assert(blo(s + 1, mask, qm, qp) == nm) by {
                assert((s + 1 - n1) * pow2q(qp) == 0) by (nonlinear_arith) requires s + 1 == n1;
            }
        }
        assert forall|i: int| blo(s, mask, qm, qp) <= i < bhi2(s, mask, qm, qp) implies #[trigger] wb(i, mask, qm, qp) == s by {
            lemma_in_bucket(i, s, qm);
        }
    } else {
        let u = s - n1;
        lemma_nbk(PRE_WORDS as int, qp, u);
        if s + 1 < nbt(mask, qm, qp) {
            lemma_nbk(PRE_WORDS as int, qp, u + 1);
            assert((u + 1) * pow2q(qp) < PRE_WORDS as int);
            assert(bhi(u, qp, PRE_WORDS as int) == (u + 1) * pow2q(qp));
        } else {
            lemma_bucket(PRE_WORDS as int - 1, qp);
            assert(u == bk(PRE_WORDS as int - 1, qp));
            assert((u + 1) * pow2q(qp) == u * pow2q(qp) + pow2q(qp)) by (nonlinear_arith);
            assert(bhi(u, qp, PRE_WORDS as int) == PRE_WORDS as int);
        }
        assert forall|i: int| blo(s, mask, qm, qp) <= i < bhi2(s, mask, qm, qp) implies #[trigger] wb(i, mask, qm, qp) == s by {
            lemma_in_bucket(i - nm, u, qp);
        }
    }
}

// ------------------------------------------------------------------------------------------------ emit

/// `h` is in `d[a..b]`.
pub open spec fn in_slice(d: Seq<u64>, a: int, b: int, h: u64) -> bool {
    exists|j: int| a <= j < b && 0 <= j < d.len() && #[trigger] d[j] == h
}

/// Sorted bucket offsets: `nb + 1` of them, non-decreasing, the last at most `n`.
pub open spec fn offs_ok(offs: Seq<usize>, nb: int, n: int) -> bool {
    &&& offs.len() == nb + 1
    &&& forall|a: int, b: int| 0 <= a <= b <= nb ==> #[trigger] offs[a] <= #[trigger] offs[b]
    &&& offs[nb] <= n
}

/// The mix of key `k` is in the slices of its two buckets.
pub open spec fn emitted(d: Seq<u64>, offs: Seq<usize>, mask: u64, qm: u64, qp: u64, k: i64) -> bool {
    let h = hkey(k);
    &&& in_slice(d, offs[bm(h, mask, qm)] as int, offs[bm(h, mask, qm) + 1] as int, h)
    &&& in_slice(d, offs[bp(h, mask, qm, qp)] as int, offs[bp(h, mask, qm, qp) + 1] as int, h)
}

/// One emit task: the mixes of the window rows of the chunks `c_lo..c_hi`, sorted by bucket: the mixes, the bucket
/// offsets, and whether every mix found its place (the counts are exact, so it always does).
pub struct EmitTask {
    pub cols: ScanCols,
    pub chunks: Arc<Vec<Chunk>>,
    pub c_lo: usize,
    pub c_hi: usize,
    pub mask: u64,
    pub qm: u64,
    pub qp: u64,
    pub n1: usize,
    pub nb: usize,
    pub rows: usize,
    pub sv: Ghost<StoresView>,
    pub w: Ghost<Win>,
}

impl WorkerTask for EmitTask {
    type Output = (Vec<u64>, Vec<usize>, bool);

    open spec fn pre(&self) -> bool {
        &&& scan_cols_ok(self.cols, self.sv@)
        &&& chunks_ok((*self.chunks)@, self.sv@, self.w@, self.cols.nl as int)
        &&& self.c_lo <= self.c_hi <= (*self.chunks)@.len()
        &&& layout_ok(self.mask, self.qm, self.qp)
        &&& self.nb == nbt(self.mask, self.qm, self.qp)
        &&& self.n1 == nbm(self.mask, self.qm)
    }

    open spec fn post(&self, out: (Vec<u64>, Vec<usize>, bool)) -> bool {
        &&& offs_ok(out.1@, self.nb as int, out.0@.len() as int)
        &&& out.2 ==> forall|r: int| crow(self.c_lo as int, self.cols.nl as int) <= r < crow(self.c_hi as int, self.cols.nl as int)
                && in_win(self.sv@, self.w@, r) ==> emitted(out.0@, out.1@, self.mask, self.qm, self.qp, #[trigger] l_pkey(self.sv@)[r])
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.c_lo as u64, self.c_hi as u64)
    }

    fn run(self) -> (out: (Vec<u64>, Vec<usize>, bool)) {
        let EmitTask { cols, chunks, c_lo, c_hi, mask, qm, qp, n1, nb, rows, sv, w } = self;
        let ghost sv = sv@;
        let ghost w = w@;
        let ghost nl = cols.nl as int;
        // the mixes of the window rows
        let hv = emit_mixes(&cols, &chunks, c_lo, c_hi, rows, Ghost(sv), Ghost(w));
        // sorted by bucket
        let (d, offs, ok) = sort_mixes(&hv, mask, qm, qp, n1, nb);
        proof {
            if ok {
                assert forall|r: int| crow(c_lo as int, nl) <= r < crow(c_hi as int, nl) && in_win(sv, w, r)
                    implies emitted(d@, offs@, mask, qm, qp, #[trigger] l_pkey(sv)[r]) by {
                    let h = hkey(l_pkey(sv)[r]);
                    assert(in_vec(hv@, h));
                    let j = choose|j: int| 0 <= j < hv@.len() && #[trigger] hv@[j] == h;
                    assert(hv@[j] == h);
                }
            }
        }
        (d, offs, ok)
    }
}

/// The mixes of the part keys of the window rows of the chunks `c_lo..c_hi`.
fn emit_mixes(cols: &ScanCols, chunks: &Arc<Vec<Chunk>>, c_lo: usize, c_hi: usize, rows: usize,
    Ghost(sv): Ghost<StoresView>, Ghost(w): Ghost<Win>) -> (hv: Vec<u64>)
    requires
        scan_cols_ok(*cols, sv), chunks_ok((**chunks)@, sv, w, cols.nl as int), c_lo <= c_hi <= (**chunks)@.len(),
    ensures
        forall|r: int| crow(c_lo as int, cols.nl as int) <= r < crow(c_hi as int, cols.nl as int) && in_win(sv, w, r)
            ==> in_vec(hv@, hkey(#[trigger] l_pkey(sv)[r])),
{
    let ghost nl = cols.nl as int;
    let table = tz_table_array();
    let mut hv: Vec<u64> = Vec::with_capacity(rows);
    proof { lemma_chunk(c_lo as int, nl); }
    let mut j = c_lo;
    while j < c_hi
        invariant
            scan_cols_ok(*cols, sv), chunks_ok((**chunks)@, sv, w, nl), nl == cols.nl, table@ == tz_table(),
            c_lo <= j <= c_hi <= (**chunks)@.len(),
            forall|r: int| crow(c_lo as int, nl) <= r < crow(j as int, nl) && in_win(sv, w, r) ==>
                in_vec(hv@, hkey(#[trigger] l_pkey(sv)[r])),
        decreases c_hi - j,
    {
        proof { lemma_chunk(j as int, nl); lemma_chunk(c_lo as int, nl); }
        let lo = j * CHUNK;
        let hi = if cols.nl - lo > CHUNK { lo + CHUNK } else { cols.nl };
        if chunks[j].2 {
            let cm = &chunks[j].0;
            let nq = cm.len();
            let mut qq: usize = 0;
            while qq < nq
                invariant
                    scan_cols_ok(*cols, sv), masks_ok(cm@, sv, w, lo as int, hi as int), nq == cm@.len(),
                    lo as int == crow(j as int, nl), hi as int == crow(j + 1, nl), hi <= cols.nl, nl == cols.nl,
                    qq <= nq, table@ == tz_table(),
                    forall|r: int| crow(c_lo as int, nl) <= r < lo + 64 * qq && r < hi && in_win(sv, w, r) ==>
                        in_vec(hv@, hkey(#[trigger] l_pkey(sv)[r])),
                decreases nq - qq,
            {
                let mw = cm[qq];
                if mw != 0 {
                    // the set bits only (a loop over all 64 would hold the reorder window on the clear bits, so
                    // that the key loads of scattered rows could not overlap)
                    let mut m = mw;
                    let ghost mut q: int = 0;
                    while m != 0
                        invariant
                            scan_cols_ok(*cols, sv), masks_ok(cm@, sv, w, lo as int, hi as int), nq == cm@.len(),
                            qq < nq, mw == cm@[qq as int], hi <= cols.nl, 0 <= q <= 64, table@ == tz_table(),
                            forall|u: u64| u < 64 ==> #[trigger] bit(m, u) == (q <= u && bit(mw, u)),
                            forall|r: int| crow(c_lo as int, nl) <= r < lo + 64 * qq + q && r < hi && in_win(sv, w, r) ==>
                                in_vec(hv@, hkey(#[trigger] l_pkey(sv)[r])),
                        decreases 64 - q,
                    {
                        proof { lemma_first_bit(m); }
                        let t = tz64(m, &table) as u64;
                        let ghost m1 = m;
                        m = m & (m - 1);
                        proof {
                            assert(bit(m1, t));
                            assert(m1 - 1 == sub(m1, 1));
                            assert forall|u: u64| u < 64 implies #[trigger] bit(m, u) == (t + 1 <= u && bit(mw, u)) by {
                                lemma_clear_lowest(m1, t, u);
                            }
                            lemma_word_pos(qq as int, t as int);
                            assert(word_bit(cm@, 64 * qq + t) == bit(mw, t));
                        }
                        let r = lo + 64 * qq + t as usize;
                        proof { assert(r < hi); }
                        let h = mix_exec(cols.pkey[r] as u64);
                        let ghost h0 = hv@;
                        hv.push(h);
                        proof {
                            assert(hv@[h0.len() as int] == h);
                            assert forall|rr: int| crow(c_lo as int, nl) <= rr < lo + 64 * qq + t + 1 && rr < hi && in_win(sv, w, rr)
                                implies in_vec(hv@, hkey(#[trigger] l_pkey(sv)[rr])) by {
                                if rr < lo + 64 * qq + q {
                                    let jj = choose|jj: int| 0 <= jj < h0.len() && #[trigger] h0[jj] == hkey(l_pkey(sv)[rr]);
                                    assert(hv@[jj] == h0[jj]);
                                } else if rr < r {
                                    let uu = (rr - lo - 64 * qq) as u64;
                                    lemma_word_pos(qq as int, uu as int);
                                    assert(word_bit(cm@, 64 * qq + uu) == bit(mw, uu));
                                    assert(bit(m1, uu) == (q <= uu && bit(mw, uu)));
                                }
                            }
                            q = t + 1;
                        }
                    }
                    proof {
                        assert forall|rr: int| crow(c_lo as int, nl) <= rr < lo + 64 * qq + 64 && rr < hi && in_win(sv, w, rr)
                            implies in_vec(hv@, hkey(#[trigger] l_pkey(sv)[rr])) by {
                            if rr >= lo + 64 * qq + q {
                                let uu = (rr - lo - 64 * qq) as u64;
                                lemma_word_pos(qq as int, uu as int);
                                assert(word_bit(cm@, 64 * qq + uu) == bit(mw, uu));
                                lemma_bit_zero(uu);
                            }
                        }
                    }
                } else {
                    proof {
                        assert forall|r: int| lo + 64 * qq <= r < lo + 64 * qq + 64 && r < hi implies !in_win(sv, w, r) by {
                            let uu = r - lo - 64 * qq;
                            lemma_word_pos(qq as int, uu);
                            lemma_bit_zero(uu as u64);
                            assert(!word_bit(cm@, 64 * qq + uu));
                        }
                    }
                }
                qq = qq + 1;
            }
            proof {
                assert(64 * nq >= hi - lo);
            }
        } else {
            proof { assert(no_hit(sv, w, lo as int, hi as int)); }
        }
        j = j + 1;
    }
    hv
}

/// The bucket of the main word of mix `h`, by shifting.
#[inline(always)]
fn bm_exec(h: u64, mask: u64, qm: u64) -> (b: usize)
    requires layout_ok(mask, qm, 0) || (shape_ok(mask) && qm < 32),
    ensures b as int == bm(h, mask, qm),
{
    proof { lemma_wpos(h, mask); lemma_bk_shr((h & mask) >> 6u64, qm); }
    (((h & mask) >> 6u64) >> qm) as usize
}

/// The bucket of the pre-filter word of mix `h`, by shifting (`n1` main buckets).
#[inline(always)]
fn bp_exec(h: u64, mask: u64, qp: u64, n1: usize, Ghost(qm): Ghost<u64>) -> (b: usize)
    requires layout_ok(mask, qm, qp), n1 == nbm(mask, qm),
    ensures b as int == bp(h, mask, qm, qp),
{
    proof {
        lemma_mix_buckets(h, mask, qm, qp);
        lemma_bk_shr((h >> 48u64) & 0xffffu64, qp);
    }
    n1 + (((h >> 48u64) & 0xffffu64) >> qp) as usize
}

/// The mixes `hv` sorted by bucket (each mix once under its main word's bucket, once under its pre-filter word's):
/// a counting sort; `false` if a mix found no place (never: the counts are exact).
fn sort_mixes(hv: &Vec<u64>, mask: u64, qm: u64, qp: u64, n1: usize, nb: usize) -> (r: (Vec<u64>, Vec<usize>, bool))
    requires layout_ok(mask, qm, qp), nb == nbt(mask, qm, qp), n1 == nbm(mask, qm),
    ensures
        offs_ok(r.1@, nb as int, r.0@.len() as int),
        r.2 ==> forall|j: int| 0 <= j < hv@.len() ==>
            in_slice(r.0@, r.1@[bm(hv@[j], mask, qm)] as int, r.1@[bm(hv@[j], mask, qm) + 1] as int, #[trigger] hv@[j])
            && in_slice(r.0@, r.1@[bp(hv@[j], mask, qm, qp)] as int, r.1@[bp(hv@[j], mask, qm, qp) + 1] as int, hv@[j]),
{
    let n = hv.len();
    // the counts
    let mut cnt: Vec<usize> = vec![0usize; nb];
    let mut i: usize = 0;
    while i < n
        invariant i <= n, n == hv@.len(), cnt@.len() == nb, layout_ok(mask, qm, qp), nb == nbt(mask, qm, qp),
            n1 == nbm(mask, qm),
        decreases n - i,
    {
        let h = hv[i];
        proof { lemma_mix_buckets(h, mask, qm, qp); }
        let b1 = bm_exec(h, mask, qm);
        let b2 = bp_exec(h, mask, qp, n1, Ghost(qm));
        if cnt[b1] < 0x1000_0000 { cnt[b1] = cnt[b1] + 1; }
        if cnt[b2] < 0x1000_0000 { cnt[b2] = cnt[b2] + 1; }
        i = i + 1;
    }
    // the offsets
    let mut offs: Vec<usize> = Vec::with_capacity(nb + 1);
    offs.push(0);
    let mut acc: usize = 0;
    let mut b: usize = 0;
    while b < nb
        invariant
            b <= nb, cnt@.len() == nb, nb <= 0x2_0000, offs@.len() == b + 1, acc == offs@[b as int],
            acc <= 0x4000_0000,
            forall|x: int, y: int| 0 <= x <= y <= b ==> #[trigger] offs@[x] <= #[trigger] offs@[y],
        decreases nb - b,
    {
        // (a count beyond the cap leaves its mixes without place: the caller then passes every key)
        let c = if cnt[b] < 0x1000_0000 { cnt[b] } else { 0x1000_0000 };
        if c <= 0x4000_0000 - acc {
            acc = acc + c;
        }
        offs.push(acc);
        b = b + 1;
    }
    // the placement
    let mut d: Vec<u64> = vec![0u64; acc];
    let mut cur: Vec<usize> = Vec::with_capacity(nb);
    let mut b: usize = 0;
    while b < nb
        invariant b <= nb, cur@.len() == b, offs@.len() == nb + 1, forall|x: int| 0 <= x < b ==> #[trigger] cur@[x] == offs@[x],
        decreases nb - b,
    {
        cur.push(offs[b]);
        b = b + 1;
    }
    let mut ok = true;
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n, n == hv@.len(), layout_ok(mask, qm, qp), nb == nbt(mask, qm, qp), n1 == nbm(mask, qm),
            offs_ok(offs@, nb as int, d@.len() as int), d@.len() == acc, offs@[nb as int] == acc, cur@.len() == nb,
            forall|x: int| 0 <= x < nb ==> offs@[x] <= #[trigger] cur@[x] <= offs@[x + 1],
            ok ==> forall|j: int| 0 <= j < i ==>
                in_slice(d@, offs@[bm(hv@[j], mask, qm)] as int, cur@[bm(hv@[j], mask, qm)] as int, #[trigger] hv@[j])
                && in_slice(d@, offs@[bp(hv@[j], mask, qm, qp)] as int, cur@[bp(hv@[j], mask, qm, qp)] as int, hv@[j]),
        decreases n - i,
    {
        let h = hv[i];
        proof { lemma_mix_buckets(h, mask, qm, qp); }
        let b1 = bm_exec(h, mask, qm);
        let b2 = bp_exec(h, mask, qp, n1, Ghost(qm));
        let ghost d0 = d@;
        let ghost c0 = cur@;
        let p1 = cur[b1];
        if p1 < offs[b1 + 1] {
            d[p1] = h;
            cur[b1] = p1 + 1;
        } else {
            ok = false;
        }
        let ghost d1 = d@;
        let ghost c1 = cur@;
        let p2 = cur[b2];
        if p2 < offs[b2 + 1] {
            d[p2] = h;
            cur[b2] = p2 + 1;
        } else {
            ok = false;
        }
        proof {
            assert forall|x: int| 0 <= x < nb implies offs@[x] <= #[trigger] cur@[x] <= offs@[x + 1] by {
                if x != b1 { assert(c1[x] == c0[x]); }
                if x != b2 { assert(cur@[x] == c1[x]); }
            }
            if ok {
                // a placed mix stays: the writes went to slots past the placed ones of their bucket, and inside it
                assert forall|j: int| 0 <= j < i + 1 implies
                    in_slice(d@, offs@[bm(hv@[j], mask, qm)] as int, cur@[bm(hv@[j], mask, qm)] as int, #[trigger] hv@[j])
                    && in_slice(d@, offs@[bp(hv@[j], mask, qm, qp)] as int, cur@[bp(hv@[j], mask, qm, qp)] as int, hv@[j]) by {
                    let hj = hv@[j];
                    lemma_mix_buckets(hj, mask, qm, qp);
                    if j < i {
                        let x1 = bm(hj, mask, qm);
                        let x2 = bp(hj, mask, qm, qp);
                        let k1 = choose|k: int| offs@[x1] as int <= k < c0[x1] as int && 0 <= k < d0.len() && #[trigger] d0[k] == hj;
                        let k2 = choose|k: int| offs@[x2] as int <= k < c0[x2] as int && 0 <= k < d0.len() && #[trigger] d0[k] == hj;
                        lemma_slot_kept(offs@, c0, nb as int, x1, k1, b1 as int, p1 as int);
                        lemma_slot_kept(offs@, c1, nb as int, x1, k1, b2 as int, p2 as int);
                        lemma_slot_kept(offs@, c0, nb as int, x2, k2, b1 as int, p1 as int);
                        lemma_slot_kept(offs@, c1, nb as int, x2, k2, b2 as int, p2 as int);
                        assert(c1[x1] >= c0[x1] && cur@[x1] >= c1[x1]);
                        assert(c1[x2] >= c0[x2] && cur@[x2] >= c1[x2]);
                        assert(d@[k1] == hj);
                        assert(d@[k2] == hj);
                    } else {
                        assert(d1[p1 as int] == h);
                        if p2 != p1 { assert(d@[p1 as int] == h); }
                        assert(d@[p2 as int] == h);
                        assert(cur@[b1 as int] >= c1[b1 as int]);
                    }
                }
            }
        }
        i = i + 1;
    }
    proof {
        if ok {
            assert forall|j: int| 0 <= j < hv@.len() implies
                in_slice(d@, offs@[bm(hv@[j], mask, qm)] as int, offs@[bm(hv@[j], mask, qm) + 1] as int, #[trigger] hv@[j])
                && in_slice(d@, offs@[bp(hv@[j], mask, qm, qp)] as int, offs@[bp(hv@[j], mask, qm, qp) + 1] as int, hv@[j]) by {
                let hj = hv@[j];
                lemma_mix_buckets(hj, mask, qm, qp);
                let x1 = bm(hj, mask, qm);
                let x2 = bp(hj, mask, qm, qp);
                let k1 = choose|k: int| offs@[x1] as int <= k < cur@[x1] as int && 0 <= k < d@.len() && #[trigger] d@[k] == hj;
                let k2 = choose|k: int| offs@[x2] as int <= k < cur@[x2] as int && 0 <= k < d@.len() && #[trigger] d@[k] == hj;
                assert(d@[k1] == hj);
                assert(d@[k2] == hj);
            }
        }
    }
    (d, offs, ok)
}

/// A slot `k` placed in bucket `x` (below its cursor) is not the slot `p` written for bucket `b` (at or past its
/// cursor, inside its range).
proof fn lemma_slot_kept(offs: Seq<usize>, cur: Seq<usize>, nb: int, x: int, k: int, b: int, p: int)
    requires
        offs.len() == nb + 1, cur.len() == nb, 0 <= x < nb, 0 <= b < nb,
        forall|a: int, c: int| 0 <= a <= c <= nb ==> #[trigger] offs[a] <= #[trigger] offs[c],
        offs[x] <= k < cur[x], cur[b] <= p < offs[b + 1], cur[x] <= offs[x + 1], offs[b] <= cur[b],
    ensures k != p,
{
    if x < b {
        assert(offs[x + 1] <= offs[b]);
    } else if x > b {
        assert(offs[b + 1] <= offs[x]);
    }
}

// ------------------------------------------------------------------------------------------------ set

/// One set task: the words `w_lo..w_hi` (bucket `s`), from slice `s` of every emit task.
pub struct SetTask {
    pub hs: Arc<Vec<(Vec<u64>, Vec<usize>, bool)>>,
    pub s: usize,
    pub nb: usize,
    pub mask: u64,
    pub w_lo: usize,
    pub w_hi: usize,
}

pub open spec fn slice_of(e: (Vec<u64>, Vec<usize>, bool), s: int) -> Seq<u64> {
    e.0@.subrange(e.1@[s] as int, e.1@[s + 1] as int)
}

impl WorkerTask for SetTask {
    type Output = Vec<u64>;

    open spec fn pre(&self) -> bool {
        &&& self.w_lo <= self.w_hi
        &&& shape_ok(self.mask)
        &&& self.w_hi <= fwords(self.mask, 0x3f_ffff)
        &&& self.s < self.nb
        &&& forall|t: int| 0 <= t < (*self.hs)@.len() ==> offs_ok((#[trigger] (*self.hs)@[t]).1@, self.nb as int, (*self.hs)@[t].0@.len() as int)
    }

    open spec fn post(&self, out: Vec<u64>) -> bool {
        &&& out@.len() == self.w_hi - self.w_lo
        &&& forall|t: int, j: int| 0 <= t < (*self.hs)@.len() && (*self.hs)@[t].1@[self.s as int] <= j < (*self.hs)@[t].1@[self.s + 1] ==>
                set_ok(out@, self.w_lo as int, self.w_hi as int, self.mask, #[trigger] (*self.hs)@[t].0@[j])
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.w_lo as u64, self.w_hi as u64)
    }

    fn run(self) -> (out: Vec<u64>) {
        let SetTask { hs, s, nb, mask, w_lo, w_hi } = self;
        proof { lemma_shape(mask); }
        let nm = ((mask >> 6u64) + 1) as usize;
        let mut out: Vec<u64> = vec![0u64; w_hi - w_lo];
        let nt = hs.len();
        let mut t: usize = 0;
        while t < nt
            invariant
                nt == (*hs)@.len(), t <= nt, w_lo <= w_hi <= fwords(mask, 0x3f_ffff), shape_ok(mask), nm == fmw(mask),
                out@.len() == w_hi - w_lo, s < nb,
                forall|tt: int| 0 <= tt < nt ==> offs_ok((#[trigger] (*hs)@[tt]).1@, nb as int, (*hs)@[tt].0@.len() as int),
                forall|tt: int, j: int| 0 <= tt < t && (*hs)@[tt].1@[s as int] <= j < (*hs)@[tt].1@[s + 1] ==>
                    set_ok(out@, w_lo as int, w_hi as int, mask, #[trigger] (*hs)@[tt].0@[j]),
            decreases nt - t,
        {
            let ht = &hs[t];
            proof { assert(*ht == (*hs)@[t as int]); assert(offs_ok(ht.1@, nb as int, ht.0@.len() as int)); }
            let a = ht.1[s];
            let e = ht.1[s + 1];
            proof { assert(a <= e); }
            let mut j: usize = a;
            while j < e
                invariant
                    nt == (*hs)@.len(), t < nt, w_lo <= w_hi <= fwords(mask, 0x3f_ffff), shape_ok(mask), nm == fmw(mask),
                    out@.len() == w_hi - w_lo, s < nb, *ht == (*hs)@[t as int],
                    a == ht.1@[s as int], e == ht.1@[s + 1], a <= j <= e, e <= ht.0@.len(),
                    forall|tt: int| 0 <= tt < nt ==> offs_ok((#[trigger] (*hs)@[tt]).1@, nb as int, (*hs)@[tt].0@.len() as int),
                    forall|tt: int, jj: int| 0 <= tt < t && (*hs)@[tt].1@[s as int] <= jj < (*hs)@[tt].1@[s + 1] ==>
                        set_ok(out@, w_lo as int, w_hi as int, mask, #[trigger] (*hs)@[tt].0@[jj]),
                    forall|jj: int| a <= jj < j ==> set_ok(out@, w_lo as int, w_hi as int, mask, #[trigger] ht.0@[jj]),
                decreases e - j,
            {
                let h = ht.0[j];
                proof { lemma_wpos(h, mask); }
                let x = ((h & mask) >> 6u64) as usize;
                let y = nm + ((h >> 48u64) & 0xffffu64) as usize;
                proof { assert(x as int == wm(h, mask)); assert(y as int == wp(h, mask)); }
                let ghost o0 = out@;
                if w_lo <= x && x < w_hi {
                    let a1 = h & 63u64;
                    let b1 = (h >> 30u64) & 63u64;
                    proof { assert(a1 < 64 && b1 < 64) by (bit_vector) requires a1 == h & 63u64, b1 == (h >> 30u64) & 63u64; }
                    let bits = (1u64 << a1) | (1u64 << b1);
                    let old = out[x - w_lo];
                    out[x - w_lo] = old | bits;
                    proof {
                        lemma_or_keeps(o0, out@, (x - w_lo) as int, bits);
                        assert(((old | bits) >> a1) & 1u64 == 1u64 && ((old | bits) >> b1) & 1u64 == 1u64) by (bit_vector)
                            requires bits == (1u64 << a1) | (1u64 << b1), a1 < 64, b1 < 64;
                    }
                }
                let ghost o1 = out@;
                if w_lo <= y && y < w_hi {
                    let a2 = (h >> 42u64) & 63u64;
                    let b2 = (h >> 36u64) & 63u64;
                    let c2 = (h >> 24u64) & 63u64;
                    proof {
                        assert(a2 < 64 && b2 < 64 && c2 < 64) by (bit_vector)
                            requires a2 == (h >> 42u64) & 63u64, b2 == (h >> 36u64) & 63u64, c2 == (h >> 24u64) & 63u64;
                    }
                    let bits = (1u64 << a2) | (1u64 << b2) | (1u64 << c2);
                    let old = out[y - w_lo];
                    out[y - w_lo] = old | bits;
                    proof {
                        lemma_or_keeps(o1, out@, (y - w_lo) as int, bits);
                        assert(((old | bits) >> a2) & 1u64 == 1u64 && ((old | bits) >> b2) & 1u64 == 1u64
                            && ((old | bits) >> c2) & 1u64 == 1u64) by (bit_vector)
                            requires bits == (1u64 << a2) | (1u64 << b2) | (1u64 << c2), a2 < 64, b2 < 64, c2 < 64;
                    }
                }
                proof {
                    if w_lo <= x && x < w_hi {
                        assert(mbits(o1[x - w_lo], h));
                        assert(bit(o1[x - w_lo], h & 63u64) ==> bit(out@[x - w_lo], h & 63u64));
                        assert(bit(o1[x - w_lo], (h >> 30u64) & 63u64) ==> bit(out@[x - w_lo], (h >> 30u64) & 63u64));
                    }
                    assert(set_ok(out@, w_lo as int, w_hi as int, mask, h));
                    assert forall|tt: int, jj: int| 0 <= tt < t && (*hs)@[tt].1@[s as int] <= jj < (*hs)@[tt].1@[s + 1] implies
                        set_ok(out@, w_lo as int, w_hi as int, mask, #[trigger] (*hs)@[tt].0@[jj]) by {
                        let hh = (*hs)@[tt].0@[jj];
                        lemma_set_keep(o0, o1, w_lo as int, w_hi as int, mask, hh);
                        lemma_set_keep(o1, out@, w_lo as int, w_hi as int, mask, hh);
                    }
                    assert forall|jj: int| a <= jj < j + 1 implies set_ok(out@, w_lo as int, w_hi as int, mask, #[trigger] ht.0@[jj]) by {
                        if jj < j {
                            lemma_set_keep(o0, o1, w_lo as int, w_hi as int, mask, ht.0@[jj]);
                            lemma_set_keep(o1, out@, w_lo as int, w_hi as int, mask, ht.0@[jj]);
                        }
                    }
                }
                j = j + 1;
            }
            t = t + 1;
        }
        out
    }
}

// ------------------------------------------------------------------------------------------------ the filter

/// The filter of the window rows' part keys: about 32 main bits per window row (`total`, the mask pass's count; any
/// value is correct, it only sizes the filter), and the 2^22-bit pre-filter.
pub fn hit_filter(c: &ScanCols, chunks: &Arc<Vec<Chunk>>, hits: &Vec<u64>, total: u64,
    workers: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>, Ghost(w): Ghost<Win>) -> (f: Filter)
    requires
        scan_cols_ok(*c, sv), chunks_ok((**chunks)@, sv, w, c.nl as int), hits@.len() == (**chunks)@.len(),
        1 <= workers <= MAX_WORKERS,
    ensures
        filter_wf(f),
        forall|r: int| 0 <= r < n_l(sv) && in_win(sv, w, r) ==> passes(f, #[trigger] l_pkey(sv)[r]),
{
    let ghost nl = c.nl as int;
    let nch = chunks.len();
    // main bits: a power of two at least 16 per window row (two bits of a word per key; the pre-filter before it
    // keeps few keys), from 4096 to 2^31
    let mut mask: u64 = 4095;
    proof { assert(4095u64 & 4096u64 == 0u64 && 4095u64 & 63u64 == 63u64) by (bit_vector); }
    while mask < 0x7fff_ffff && (mask >> 4u64) < total
        invariant 4095 <= mask <= 0x7fff_ffff, mask & 63 == 63, mask & add(mask, 1) == 0,
        decreases 0x7fff_ffff - mask,
    {
        proof {
            assert(4095 <= mask && mask < 0x7fff_ffff && mask & 63 == 63 && mask & add(mask, 1) == 0 ==>
                mask <= 0x3fff_ffff && add(mul(mask, 2), 1) & 63 == 63
                && add(mul(mask, 2), 1) & add(add(mul(mask, 2), 1), 1) == 0) by (bit_vector);
        }
        mask = mask * 2 + 1;
    }
    let pmask: u64 = PRE_BITS - 1;
    proof {
        assert(pmask == 0x3f_ffff);
        assert(shape_ok(mask));
        lemma_shape(mask);
    }
    let nm = ((mask >> 6u64) + 1) as usize;
    let nw = nm + PRE_WORDS;
    // buckets: about two per worker over the main filter, two per worker over the pre-filter (each region gets a
    // mix of every window row), at least 64 words each
    let w2 = 2 * workers;
    let mut qm: u64 = 6;
    while qm < 25 && ((nm - 1) >> qm) >= w2
        invariant 6 <= qm <= 25, 64 <= nm <= 0x200_0000,
        decreases 25 - qm,
    {
        qm = qm + 1;
    }
    let mut qp: u64 = 6;
    while qp < 16 && ((PRE_WORDS - 1) >> qp) >= w2
        invariant 6 <= qp <= 16,
        decreases 16 - qp,
    {
        qp = qp + 1;
    }
    proof {
        let x = (nm - 1) as u64;
        assert(x < 0x200_0000 ==> (x >> 25u64) == 0) by (bit_vector);
        let y = (PRE_WORDS - 1) as u64;
        assert(y == 0xffff ==> (y >> 16u64) == 0) by (bit_vector);
        lemma_bk_shr(x, qm);
        lemma_bk_shr(y, qp);
        assert((x >> qm) < w2 as u64);
        assert((y >> qp) < w2 as u64);
    }
    let n1 = ((nm - 1) >> qm) + 1;
    let n2 = ((PRE_WORDS - 1) >> qp) + 1;
    let nb = n1 + n2;
    proof {
        assert(n1 <= 128 && n2 <= 128);
        assert(n1 as int == nbm(mask, qm));
        assert(nb as int == nbt(mask, qm, qp));
        assert(layout_ok(mask, qm, qp));
        lemma_nbk(nm as int, qm, 0);
    }
    // emit tasks over even shares of the window rows (each window row's key costs a cache miss when they are
    // scattered: one task per worker), at least 1024 rows each
    let by_rows = total / 1024;
    let nf: usize = if by_rows < 1 { 1 } else if by_rows < workers as u64 { by_rows as usize } else { workers };
    let rows_per: u64 = total / (nf as u64);
    let rows: usize = if rows_per < 0x1000_0000 { rows_per as usize + 16 } else { 16 };
    let cuts = balanced_cuts(hits, 1, nf);
    let mut tasks: Vec<EmitTask> = Vec::new();
    let mut t: usize = 0;
    while t < nf
        invariant
            scan_cols_ok(*c, sv), chunks_ok((**chunks)@, sv, w, nl), nl == c.nl, nch == (**chunks)@.len(),
            cuts_ok(cuts@, nf as int, hits@.len() as int), hits@.len() == nch, t <= nf,
            layout_ok(mask, qm, qp), nb == nbt(mask, qm, qp), n1 == nbm(mask, qm), tasks@.len() == t,
            forall|u: int| 0 <= u < t ==> (#[trigger] tasks@[u]).pre() && tasks@[u].sv@ == sv && tasks@[u].w@ == w
                && tasks@[u].cols == *c && tasks@[u].mask == mask && tasks@[u].qm == qm && tasks@[u].qp == qp
                && tasks@[u].nb == nb && tasks@[u].c_lo == cuts@[u] && tasks@[u].c_hi == cuts@[u + 1],
        decreases nf - t,
    {
        proof { assert(cuts@[t as int] <= cuts@[t + 1]); lemma_cuts_le(cuts@, nf as int, nch as int, t + 1); }
        tasks.push(EmitTask { cols: *c, chunks: chunks.clone(), c_lo: cuts[t], c_hi: cuts[t + 1], mask, qm, qp, n1, nb, rows,
            sv: Ghost(sv), w: Ghost(w) });
        t = t + 1;
    }
    let ghost tasks0 = tasks@;
    let hs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { proof { assert(false); } Vec::new() },
    };
    let ghost hs0 = hs@;
    proof {
        assert forall|u: int| 0 <= u < nf implies tasks0[u].post(#[trigger] hs0[u]) by {}
    }
    // a mix without its place (never: the counts are exact): every key passes
    let mut all_ok = true;
    let mut t: usize = 0;
    while t < nf
        invariant t <= nf, hs@ == hs0, hs0.len() == nf, all_ok ==> forall|u: int| 0 <= u < t ==> (#[trigger] hs0[u]).2,
        decreases nf - t,
    {
        all_ok = all_ok && hs[t].2;
        t = t + 1;
    }
    if !all_ok {
        return Filter { all: true, words: Vec::new(), mask: 0, pmask: 0 };
    }
    // one set task per bucket
    let hs = Arc::new(hs);
    let mut stasks: Vec<SetTask> = Vec::new();
    let mut s: usize = 0;
    proof {
        assert forall|u: int| 0 <= u < nf implies offs_ok((#[trigger] hs0[u]).1@, nb as int, hs0[u].0@.len() as int) by {
            assert(tasks0[u].post(hs0[u]));
        }
        lemma_pow2q(qm);
        lemma_pow2q(qp);
    }
    while s < nb
        invariant
            s <= nb, layout_ok(mask, qm, qp), nb == nbt(mask, qm, qp), n1 == nbm(mask, qm), nb == n1 + n2,
            n1 <= 128, n2 <= 128, n2 == nbk(PRE_WORDS as int, qp), 64 <= nm <= 0x200_0000,
            nm == fmw(mask), nw == fwords(mask, 0x3f_ffff), (*hs)@ == hs0, hs0.len() == nf,
            forall|u: int| 0 <= u < nf ==> offs_ok((#[trigger] hs0[u]).1@, nb as int, hs0[u].0@.len() as int),
            stasks@.len() == s,
            forall|u: int| 0 <= u < s ==> (#[trigger] stasks@[u]).pre() && (*stasks@[u].hs)@ == hs0 && stasks@[u].s == u
                && stasks@[u].nb == nb && stasks@[u].mask == mask
                && stasks@[u].w_lo == blo(u, mask, qm, qp) && stasks@[u].w_hi == bhi2(u, mask, qm, qp),
        decreases nb - s,
    {
        proof { lemma_bucket_ranges(s as int, mask, qm, qp); }
        let (lo, hi) = if s < n1 {
            proof { lemma_shl(s as u64, qm); lemma_shl((s + 1) as u64, qm); lemma_nbk(nm as int, qm, s as int); }
            let a = (s as u64) << qm;
            let b = ((s + 1) as u64) << qm;
            (a as usize, if b < nm as u64 { b as usize } else { nm })
        } else {
            let u = s - n1;
            proof { lemma_shl(u as u64, qp); lemma_shl((u + 1) as u64, qp); lemma_nbk(PRE_WORDS as int, qp, u as int); }
            let a = (u as u64) << qp;
            let b = ((u + 1) as u64) << qp;
            (nm + a as usize, nm + if b < PRE_WORDS as u64 { b as usize } else { PRE_WORDS })
        };
        proof {
            assert(lo as int == blo(s as int, mask, qm, qp));
            assert(hi as int == bhi2(s as int, mask, qm, qp));
        }
        let st = SetTask { hs: hs.clone(), s, nb, mask, w_lo: lo, w_hi: hi };
        stasks.push(st);
        s = s + 1;
    }
    let ghost stasks0 = stasks@;
    let outs = match fork_join(dispatch, stasks) {
        Ok(o) => o,
        Err(_) => { proof { assert(false); } Vec::new() },
    };
    let ghost outs0 = outs@;
    proof {
        assert forall|u: int| 0 <= u < nb implies stasks0[u].post(#[trigger] outs0[u]) by {}
    }
    // the words, bucket after bucket
    let mut outs = outs;
    let mut words: Vec<u64> = Vec::with_capacity(nw);
    let mut k: usize = 0;
    while k < nb
        invariant
            k <= nb, outs0.len() == nb, outs@ == outs0.subrange(k as int, nb as int), layout_ok(mask, qm, qp),
            nb == nbt(mask, qm, qp), nw == fwords(mask, 0x3f_ffff),
            words@.len() == (if k < nb { blo(k as int, mask, qm, qp) } else { nw as int }),
            forall|u: int| 0 <= u < nb ==> stasks0[u].post(#[trigger] outs0[u]) && (*stasks0[u].hs)@ == hs0
                && stasks0[u].s == u && stasks0[u].mask == mask
                && stasks0[u].w_lo == blo(u, mask, qm, qp) && stasks0[u].w_hi == bhi2(u, mask, qm, qp),
            forall|i: int| 0 <= i < words@.len() ==>
                #[trigger] words@[i] == outs0[wb(i, mask, qm, qp)]@[i - blo(wb(i, mask, qm, qp), mask, qm, qp)],
        decreases nb - k,
    {
        let ghost w0 = words@;
        let mut o = outs.remove(0);
        proof {
            assert(o == outs0[k as int]);
            assert(outs@ =~= outs0.subrange(k + 1, nb as int));
            assert(stasks0[k as int].post(outs0[k as int]));
            lemma_bucket_ranges(k as int, mask, qm, qp);
            if k == 0 {
                lemma_shape(mask);
                lemma_pow2q(qm);
                lemma_div_is_ordered(0, fmw(mask) - 1, pow2q(qm));
                assert(0 * pow2q(qm) == 0);
                assert(blo(0, mask, qm, qp) == 0);
            }
        }
        let ghost o0 = o@;
        words.append(&mut o);
        proof {
            assert(words@ == w0 + o0);
            assert forall|i: int| 0 <= i < words@.len() implies
                #[trigger] words@[i] == outs0[wb(i, mask, qm, qp)]@[i - blo(wb(i, mask, qm, qp), mask, qm, qp)] by {
                if i < w0.len() {
                    assert(words@[i] == w0[i]);
                } else {
                    assert(wb(i, mask, qm, qp) == k);
                    assert(words@[i] == o0[i - w0.len()]);
                }
            }
        }
        k = k + 1;
    }
    let f = Filter { all: false, words, mask, pmask };
    proof {
        assert(words@.len() == nw);
        assert forall|r: int| 0 <= r < n_l(sv) && in_win(sv, w, r) implies passes(f, #[trigger] l_pkey(sv)[r]) by {
            let kk = l_pkey(sv)[r];
            let h = hkey(kk);
            // the emit task whose chunks hold row r
            let j = r / (CHUNK as int);
            lemma_row_chunk(r, nl);
            let t = lemma_cut_find(cuts@, nf as int, nch as int, j);
            lemma_chunk(cuts@[t] as int, nl);
            lemma_chunk_mono(cuts@[t] as int, j, nl);
            lemma_chunk_mono(j + 1, cuts@[t + 1] as int, nl);
            assert(tasks0[t].post(hs0[t]));
            assert(hs0[t].2);
            assert(emitted(hs0[t].0@, hs0[t].1@, mask, qm, qp, kk));
            lemma_mix_buckets(h, mask, qm, qp);
            // its main word
            let b1 = bm(h, mask, qm);
            let j1 = choose|jj: int| hs0[t].1@[b1] as int <= jj < hs0[t].1@[b1 + 1] as int && 0 <= jj < hs0[t].0@.len()
                && #[trigger] hs0[t].0@[jj] == h;
            assert(stasks0[b1].post(outs0[b1]));
            assert(set_ok(outs0[b1]@, stasks0[b1].w_lo as int, stasks0[b1].w_hi as int, mask, (*stasks0[b1].hs)@[t].0@[j1]));
            lemma_bucket_ranges(b1, mask, qm, qp);
            assert(wb(wm(h, mask), mask, qm, qp) == b1);
            assert(mbits(words@[wm(h, mask)], h));
            // its pre-filter word
            let b2 = bp(h, mask, qm, qp);
            let j2 = choose|jj: int| hs0[t].1@[b2] as int <= jj < hs0[t].1@[b2 + 1] as int && 0 <= jj < hs0[t].0@.len()
                && #[trigger] hs0[t].0@[jj] == h;
            assert(stasks0[b2].post(outs0[b2]));
            assert(set_ok(outs0[b2]@, stasks0[b2].w_lo as int, stasks0[b2].w_hi as int, mask, (*stasks0[b2].hs)@[t].0@[j2]));
            lemma_bucket_ranges(b2, mask, qm, qp);
            assert(wb(wp(h, mask), mask, qm, qp) == b2);
            assert(pbits(words@[wp(h, mask)], h));
            lemma_fhas_of(words@, mask, kk);
        }
    }
    f
}

} // verus!
