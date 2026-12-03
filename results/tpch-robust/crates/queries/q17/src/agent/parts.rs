//! The part pass: the keys of the part rows with "`p_brand = $1 AND p_container = $2`" (`joined::sel`), in row
//! order (`keys::keys_ok`), computed by `PartTask`s over row ranges and appended in range order.
//!
//! A text value equals a parameter when the lengths agree and every byte agrees. The length and the first (up to
//! 8) bytes are tested in one branch, further bytes a word at a time up to the first word that differs, and the
//! last bytes without early exit (an OR of XORs). Phase 1 tests one column (length and
//! first word) on every row; the full test reads the other column only for its candidates. The column of phase 1 is
//! the one whose parameter passes on fewer rows of a sample (`pick_cont`).
use vstd::prelude::*;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::link::query::{TextView, text_at, text_wf};
use crate::spec::ast::Literal;
use crate::agent::tables::*;
use crate::agent::joined::{sel, pb, pc};
use crate::agent::cols::*;
use crate::agent::common::selection::*;
use crate::agent::common::words::*;
use crate::agent::common::ranges::*;
use crate::agent::common::find::*;
use crate::agent::keys::{selr, keys_ok};

verus! {

// ------------------------------------------------------------------------------------------------ one row

/// The part columns a task reads, and the parameters' bytes (`pbn`, `pcn`: their lengths).
#[derive(Clone, Copy)]
pub struct PartCols {
    pub p_key: &'static [i64],
    pub b_offs: &'static [i64],
    pub b_bytes: &'static [u8],
    pub c_offs: &'static [i64],
    pub c_bytes: &'static [u8],
    pub np: usize,
    pub b_nb: usize,
    pub c_nb: usize,
    pub pb: &'static [u8],
    pub pbn: usize,
    pub pbw: u64,
    pub pbm: u64,
    pub pc: &'static [u8],
    pub pcn: usize,
    pub pcw: u64,
    pub pcm: u64,
}

pub open spec fn part_cols_ok(c: PartCols, sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& c.p_key@ == p_key(sv) && p_key(sv).len() == n_p(sv)
    &&& tview(c.b_offs@, c.b_bytes@) == brand_col(sv) && text_wf(brand_col(sv), n_p(sv) as int)
    &&& tview(c.c_offs@, c.c_bytes@) == cont_col(sv) && text_wf(cont_col(sv), n_p(sv) as int)
    &&& c.np == n_p(sv)
    &&& c.b_nb == c.b_bytes@.len() && c.c_nb == c.c_bytes@.len()
    &&& c.pb@ == pb(ps) && c.pbn == c.pb@.len() && lit_ok(c.pbw, c.pbm, pb(ps))
    &&& c.pc@ == pc(ps) && c.pcn == c.pc@.len() && lit_ok(c.pcw, c.pcm, pc(ps))
}

/// An OR of byte differences is zero exactly when the accumulator was zero and the bytes agree.
proof fn lemma_xor_or(acc: u8, x: u8, y: u8)
    ensures ((acc | (x ^ y)) == 0) == (acc == 0 && x == y),
{
    assert(((acc | (x ^ y)) == 0u8) == (acc == 0u8 && x == y)) by (bit_vector);
}

/// The bytes of a literal compared at once: `k(n) = min(n, 8)`.
pub open spec fn kmin(n: int) -> u64 { if n < 8 { n as u64 } else { 8u64 } }

/// `w` holds the first `kmin` bytes of the literal and `m` is their mask (`words::lit_word`).
pub open spec fn lit_ok(w: u64, m: u64, lit: Seq<u8>) -> bool {
    &&& m == low_mask(kmin(lit.len() as int))
    &&& word_holds(w, lit, 0, kmin(lit.len() as int))
}

/// The value `v` (the bytes `bytes[s..s + n]`) equals the `n` bytes `lit`, given that its first `j0` bytes agree:
/// the remaining bytes compared a word (8 bytes) at a time while both can be read so, stopping at the first word
/// that differs; the rest one at a time, without early exit.
#[inline(always)]
fn rest_eq(bytes: &'static [u8], nb: usize, s: usize, lit: &'static [u8], n: usize, j0: usize, Ghost(v): Ghost<Seq<u8>>) -> (b: bool)
    requires
        nb == bytes@.len(), s + n <= bytes@.len(), n == lit@.len(), v == bytes@.subrange(s as int, s + n), j0 <= n,
        forall|q: int| 0 <= q < j0 ==> #[trigger] v[q] == lit@[q],
    ensures b == (v == lit@),
    no_unwind
{
    // whole words while 8 bytes of both can be read, stopping at the first word that differs
    let mut j0 = j0;
    while n - j0 >= 8 && nb >= 8 && s + j0 <= nb - 8
        invariant
            j0 <= n, s + n <= bytes@.len(), n == lit@.len(), nb == bytes@.len(), v == bytes@.subrange(s as int, s + n),
            forall|q: int| 0 <= q < j0 ==> #[trigger] v[q] == lit@[q],
        decreases n - j0,
    {
        let x = word_at(bytes, s + j0);
        let y = word_at(lit, j0);
        proof { lemma_mask_eq(x, y, 8); }
        if x != y {
            proof {
                assert(!bytes_agree(x, y, 8)) by { assert(((x ^ y) & low_mask(8)) != 0) by (bit_vector) requires x != y, low_mask(8) == 0xFFFF_FFFF_FFFF_FFFFu64; }
                let u = choose|u: u64| u < 8 && #[trigger] byte_of(x, u) != byte_of(y, u);
                assert(byte_of(x, u) == bytes@[(s + j0) + u] as u64);
                assert(byte_of(y, u) == lit@[j0 + u] as u64);
                assert(v[j0 + u] != lit@[j0 + u]);
            }
            return false;
        }
        proof {
            assert(bytes_agree(x, y, 8)) by { assert(((x ^ y) & low_mask(8)) == 0) by (bit_vector) requires x == y, low_mask(8) == 0xFFFF_FFFF_FFFF_FFFFu64; }
            assert forall|q: int| 0 <= q < j0 + 8 implies #[trigger] v[q] == lit@[q] by {
                if q >= j0 {
                    let u = (q - j0) as u64;
                    assert(byte_of(x, u) == byte_of(y, u));
                    assert(byte_of(x, u) == bytes@[(s + j0) + u] as u64);
                    assert(byte_of(y, u) == lit@[j0 + u] as u64);
                }
            }
        }
        j0 = j0 + 8;
    }
    let mut acc: u8 = 0;
    let mut j: usize = j0;
    while j < n
        invariant
            j0 <= j <= n, s + n <= bytes@.len(), n == lit@.len(),
            v == bytes@.subrange(s as int, s + n),
            forall|q: int| 0 <= q < j0 ==> #[trigger] v[q] == lit@[q],
            (acc == 0) == (forall|q: int| j0 <= q < j ==> #[trigger] v[q] == lit@[q]),
        decreases n - j,
    {
        let x = bytes[s + j];
        let y = lit[j];
        proof {
            lemma_xor_or(acc, x, y);
            assert(v[j as int] == x);
            if acc == 0 && x == y {
                assert forall|q: int| j0 <= q < j + 1 implies #[trigger] v[q] == lit@[q] by {}
            }
        }
        acc = acc | (x ^ y);
        j = j + 1;
    }
    proof {
        if acc == 0 {
            assert forall|q: int| 0 <= q < n implies v[q] == lit@[q] by {
                if q < j0 { assert(v[q] == lit@[q]); } else { assert(v[q] == lit@[q]); }
            }
            assert(v =~= lit@);
        } else {
            let q = choose|q: int| j0 <= q < n && #[trigger] v[q] != lit@[q];
            assert(v[q] != lit@[q]);
        }
    }
    acc == 0
}

/// `(a | l) == 0` exactly when both are zero, and `x ^ y == 0` exactly when `x == y`.
proof fn lemma_or_xor_zero(a: u64, x: u64, y: u64)
    ensures ((a | (x ^ y)) == 0) == (a == 0 && x == y),
{
    assert(((a | (x ^ y)) == 0u64) == (a == 0u64 && x == y)) by (bit_vector);
}

/// Whether value `r` of the text column (`offs`, `bytes`) is exactly the `n` bytes `lit` (`lw`, `lm`: its first
/// word and mask, `lit_ok`). When 8 bytes can be read at the value's start, the length and the first `min(n, 8)`
/// bytes are tested in one branch (one word load, an XOR and a mask; the bytes past the value are masked off);
/// the bytes past the eighth, and every byte of a value at the very end of the bytes, one at a time.
#[inline(always)]
fn text_is(offs: &'static [i64], bytes: &'static [u8], nb: usize, r: usize, lit: &'static [u8], n: usize, lw: u64, lm: u64,
    Ghost(np): Ghost<int>) -> (b: bool)
    requires text_wf(tview(offs@, bytes@), np), r < np, n == lit@.len(), lit_ok(lw, lm, lit@), nb == bytes@.len(),
    ensures b == (text_at(tview(offs@, bytes@), r as int) == lit@),
    no_unwind
{
    let ghost t = tview(offs@, bytes@);
    proof { assert(0 <= t.offsets[r as int] <= t.offsets[r + 1] <= t.bytes.len()); }
    let s0 = offs[r];
    let e0 = offs[r + 1];
    assert(0 <= s0 <= e0 <= nb);
    let s = s0 as usize;
    let e = e0 as usize;
    assert(s as int == s0 as int && e as int == e0 as int);
    let ghost v = bytes@.subrange(s as int, e as int);
    assert(v == text_at(t, r as int));
    let ghost k = kmin(n as int);
    if nb >= 8 && s <= nb - 8 {
        let w = word_at(bytes, s);
        let d = (e - s) as u64;
        let x = ((w ^ lw) & lm) | (d ^ (n as u64));
        proof {
            lemma_mask_eq(w, lw, k);
            lemma_or_xor_zero((w ^ lw) & lm, d, n as u64);
        }
        if x != 0 {
            proof {
                if e - s == n {
                    assert(!bytes_agree(w, lw, k));
                    let j = choose|j: u64| j < k && #[trigger] byte_of(w, j) != byte_of(lw, j);
                    assert(byte_of(w, j) == bytes@[s + j] as u64);
                    assert(byte_of(lw, j) == lit@[0 + j] as u64);
                    assert(v[j as int] != lit@[j as int]);
                }
            }
            return false;
        }
        proof {
            assert(e - s == n);
            assert forall|q: int| 0 <= q < k implies #[trigger] v[q] == lit@[q] by {
                let j = q as u64;
                assert(byte_of(w, j) == byte_of(lw, j));
                assert(byte_of(w, j) == bytes@[s + j] as u64);
                assert(byte_of(lw, j) == lit@[0 + j] as u64);
            }
        }
        if n <= 8 {
            proof { assert(v =~= lit@); }
            return true;
        }
        return rest_eq(bytes, nb, s, lit, n, 8, Ghost(v));
    }
    if e - s != n {
        assert(v.len() != lit@.len());
        return false;
    }
    rest_eq(bytes, nb, s, lit, n, 0, Ghost(v))
}

/// Whether part row `r` is selected: the brand, then (only when it matches) the container.
#[inline(always)]
fn sel_at(c: &PartCols, bnb: usize, cnb: usize, r: usize, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (b: bool)
    requires part_cols_ok(*c, sv, ps), r < c.np, bnb == c.b_bytes@.len(), cnb == c.c_bytes@.len(),
    ensures b == sel(sv, ps, r as int),
    no_unwind
{
    let bm = text_is(c.b_offs, c.b_bytes, bnb, r, c.pb, c.pbn, c.pbw, c.pbm, Ghost(n_p(sv) as int));
    if !bm {
        return false;
    }
    text_is(c.c_offs, c.c_bytes, cnb, r, c.pc, c.pcn, c.pcw, c.pcm, Ghost(n_p(sv) as int))
}

// ------------------------------------------------------------------------------------------------ one task

/// Part rows per chunk of the two-phase pass (32 KiB of candidate rows).
pub const PCHUNK: usize = 4096;

/// Row `r` of the text column `t` (`np` rows) may hold `lit` (the candidates of phase 1): its value agrees with `lit`
/// in length and in its first `min(n, 8)` bytes, or it starts within the last 8 bytes (not tested in phase 1).
pub open spec fn tpre(t: TextView, lit: Seq<u8>, np: int) -> spec_fn(int) -> bool {
    |r: int| 0 <= r < np && pre_word(t, r, lit)
}

/// The candidates of phase 1: of the container parameter when `cf`, else of the brand parameter.
pub open spec fn cpre(sv: StoresView, ps: Seq<Literal>, cf: bool) -> spec_fn(int) -> bool {
    if cf { tpre(cont_col(sv), pc(ps), n_p(sv) as int) } else { tpre(brand_col(sv), pb(ps), n_p(sv) as int) }
}

pub open spec fn pre_word(t: TextView, r: int, lit: Seq<u8>) -> bool {
    let s = t.offsets[r] as int;
    let e = t.offsets[r + 1] as int;
    (t.bytes.len() >= 8 && s <= t.bytes.len() - 8) ==>
        (e - s == lit.len() && forall|j: int| 0 <= j < kmin(lit.len() as int) ==> #[trigger] t.bytes[s + j] == lit[j])
}

/// A row whose value is `lit` is a candidate.
proof fn lemma_text_pre(t: TextView, lit: Seq<u8>, np: int, r: int)
    requires text_wf(t, np), 0 <= r < np, text_at(t, r) == lit,
    ensures tpre(t, lit, np)(r),
{
    let s = t.offsets[r] as int;
    let v = text_at(t, r);
    assert forall|j: int| 0 <= j < kmin(lit.len() as int) implies #[trigger] t.bytes[s + j] == lit[j] by {
        assert(v[j] == t.bytes[s + j]);
    }
}

/// A selected row is a candidate, whichever column phase 1 tests.
proof fn lemma_sel_pre(sv: StoresView, ps: Seq<Literal>, cf: bool, r: int)
    requires
        text_wf(brand_col(sv), n_p(sv) as int), text_wf(cont_col(sv), n_p(sv) as int), 0 <= r < n_p(sv),
        selr(sv, ps)(r),
    ensures cpre(sv, ps, cf)(r),
{
    if cf {
        lemma_text_pre(cont_col(sv), pc(ps), n_p(sv) as int, r);
    } else {
        lemma_text_pre(brand_col(sv), pb(ps), n_p(sv) as int, r);
    }
}

/// The keys `keys` are the keys of the selected rows of `lo..hi` (`range_filter(lo, hi, selr)`), in row order.
pub open spec fn part_keys_ok(keys: Seq<i64>, sv: StoresView, ps: Seq<Literal>, lo: int, hi: int) -> bool {
    &&& keys.len() == range_filter(lo, hi, selr(sv, ps)).len()
    &&& forall|s: int| 0 <= s < keys.len() ==> #[trigger] keys[s] == p_key(sv)[range_filter(lo, hi, selr(sv, ps))[s]]
}

/// Phase 1 over rows `lo..hi` of the text column `t` (`offs`, `bytes`): the candidate rows (`tpre`), ascending, as
/// `cand[0..nc]`: per row the length and the first word of the value against `lit`'s in one test (`text_is`'s
/// first step). The row is written at
/// `cand[nc]` whatever the test gives and kept by advancing `nc`, so that the loop has no branch on the outcome;
/// compiled on its own (`inline(never)`), so that the loop keeps its values in registers.
#[inline(never)]
fn pre_cands(offs: &[i64], bytes: &[u8], lo: usize, hi: usize, lw: u64, lm: u64, n: usize, cand: &mut Vec<usize>,
    Ghost(t): Ghost<TextView>, Ghost(lit): Ghost<Seq<u8>>, Ghost(np): Ghost<int>) -> (nc: usize)
    requires
        tview(offs@, bytes@) == t, text_wf(t, np), lo <= hi <= np,
        lit_ok(lw, lm, lit), n == lit.len(), old(cand)@.len() >= hi - lo,
    ensures
        final(cand)@.len() == old(cand)@.len(),
        nc == range_filter(lo as int, hi as int, tpre(t, lit, np)).len(), nc <= hi - lo,
        forall|u: int| 0 <= u < nc ==> (#[trigger] final(cand)@[u]) as int == range_filter(lo as int, hi as int, tpre(t, lit, np))[u],
{
    let ghost bp = tpre(t, lit, np);
    let ghost cap = cand@.len();
    let ghost k = kmin(n as int);
    proof {
        assert(range_filter(lo as int, lo as int, bp) =~= Seq::<int>::empty());
        lemma_range_filter_members(lo as int, hi as int, bp);
    }
    // the bounds against the slices' own lengths, so that the compiler drops the checks of the loop
    if hi >= offs.len() {
        proof { assert(offs@.len() == np + 1); }
        return 0;
    }
    let nb = bytes.len();
    let mut nc: usize = 0;
    let mut r = lo;
    while r < hi
        invariant
            tview(offs@, bytes@) == t, text_wf(t, np), lo <= r <= hi,
            hi < offs@.len(), hi <= np, nb == bytes@.len(),
            lit_ok(lw, lm, lit), n == lit.len(), k == kmin(n as int), bp == tpre(t, lit, np),
            cand@.len() == cap, cap >= hi - lo,
            nc == range_filter(lo as int, r as int, bp).len(), nc <= r - lo,
            forall|u: int| 0 <= u < nc ==> (#[trigger] cand@[u]) as int == range_filter(lo as int, r as int, bp)[u],
        decreases hi - r,
    {
        proof { assert(0 <= t.offsets[r as int] <= t.offsets[r + 1] <= t.bytes.len()); }
        let s0 = offs[r];
        let e0 = offs[r + 1];
        let s = s0 as usize;
        let e = e0 as usize;
        // the test against the slice's own length lets the compiler read the word at once
        let m = if nb >= 8 && s <= nb - 8 {
            let w = word_at(bytes, s);
            let d = (e - s) as u64;
            let x = ((w ^ lw) & lm) | (d ^ (n as u64));
            proof {
                lemma_mask_eq(w, lw, k);
                lemma_or_xor_zero((w ^ lw) & lm, d, n as u64);
                if x == 0 {
                    assert forall|j: int| 0 <= j < k implies #[trigger] t.bytes[s + j] == lit[j] by {
                        let u = j as u64;
                        assert(byte_of(w, u) == byte_of(lw, u));
                        assert(byte_of(w, u) == bytes@[s + u] as u64);
                        assert(byte_of(lw, u) == lit[0 + u] as u64);
                    }
                } else if e - s == n {
                    assert(!bytes_agree(w, lw, k));
                    let u = choose|u: u64| u < k && #[trigger] byte_of(w, u) != byte_of(lw, u);
                    assert(byte_of(w, u) == bytes@[s + u] as u64);
                    assert(byte_of(lw, u) == lit[0 + u] as u64);
                    assert(t.bytes[s + u] != lit[u as int]);
                }
            }
            x == 0
        } else {
            true
        };
        assert(m == bp(r as int));
        let ghost c0 = cand@;
        cand.set(nc, r);
        proof {
            assert forall|u: int| 0 <= u < nc implies (#[trigger] cand@[u]) as int == range_filter(lo as int, r + 1, bp)[u] by {
                assert(cand@[u] == c0[u]);
            }
        }
        let inc: usize = if m { 1 } else { 0 };
        nc = nc + inc;
        r = r + 1;
    }
    nc
}

/// Phase 1 over rows `lo..hi` on the column that `cf` names (`cpre`).
fn col_cands(c: &PartCols, cf: bool, lo: usize, hi: usize, cand: &mut Vec<usize>, Ghost(sv): Ghost<StoresView>,
    Ghost(ps): Ghost<Seq<Literal>>) -> (nc: usize)
    requires part_cols_ok(*c, sv, ps), lo <= hi <= c.np, old(cand)@.len() >= hi - lo,
    ensures
        final(cand)@.len() == old(cand)@.len(),
        nc == range_filter(lo as int, hi as int, cpre(sv, ps, cf)).len(), nc <= hi - lo,
        forall|u: int| 0 <= u < nc ==> (#[trigger] final(cand)@[u]) as int == range_filter(lo as int, hi as int, cpre(sv, ps, cf))[u],
{
    if cf {
        pre_cands(c.c_offs, c.c_bytes, lo, hi, c.pcw, c.pcm, c.pcn, cand, Ghost(cont_col(sv)), Ghost(pc(ps)),
            Ghost(n_p(sv) as int))
    } else {
        pre_cands(c.b_offs, c.b_bytes, lo, hi, c.pbw, c.pbm, c.pbn, cand, Ghost(brand_col(sv)), Ghost(pb(ps)),
            Ghost(n_p(sv) as int))
    }
}

/// The keys of the selected rows of `lo..hi`, appended to the empty `out`: per chunk, the candidates of one
/// column (`pre_cands`: of the container when `cf`, else of the brand), then the full test of each candidate. The container reads of the candidates (rows far
/// apart, each a cache miss) do not depend on each other, so they overlap; in one pass each matching brand would
/// wait for its container before the next rows.
fn part_keys(c: &PartCols, cf: bool, lo: usize, hi: usize, out: &mut Vec<i64>, Ghost(sv): Ghost<StoresView>,
    Ghost(ps): Ghost<Seq<Literal>>)
    requires part_cols_ok(*c, sv, ps), lo <= hi <= c.np, old(out)@.len() == 0,
    ensures part_keys_ok(final(out)@, sv, ps, lo as int, hi as int),
{
    let ghost sr = selr(sv, ps);
    let ghost bp = cpre(sv, ps, cf);
    proof { assert(range_filter(lo as int, lo as int, sr) =~= Seq::<int>::empty()); }
    // the offsets have a row more than the table (stated against the slices' own lengths, so that the compiler
    // drops the bounds checks of the row loops)
    if hi >= c.b_offs.len() || hi >= c.c_offs.len() {
        proof { assert(c.b_offs@.len() == n_p(sv) + 1 && c.c_offs@.len() == n_p(sv) + 1); }
        return;
    }
    let bnb = c.b_bytes.len();
    let cnb = c.c_bytes.len();
    let mut cand: Vec<usize> = vec![0usize; PCHUNK];
    let mut r = lo;
    while r < hi
        invariant
            part_cols_ok(*c, sv, ps), sr == selr(sv, ps), bp == cpre(sv, ps, cf), lo <= r <= hi, hi <= c.np,
            bnb == c.b_bytes@.len(), cnb == c.c_bytes@.len(), cand@.len() == PCHUNK,
            part_keys_ok(out@, sv, ps, lo as int, r as int),
        decreases hi - r,
    {
        let e = if hi - r > PCHUNK { r + PCHUNK } else { hi };
        let nc = col_cands(c, cf, r, e, &mut cand, Ghost(sv), Ghost(ps));
        let ghost cands = range_filter(r as int, e as int, bp);
        let ghost out0 = out@;
        proof { lemma_range_filter_members(r as int, e as int, bp); assert(nc <= e - r); }
        let mut t: usize = 0;
        while t < nc
            invariant
                part_cols_ok(*c, sv, ps), sr == selr(sv, ps), bp == cpre(sv, ps, cf), lo <= r < e <= hi, hi <= c.np,
                cnb == c.c_bytes@.len(), bnb == c.b_bytes@.len(), cand@.len() == PCHUNK, cands == range_filter(r as int, e as int, bp),
                nc == cands.len(), t <= nc, nc <= PCHUNK,
                forall|u: int| 0 <= u < nc ==> (#[trigger] cand@[u]) as int == cands[u],
                forall|u: int| 0 <= u < nc ==> r <= #[trigger] cands[u] < e && bp(cands[u]),
                out@.len() == out0.len() + seq_filter(cands.take(t as int), sr).len(),
                forall|s: int| 0 <= s < out0.len() ==> #[trigger] out@[s] == out0[s],
                forall|s: int| out0.len() <= s < out@.len() ==>
                    #[trigger] out@[s] == p_key(sv)[seq_filter(cands.take(t as int), sr)[s - out0.len()]],
            decreases nc - t,
        {
            let row = cand[t];
            assert(row as int == cands[t as int]);
            let ghost o1 = out@;
            proof { lemma_take_step(cands, t as int); lemma_seq_filter_push(cands.take(t as int), row as int, sr); }
            if sel_at(c, bnb, cnb, row, Ghost(sv), Ghost(ps)) {
                out.push(c.p_key[row]);
                proof {
                    assert(sr(row as int));
                    assert forall|s: int| out0.len() <= s < out@.len() implies
                        #[trigger] out@[s] == p_key(sv)[seq_filter(cands.take(t + 1), sr)[s - out0.len()]] by {
                        if s < o1.len() { assert(out@[s] == o1[s]); }
                    }
                    assert forall|s: int| 0 <= s < out0.len() implies #[trigger] out@[s] == out0[s] by {
                        assert(out@[s] == o1[s]);
                    }
                }
            } else {
                proof { assert(!sr(row as int)); }
            }
            t = t + 1;
        }
        proof {
            assert(cands.take(nc as int) =~= cands);
            lemma_filter_range_filter(r as int, e as int, bp, sr);
            assert forall|x: int| r <= x < e implies #[trigger] and_pred(bp, sr)(x) == sr(x) by {
                if sr(x) { lemma_sel_pre(sv, ps, cf, x); }
            }
            lemma_range_filter_ext(r as int, e as int, and_pred(bp, sr), sr);
            lemma_range_filter_concat(lo as int, r as int, e as int, sr);
            let a = range_filter(lo as int, r as int, sr);
            let b = range_filter(r as int, e as int, sr);
            assert forall|s: int| 0 <= s < out@.len() implies #[trigger] out@[s] == p_key(sv)[range_filter(lo as int, e as int, sr)[s]] by {
                if s < out0.len() {
                    assert(range_filter(lo as int, e as int, sr)[s] == a[s]);
                } else {
                    assert(range_filter(lo as int, e as int, sr)[s] == b[s - a.len()]);
                }
            }
        }
        r = e;
    }
}

/// Rows per block of the sample that chooses the column of phase 1, and the blocks of the sample (at most about).
pub const SAMPLE_ROWS: usize = 64;
pub const SAMPLE_BLOCKS: usize = 64;

/// Whether phase 1 should test the container rather than the brand: every candidate of phase 1 costs a read of
/// its other column's offsets and bytes at a row far from the last (a cache miss), so the column whose parameter
/// passes the phase-1 test on fewer rows leaves less of that work. The passes are counted on a sample:
/// `SAMPLE_BLOCKS` blocks of `SAMPLE_ROWS` rows spread evenly over the table (all rows of a small table). Only the
/// cost depends on the choice; ties keep the brand.
fn pick_cont(c: &PartCols, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (cf: bool)
    requires part_cols_ok(*c, sv, ps),
{
    let np = c.np;
    let stride = np / SAMPLE_BLOCKS;
    let step = if stride > SAMPLE_ROWS { stride } else { SAMPLE_ROWS };
    let mut cand: Vec<usize> = vec![0usize; SAMPLE_ROWS];
    let mut nbr: usize = 0;
    let mut ncr: usize = 0;
    let mut lo: usize = 0;
    while lo < np && np - lo >= SAMPLE_ROWS
        invariant
            part_cols_ok(*c, sv, ps), np == c.np, lo <= np, step >= SAMPLE_ROWS, cand@.len() == SAMPLE_ROWS,
            nbr <= lo, ncr <= lo,
        decreases np - lo,
    {
        let hi = lo + SAMPLE_ROWS;
        let a = pre_cands(c.b_offs, c.b_bytes, lo, hi, c.pbw, c.pbm, c.pbn, &mut cand, Ghost(brand_col(sv)), Ghost(pb(ps)),
            Ghost(n_p(sv) as int));
        let b = pre_cands(c.c_offs, c.c_bytes, lo, hi, c.pcw, c.pcm, c.pcn, &mut cand, Ghost(cont_col(sv)), Ghost(pc(ps)),
            Ghost(n_p(sv) as int));
        nbr = nbr + a;
        ncr = ncr + b;
        lo = if np - lo > step { lo + step } else { np };
    }
    ncr < nbr
}

/// One task: the rows `lo..hi`.
pub struct PartTask {
    pub cols: PartCols,
    pub cf: bool,
    pub lo: usize,
    pub hi: usize,
    pub sv: Ghost<StoresView>,
    pub ps: Ghost<Seq<Literal>>,
}

impl WorkerTask for PartTask {
    type Output = Vec<i64>;

    open spec fn pre(&self) -> bool {
        &&& part_cols_ok(self.cols, self.sv@, self.ps@)
        &&& self.lo <= self.hi <= self.cols.np
    }

    open spec fn post(&self, out: Vec<i64>) -> bool {
        part_keys_ok(out@, self.sv@, self.ps@, self.lo as int, self.hi as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: Vec<i64>) {
        let c = self.cols;
        let mut out: Vec<i64> = Vec::new();
        part_keys(&c, self.cf, self.lo, self.hi, &mut out, self.sv, self.ps);
        out
    }
}

// ------------------------------------------------------------------------------------------------ the pass

/// The keys of the selected part rows, in row order, with their rows (ghost): on the calling thread for one range,
/// else one task per range of `bnd`, whose key lists are appended in range order.
pub fn part_pass(pc: PartCols, bnd: &Vec<usize>, workers: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>,
    Ghost(ps): Ghost<Seq<Literal>>) -> (r: Result<(Vec<i64>, Ghost<Seq<int>>), WorkerFailure>)
    requires part_cols_ok(pc, sv, ps), bnd_ok(bnd@, pc.np as int), 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(x) ==> keys_ok(x.0@, x.1@, sv, ps),
{
    let np = pc.np;
    let ghost sr = selr(sv, ps);
    // a parameter that occurs nowhere in its column's bytes is no value of the column: no row is selected
    let bseen = if pc.pbn >= 1 {
        match lit_present(pc.b_bytes, pc.pb, workers, dispatch) { Ok(x) => x, Err(e) => { return Err(e); } }
    } else { true };
    let cseen = if !bseen || pc.pcn == 0 { true } else {
        match lit_present(pc.c_bytes, pc.pc, workers, dispatch) { Ok(x) => x, Err(e) => { return Err(e); } }
    };
    if !bseen || !cseen {
        proof {
            assert forall|r: int| 0 <= r < np implies !#[trigger] sr(r) by {
                if !bseen {
                    lemma_absent_text(brand_col(sv), np as int, pb(ps), r);
                } else {
                    lemma_absent_text(cont_col(sv), np as int, crate::agent::joined::pc(ps), r);
                }
            }
            lemma_range_filter_none(0, np as int, sr);
        }
        return Ok((Vec::new(), Ghost(range_filter(0, np as int, sr))));
    }
    let cf = pick_cont(&pc, Ghost(sv), Ghost(ps));
    let nt = bnd.len() - 1;
    if nt == 1 {
        let mut keys: Vec<i64> = Vec::new();
        part_keys(&pc, cf, 0, np, &mut keys, Ghost(sv), Ghost(ps));
        return Ok((keys, Ghost(range_filter(0, np as int, sr))));
    }
    let mut tasks: Vec<PartTask> = Vec::new();
    let mut k: usize = 0;
    while k < nt
        invariant
            part_cols_ok(pc, sv, ps), bnd_ok(bnd@, np as int), nt == bnd@.len() - 1, k <= nt, np == pc.np,
            tasks@.len() == k,
            forall|t: int| 0 <= t < k ==> (#[trigger] tasks@[t]).pre()
                && tasks@[t].sv@ == sv && tasks@[t].ps@ == ps
                && tasks@[t].lo == bnd@[t] && tasks@[t].hi == bnd@[t + 1],
        decreases nt - k,
    {
        let lo = bnd[k];
        let hi = bnd[k + 1];
        assert(lo <= hi <= np);
        tasks.push(PartTask { cols: pc, cf, lo, hi, sv: Ghost(sv), ps: Ghost(ps) });
        k = k + 1;
    }
    let ghost tasks0 = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    let ghost outs0 = outs@;
    proof {
        assert forall|u: int| 0 <= u < nt implies part_keys_ok(#[trigger] outs0[u]@, sv, ps, bnd@[u] as int, bnd@[u + 1] as int) by {
            assert(tasks0[u].post(outs0[u]));
        }
    }
    let mut outs = outs;
    let mut keys: Vec<i64> = Vec::new();
    let mut t: usize = 0;
    proof {
        assert(range_filter(0, 0, sr) =~= Seq::<int>::empty());
    }
    while t < nt
        invariant
            part_cols_ok(pc, sv, ps), bnd_ok(bnd@, np as int), nt == bnd@.len() - 1, t <= nt, outs0.len() == nt, np == pc.np,
            sr == selr(sv, ps),
            outs@ == outs0.subrange(t as int, nt as int),
            forall|u: int| 0 <= u < nt ==> part_keys_ok(#[trigger] outs0[u]@, sv, ps, bnd@[u] as int, bnd@[u + 1] as int),
            part_keys_ok(keys@, sv, ps, 0, bnd@[t as int] as int),
        decreases nt - t,
    {
        let ghost (rl, rh) = (bnd@[t as int] as int, bnd@[t + 1] as int);
        assert(rl <= rh);
        let mut w = outs.remove(0);
        assert(w@ == outs0[t as int]@);
        let ghost keys0 = keys@;
        let ghost w0 = w@;
        assert(part_keys_ok(w0, sv, ps, rl, rh));
        keys.append(&mut w);
        proof {
            let ra = range_filter(0, rl, sr);
            let rb = range_filter(rl, rh, sr);
            lemma_range_filter_concat(0, rl, rh, sr);
            assert(keys@ == keys0 + w0);
            assert forall|s: int| 0 <= s < keys@.len() implies #[trigger] keys@[s] == p_key(sv)[range_filter(0, rh, sr)[s]] by {
                if s < keys0.len() {
                    assert(keys@[s] == keys0[s]);
                    assert(range_filter(0, rh, sr)[s] == ra[s]);
                } else {
                    assert(keys@[s] == w0[s - keys0.len()]);
                    assert(range_filter(0, rh, sr)[s] == rb[s - ra.len()]);
                }
            }
            assert(outs@ == outs0.subrange(t + 1, nt as int));
        }
        t = t + 1;
    }
    Ok((keys, Ghost(range_filter(0, np as int, sr))))
}

} // verus!
