//! LIKE on a byte range: `like_range` (`no_unwind`, allocation-free, the text `s[lo .. hi]` of a slice, `None` outside
//! ASCII) takes a faster matcher (`like_plain`) for the common pattern shape, plain literal bytes and `%` (no `_` and no
//! escape character in the pattern), and hands other patterns to `like_matcher::like_core`.
//!
//! The same greedy segment matcher (the first segment anchored at the start, the last at the end, every middle
//! segment at its leftmost occurrence), but a segment of plain bytes is compared byte by byte with the text instead
//! of token by token, its end is found by one scan of the pattern, and the ASCII test of the text ORs eight bytes per
//! step without an early exit. Its proof lemmas are `like_and_substring`'s.
//!
//! A middle segment is searched without per-byte bounds checks: 64-byte blocks (`block64`, two `split_at`) compared
//! with three needle bytes at once (vector compares), then eight-byte words (`load8`, one load each) with an exact
//! SWAR zero-byte candidate mask, a candidate step tested start by start. `hint_run`/`lemma_hint_false` let a caller
//! search a pattern's first run across many texts at once and answer the texts without it as non-matching.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::chars::*;
use crate::spec::fns::like::*;
use crate::bridge::fns::like::{no_dangling, lemma_like_mt_std};
use crate::agent::expressions::text::like_and_substring::{
    is_ascii, byte_chars, esc_view, ptoks, ls, lsf, seg_len, seg_rest, seg_ok, LikePattern, like_pattern_wf, like_truth,
    lemma_seq1_eq, lemma_ls_step, lemma_seg_split, lemma_any_from, lemma_lsf_empty, lemma_lsf_any, lemma_lsf_last,
    lemma_lsf_leftmost, lemma_lsf_none, lemma_like_core
};
use crate::agent::expressions::text::like_matcher::{range_chars, like_core};

verus! {

// ---------------------------------------------------------------------------------------------------------
// Plain pattern bytes.
// ---------------------------------------------------------------------------------------------------------

/// The kind of pattern byte `b` under escape `e`: 0 a plain literal, 1 a `%` (any sequence), 2 `_` or the escape.
pub open spec fn pkind(b: u8, e: Option<u8>) -> u8 {
    if e == Some(b) {
        2
    } else if b == 0x25u8 {
        1
    } else if b == 0x5Fu8 {
        2
    } else {
        0
    }
}

pub proof fn lemma_tok_plain(p: Seq<u8>, e: Option<u8>, q: int)
    requires
        0 <= q < p.len(),
        pkind(p[q], e) == 0,
    ensures
        ptoks(p, e, q) == seq![LikeTok::Lit(seq![p[q]])] + ptoks(p, e, q + 1),
{
    let pc = byte_chars(p);
    assert(pc[q] == seq![p[q]]);
    match e {
        Some(c) => lemma_seq1_eq(c, p[q]),
        None => {},
    }
    lemma_seq1_eq(p[q], 0x25u8);
    lemma_seq1_eq(p[q], 0x5Fu8);
    assert(esc_view(e) != Some(pc[q]));
    assert(pc[q] != pct());
    assert(pc[q] != underscore());
}

pub proof fn lemma_tok_any(p: Seq<u8>, e: Option<u8>, q: int)
    requires
        0 <= q < p.len(),
        pkind(p[q], e) == 1,
    ensures
        ptoks(p, e, q) == seq![LikeTok::Any] + ptoks(p, e, q + 1),
        ptoks(p, e, q).len() > 0 && ptoks(p, e, q)[0] is Any,
        ptoks(p, e, q).drop_first() == ptoks(p, e, q + 1),
{
    let pc = byte_chars(p);
    assert(pc[q] == seq![p[q]]);
    match e {
        Some(c) => lemma_seq1_eq(c, p[q]),
        None => {},
    }
    lemma_seq1_eq(p[q], 0x25u8);
    assert(esc_view(e) != Some(pc[q]));
    assert(pc[q] == pct());
    assert((seq![LikeTok::Any] + ptoks(p, e, q + 1)).drop_first() =~= ptoks(p, e, q + 1));
}

pub proof fn lemma_toks_end(p: Seq<u8>, e: Option<u8>)
    ensures ptoks(p, e, p.len() as int) == Seq::<LikeTok>::empty(),
{
    assert(ptoks(p, e, p.len() as int) =~= Seq::<LikeTok>::empty());
}

pub open spec fn bytes_at(x: Seq<u8>, k: int, p: Seq<u8>, q: int, m: int) -> bool {
    forall|j: int| 0 <= j < m ==> #[trigger] x[k + j] == p[q + j]
}

pub proof fn lemma_plain_seg(x: Seq<u8>, p: Seq<u8>, e: Option<u8>, q: int, qe: int)
    requires
        0 <= q <= qe <= p.len(),
        forall|j: int| q <= j < qe ==> pkind(#[trigger] p[j], e) == 0,
        qe == p.len() || pkind(p[qe], e) == 1,
    ensures
        seg_len(ptoks(p, e, q)) == qe - q,
        seg_rest(ptoks(p, e, q)) == ptoks(p, e, qe),
        forall|k: int| 0 <= k <= x.len() ==>
            #[trigger] seg_ok(byte_chars(x), ptoks(p, e, q), k) == (k + (qe - q) <= x.len() && bytes_at(x, k, p, q, qe - q)),
    decreases qe - q,
{
    let t = byte_chars(x);
    if q == qe {
        let pp = ptoks(p, e, q);
        if qe < p.len() {
            lemma_tok_any(p, e, qe);
        } else {
            lemma_toks_end(p, e);
        }
        assert forall|k: int| 0 <= k <= x.len() implies
            #[trigger] seg_ok(t, pp, k) == (k + (qe - q) <= x.len() && bytes_at(x, k, p, q, qe - q)) by {
        }
    } else {
        lemma_tok_plain(p, e, q);
        lemma_plain_seg(x, p, e, q + 1, qe);
        let pp = ptoks(p, e, q);
        let p1 = ptoks(p, e, q + 1);
        assert(pp[0] == LikeTok::Lit(seq![p[q]]));
        assert(pp.drop_first() =~= p1);
        assert forall|k: int| 0 <= k <= x.len() implies
            #[trigger] seg_ok(t, pp, k) == (k + (qe - q) <= x.len() && bytes_at(x, k, p, q, qe - q)) by {
            if k < x.len() {
                assert(t[k] == seq![x[k]]);
                lemma_seq1_eq(x[k], p[q]);
                assert(seg_ok(t, p1, k + 1) == (k + 1 + (qe - q - 1) <= x.len() && bytes_at(x, k + 1, p, q + 1, qe - q - 1)));
                if bytes_at(x, k, p, q, qe - q) {
                    assert(x[k + 0] == p[q + 0]);
                    assert forall|j: int| 0 <= j < qe - q - 1 implies #[trigger] x[k + 1 + j] == p[q + 1 + j] by {
                        assert(x[k + (j + 1)] == p[q + (j + 1)]);
                    }
                }
                if x[k] == p[q] && bytes_at(x, k + 1, p, q + 1, qe - q - 1) {
                    assert forall|j: int| 0 <= j < qe - q implies #[trigger] x[k + j] == p[q + j] by {
                        if j > 0 {
                            assert(x[k + 1 + (j - 1)] == p[q + 1 + (j - 1)]);
                        }
                    }
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------------------
// The matcher.
// ---------------------------------------------------------------------------------------------------------

proof fn lemma_or_ascii(a: u8, b: u8)
    ensures ((a | b) < 0x80u8) == (a < 0x80u8 && b < 0x80u8),
{
    assert(((a | b) < 0x80u8) == (a < 0x80u8 && b < 0x80u8)) by (bit_vector);
}

/// `is_ascii(s[lo .. hi])`: the bytes ORed together without an early exit (the compiler vectorizes this loop).
pub fn ascii_fast(s: &[u8], lo: usize, hi: usize) -> (r: bool)
    requires lo <= hi <= s@.len(),
    ensures r == is_ascii(s@.subrange(lo as int, hi as int)),
    no_unwind
{
    let ghost x = s@.subrange(lo as int, hi as int);
    let mut acc: u8 = 0;
    let mut i: usize = lo;
    while i < hi
        invariant
            lo <= i <= hi,
            hi <= s@.len(),
            (acc < 0x80u8) == (forall|j: int| lo <= j < i ==> #[trigger] s@[j] < 0x80u8),
        decreases hi - i,
    {
        let b = s[i];
        proof {
            lemma_or_ascii(acc, b);
            assert(((acc | b) < 0x80u8) == (forall|j: int| lo <= j < i + 1 ==> #[trigger] s@[j] < 0x80u8)) by {
                if (acc | b) < 0x80u8 {
                    assert forall|j: int| lo <= j < i + 1 implies #[trigger] s@[j] < 0x80u8 by {
                        if j == i {
                            assert(s@[j] == b);
                        }
                    }
                }
            }
        }
        acc = acc | b;
        i = i + 1;
    }
    proof {
        assert((acc < 0x80u8) == is_ascii(x)) by {
            if acc < 0x80u8 {
                assert forall|j: int| 0 <= j < x.len() implies #[trigger] x[j] < 0x80u8 by {
                    assert(x[j] == s@[lo + j]);
                }
            }
            if is_ascii(x) {
                assert forall|j: int| lo <= j < hi implies #[trigger] s@[j] < 0x80u8 by {
                    assert(x[j - lo] == s@[j]);
                }
            }
        }
    }
    acc < 0x80u8
}

proof fn lemma_word_ascii(w: u64)
    ensures
        (w & 0x8080_8080_8080_8080u64 == 0) == (forall|j: u64| j < 8 ==> #[trigger] byte_of(w, j) < 0x80),
{
    assert((w & 0x8080_8080_8080_8080u64 == 0) == (
        (w >> 0u64) & 0xffu64 < 0x80 && (w >> 8u64) & 0xffu64 < 0x80 && (w >> 16u64) & 0xffu64 < 0x80
            && (w >> 24u64) & 0xffu64 < 0x80 && (w >> 32u64) & 0xffu64 < 0x80 && (w >> 40u64) & 0xffu64 < 0x80
            && (w >> 48u64) & 0xffu64 < 0x80 && (w >> 56u64) & 0xffu64 < 0x80
    )) by (bit_vector);
    if w & 0x8080_8080_8080_8080u64 == 0 {
        assert forall|j: u64| j < 8 implies #[trigger] byte_of(w, j) < 0x80 by {
            if j == 0 {
            } else if j == 1 {
            } else if j == 2 {
            } else if j == 3 {
            } else if j == 4 {
            } else if j == 5 {
            } else if j == 6 {
            } else {
                assert(j == 7);
            }
        }
    } else {
        assert(!(byte_of(w, 0) < 0x80 && byte_of(w, 1) < 0x80 && byte_of(w, 2) < 0x80 && byte_of(w, 3) < 0x80
            && byte_of(w, 4) < 0x80 && byte_of(w, 5) < 0x80 && byte_of(w, 6) < 0x80 && byte_of(w, 7) < 0x80));
    }
}

/// `is_ascii(s[lo .. hi])` for a short range: the high bits of eight-byte words ORed together (the last word
/// overlaps the one before it so that it ends at `hi`); ranges below eight bytes byte by byte.
pub fn ascii_words(s: &[u8], lo: usize, hi: usize) -> (r: bool)
    requires lo <= hi <= s@.len(),
    ensures r == is_ascii(s@.subrange(lo as int, hi as int)),
    no_unwind
{
    if hi - lo < 8 {
        return ascii_fast(s, lo, hi);
    }
    let ghost x = s@.subrange(lo as int, hi as int);
    let hb: u64 = 0x8080_8080_8080_8080u64;
    let mut acc: u64 = 0;
    let mut k: usize = lo;
    proof {
        assert(0u64 & 0x8080_8080_8080_8080u64 == 0) by (bit_vector);
    }
    while 8 <= hi - k
        invariant
            lo <= k <= hi,
            hi <= s@.len(),
            hi - lo >= 8,
            hb == 0x8080_8080_8080_8080u64,
            (acc & hb == 0) == (forall|j: int| lo <= j < k ==> #[trigger] s@[j] < 0x80u8),
        decreases hi - k,
    {
        let w = load8(s, k);
        proof {
            lemma_word_ascii(w);
            assert(((acc | w) & 0x8080_8080_8080_8080u64 == 0) == (acc & 0x8080_8080_8080_8080u64 == 0
                && w & 0x8080_8080_8080_8080u64 == 0)) by (bit_vector);
            assert((forall|j: int| lo <= j < k + 8 ==> #[trigger] s@[j] < 0x80u8) == (
                (forall|j: int| lo <= j < k ==> #[trigger] s@[j] < 0x80u8)
                && (forall|j: u64| j < 8 ==> #[trigger] byte_of(w, j) < 0x80))) by {
                if forall|j: int| lo <= j < k + 8 ==> #[trigger] s@[j] < 0x80u8 {
                    assert forall|j: u64| j < 8 implies #[trigger] byte_of(w, j) < 0x80 by {
                        assert(s@[k + j] < 0x80u8);
                    }
                }
                if (forall|j: int| lo <= j < k ==> #[trigger] s@[j] < 0x80u8)
                    && (forall|j: u64| j < 8 ==> #[trigger] byte_of(w, j) < 0x80) {
                    assert forall|j: int| lo <= j < k + 8 implies #[trigger] s@[j] < 0x80u8 by {
                        if j >= k {
                            assert(byte_of(w, (j - k) as u64) == s@[k + (j - k)] as u64);
                        }
                    }
                }
            }
        }
        acc = acc | w;
        k = k + 8;
    }
    // The last word, ending at `hi` (it overlaps bytes already tested).
    let w = load8(s, hi - 8);
    proof {
        lemma_word_ascii(w);
        assert(((acc | w) & 0x8080_8080_8080_8080u64 == 0) == (acc & 0x8080_8080_8080_8080u64 == 0
            && w & 0x8080_8080_8080_8080u64 == 0)) by (bit_vector);
        let all = (acc | w) & hb == 0;
        if all {
            assert forall|j: int| 0 <= j < x.len() implies #[trigger] x[j] < 0x80u8 by {
                assert(x[j] == s@[lo + j]);
                if lo + j >= k {
                    let d = (lo + j - (hi - 8)) as u64;
                    assert(byte_of(w, d) == s@[(hi - 8) + d] as u64);
                }
            }
        }
        if is_ascii(x) {
            assert forall|j: int| lo <= j < k implies #[trigger] s@[j] < 0x80u8 by {
                assert(x[j - lo] == s@[j]);
            }
            assert forall|j: u64| j < 8 implies #[trigger] byte_of(w, j) < 0x80 by {
                assert(x[(hi - 8 - lo) + j] == s@[(hi - 8) + j]);
            }
        }
    }
    (acc | w) & hb == 0
}

pub fn pkind_exec(b: u8, e: Option<u8>) -> (r: u8)
    ensures r == pkind(b, e),
    no_unwind
{
    let is_esc = match e {
        Some(c) => c == b,
        None => false,
    };
    if is_esc {
        2
    } else if b == 0x25u8 {
        1
    } else if b == 0x5Fu8 {
        2
    } else {
        0
    }
}

/// The end of the plain run of pattern bytes from `q`: the first position at or after `q` whose byte is not plain,
/// with its kind (0 at the pattern's end).
fn plain_end(p: &Vec<u8>, e: Option<u8>, q: usize) -> (r: (usize, u8))
    requires q <= p@.len(),
    ensures
        q <= r.0 <= p@.len(),
        forall|j: int| q <= j < r.0 ==> pkind(#[trigger] p@[j], e) == 0,
        r.0 == p@.len() ==> r.1 == 0,
        r.0 < p@.len() ==> r.1 == pkind(p@[r.0 as int], e) && r.1 != 0,
    no_unwind
{
    let pl = p.len();
    let mut j = q;
    while j < pl
        invariant
            q <= j <= pl,
            pl == p@.len(),
            forall|jj: int| q <= jj < j ==> pkind(#[trigger] p@[jj], e) == 0,
        decreases pl - j,
    {
        let k = pkind_exec(p[j], e);
        if k != 0 {
            return (j, k);
        }
        j = j + 1;
    }
    (pl, 0)
}

fn eq_at(s: &[u8], at: usize, p: &Vec<u8>, q: usize, m: usize, hi: usize) -> (r: bool)
    requires
        at + m <= hi,
        hi <= s@.len(),
        q + m <= p@.len(),
    ensures
        r == bytes_at(s@, at as int, p@, q as int, m as int),
    no_unwind
{
    let _pl = p.len();
    let mut j: usize = 0;
    while j < m
        invariant
            j <= m,
            _pl == p@.len(),
            at + m <= hi,
            hi <= s@.len(),
            q + m <= p@.len(),
            bytes_at(s@, at as int, p@, q as int, j as int),
        decreases m - j,
    {
        if s[at + j] != p[q + j] {
            return false;
        }
        proof {
            assert forall|jj: int| 0 <= jj < j + 1 implies #[trigger] s@[at + jj] == p@[q + jj] by {
                if jj < j {
                    assert(s@[at + jj] == p@[q + jj]);
                }
            }
        }
        j = j + 1;
    }
    true
}

pub proof fn lemma_bytes_range(s: Seq<u8>, lo: int, n: int, k: int, p: Seq<u8>, q: int, m: int)
    requires
        0 <= lo,
        lo + n <= s.len(),
        0 <= k,
        k + m <= n,
    ensures
        bytes_at(s.subrange(lo, lo + n), k, p, q, m) == bytes_at(s, lo + k, p, q, m),
{
    let x = s.subrange(lo, lo + n);
    if bytes_at(x, k, p, q, m) {
        assert forall|j: int| 0 <= j < m implies #[trigger] s[lo + k + j] == p[q + j] by {
            assert(x[k + j] == s[lo + k + j]);
        }
    }
    if bytes_at(s, lo + k, p, q, m) {
        assert forall|j: int| 0 <= j < m implies #[trigger] x[k + j] == p[q + j] by {
            assert(x[k + j] == s[lo + k + j]);
        }
    }
}

/// The byte `b` may be one of the needle bytes recorded in the bit sets `w0` (bytes below 64) and `w1` (bytes
/// 64 .. 128); a byte from 128 on always may.
pub open spec fn maybe_in(w0: u64, w1: u64, b: u8) -> bool {
    if b < 64u8 {
        (w0 >> (b as u64)) & 1u64 == 1u64
    } else if b < 128u8 {
        (w1 >> ((b - 64) as u64)) & 1u64 == 1u64
    } else {
        true
    }
}

proof fn lemma_bit_set(w: u64, s: u64, t: u64)
    requires
        s < 64,
        t < 64,
    ensures
        ((w >> t) & 1u64 == 1u64 || s == t) ==> (((w | (1u64 << s)) >> t) & 1u64 == 1u64),
{
    assert(((w >> t) & 1u64 == 1u64 || s == t) ==> (((w | (1u64 << s)) >> t) & 1u64 == 1u64)) by (bit_vector)
        requires s < 64, t < 64;
}

/// `maybe_in(w0, w1, b)` as a bit (1: may be in), without branches: the word by a select, the high bit of `b` ORed in.
fn maybe_bit(w0: u64, w1: u64, b: u8) -> (r: u64)
    ensures
        r <= 1,
        (r == 1) == maybe_in(w0, w1, b),
    no_unwind
{
    let w = if b < 64u8 { w0 } else { w1 };
    let sh = (b & 63u8) as u64;
    let hi = (b >> 7u8) as u64;
    proof {
        assert((b & 63u8) < 64u8) by (bit_vector);
        assert((b >> 7u8) <= 1u8) by (bit_vector);
    }
    let bit = ((w >> sh) & 1u64) | hi;
    proof {
        assert((((w >> sh) & 1u64) | hi) <= 1u64) by (bit_vector) requires hi <= 1u64;
        if b < 64u8 {
            assert((b & 63u8) == b && (b >> 7u8) == 0u8) by (bit_vector) requires b < 64u8;
            assert((((w0 >> (b as u64)) & 1u64) | 0u64) == ((w0 >> (b as u64)) & 1u64)) by (bit_vector);
        } else if b < 128u8 {
            assert((b & 63u8) == b - 64u8 && (b >> 7u8) == 0u8) by (bit_vector) requires 64u8 <= b < 128u8;
            assert((((w1 >> ((b - 64u8) as u64)) & 1u64) | 0u64) == ((w1 >> ((b - 64u8) as u64)) & 1u64)) by (bit_vector);
        } else {
            assert((b >> 7u8) == 1u8) by (bit_vector) requires 128u8 <= b;
            assert((((w >> sh) & 1u64) | 1u64) == 1u64) by (bit_vector);
        }
    }
    bit
}

fn needle_bits(p: &Vec<u8>, q: usize, m: usize) -> (r: (u64, u64))
    requires q + m <= p@.len(),
    ensures forall|j: int| 0 <= j < m ==> maybe_in(r.0, r.1, #[trigger] p@[q + j]),
    no_unwind
{
    let _pl = p.len();
    let mut w0: u64 = 0;
    let mut w1: u64 = 0;
    let mut j: usize = 0;
    while j < m
        invariant
            j <= m,
            q + m <= p@.len(),
            _pl == p@.len(),
            forall|jj: int| 0 <= jj < j ==> maybe_in(w0, w1, #[trigger] p@[q + jj]),
        decreases m - j,
    {
        let b = p[q + j];
        let ghost v0 = w0;
        let ghost v1 = w1;
        if b < 64u8 {
            w0 = w0 | (1u64 << (b as u64));
        } else if b < 128u8 {
            w1 = w1 | (1u64 << ((b - 64) as u64));
        }
        proof {
            assert forall|jj: int| 0 <= jj < j + 1 implies maybe_in(w0, w1, #[trigger] p@[q + jj]) by {
                let c = p@[q + jj];
                if jj < j {
                    assert(maybe_in(v0, v1, c));
                }
                if c < 64u8 && b < 64u8 {
                    lemma_bit_set(v0, b as u64, c as u64);
                } else if 64u8 <= c < 128u8 && 64u8 <= b < 128u8 {
                    lemma_bit_set(v1, (b - 64) as u64, (c - 64) as u64);
                }
            }
        }
        j = j + 1;
    }
    (w0, w1)
}

pub open spec fn byte_of(x: u64, j: u64) -> u64 {
    (x >> (8 * j)) & 0xffu64
}

proof fn lemma_word_bytes(b0: u64, b1: u64, b2: u64, b3: u64, b4: u64, b5: u64, b6: u64, b7: u64, r: u64)
    requires
        b0 < 256 && b1 < 256 && b2 < 256 && b3 < 256 && b4 < 256 && b5 < 256 && b6 < 256 && b7 < 256,
        r == b0 | (b1 << 8u64) | (b2 << 16u64) | (b3 << 24u64) | (b4 << 32u64) | (b5 << 40u64) | (b6 << 48u64)
            | (b7 << 56u64),
    ensures
        byte_of(r, 0) == b0 && byte_of(r, 1) == b1 && byte_of(r, 2) == b2 && byte_of(r, 3) == b3,
        byte_of(r, 4) == b4 && byte_of(r, 5) == b5 && byte_of(r, 6) == b6 && byte_of(r, 7) == b7,
{
    assert(
        (r >> 0u64) & 0xffu64 == b0 && (r >> 8u64) & 0xffu64 == b1 && (r >> 16u64) & 0xffu64 == b2
            && (r >> 24u64) & 0xffu64 == b3 && (r >> 32u64) & 0xffu64 == b4 && (r >> 40u64) & 0xffu64 == b5
            && (r >> 48u64) & 0xffu64 == b6 && (r >> 56u64) & 0xffu64 == b7
    ) by (bit_vector)
        requires
            b0 < 256 && b1 < 256 && b2 < 256 && b3 < 256 && b4 < 256 && b5 < 256 && b6 < 256 && b7 < 256,
            r == b0 | (b1 << 8u64) | (b2 << 16u64) | (b3 << 24u64) | (b4 << 32u64) | (b5 << 40u64)
                | (b6 << 48u64) | (b7 << 56u64);
}

/// The little-endian word of the bytes `s[at .. at + 8]`, read as one load: the subslice of length 8 (two
/// `split_at`, which have `no_unwind` specifications) lets the compiler drop the per-byte bounds checks and merge the
/// eight byte reads.
fn load8(s: &[u8], at: usize) -> (r: u64)
    requires at + 8 <= s@.len(),
    ensures forall|j: u64| j < 8 ==> #[trigger] byte_of(r, j) == s@[at + j] as u64,
    no_unwind
{
    let (_, tail) = s.split_at(at);
    let (w, _) = tail.split_at(8);
    proof {
        assert(w@ =~= s@.subrange(at as int, at + 8));
    }
    let b0 = w[0] as u64;
    let b1 = w[1] as u64;
    let b2 = w[2] as u64;
    let b3 = w[3] as u64;
    let b4 = w[4] as u64;
    let b5 = w[5] as u64;
    let b6 = w[6] as u64;
    let b7 = w[7] as u64;
    let r = b0 | (b1 << 8u64) | (b2 << 16u64) | (b3 << 24u64) | (b4 << 32u64) | (b5 << 40u64) | (b6 << 48u64)
        | (b7 << 56u64);
    proof {
        lemma_word_bytes(b0, b1, b2, b3, b4, b5, b6, b7, r);
        assert forall|j: u64| j < 8 implies #[trigger] byte_of(r, j) == s@[at + j] as u64 by {
            assert(w@[j as int] == s@[at + j]);
            if j == 0 {
            } else if j == 1 {
            } else if j == 2 {
            } else if j == 3 {
            } else if j == 4 {
            } else if j == 5 {
            } else if j == 6 {
            } else {
                assert(j == 7);
            }
        }
    }
    r
}

/// The byte `c` repeated in all eight bytes of a word.
pub open spec fn bcast(c: u64) -> u64 {
    c | (c << 8u64) | (c << 16u64) | (c << 24u64) | (c << 32u64) | (c << 40u64) | (c << 48u64) | (c << 56u64)
}

fn bcast_exec(c: u64) -> (r: u64)
    ensures r == bcast(c),
    no_unwind
{
    c | (c << 8u64) | (c << 16u64) | (c << 24u64) | (c << 32u64) | (c << 40u64) | (c << 48u64) | (c << 56u64)
}

/// The candidate mask of three words against three bytes: zero only when no byte position `j` has byte `j` of
/// `x`, `u`, `y` equal to `c`, `o`, `e` (the high bit of each zero byte of `(x ^ c..) | (u ^ o..) | (y ^ e..)`, exact
/// since the per-byte sum cannot carry).
pub open spec fn cand_mask(x: u64, u: u64, y: u64, bc: u64, bo: u64, be: u64) -> u64 {
    let d = (x ^ bc) | (u ^ bo) | (y ^ be);
    ((((d & 0x7f7f_7f7f_7f7f_7f7fu64) + 0x7f7f_7f7f_7f7f_7f7fu64) as u64) | d) & 0x8080_8080_8080_8080u64
        ^ 0x8080_8080_8080_8080u64
}

proof fn lemma_cand_zero(x: u64, u: u64, y: u64, c: u64, o: u64, e: u64)
    requires
        c < 256,
        o < 256,
        e < 256,
        cand_mask(x, u, y, bcast(c), bcast(o), bcast(e)) == 0,
    ensures
        forall|j: u64| j < 8 ==> #[trigger] byte_of(x, j) != c || byte_of(u, j) != o || byte_of(y, j) != e,
{
    let bc = bcast(c);
    let bo = bcast(o);
    let be = bcast(e);
    assert(
        ((((((x ^ bc) | (u ^ bo) | (y ^ be)) & 0x7f7f_7f7f_7f7f_7f7fu64) + 0x7f7f_7f7f_7f7f_7f7fu64) as u64)
            | ((x ^ bc) | (u ^ bo) | (y ^ be))) & 0x8080_8080_8080_8080u64 ^ 0x8080_8080_8080_8080u64 == 0
        ==> (((x >> 0u64) & 0xffu64) != c || ((u >> 0u64) & 0xffu64) != o || ((y >> 0u64) & 0xffu64) != e)
            && (((x >> 8u64) & 0xffu64) != c || ((u >> 8u64) & 0xffu64) != o || ((y >> 8u64) & 0xffu64) != e)
            && (((x >> 16u64) & 0xffu64) != c || ((u >> 16u64) & 0xffu64) != o || ((y >> 16u64) & 0xffu64) != e)
            && (((x >> 24u64) & 0xffu64) != c || ((u >> 24u64) & 0xffu64) != o || ((y >> 24u64) & 0xffu64) != e)
            && (((x >> 32u64) & 0xffu64) != c || ((u >> 32u64) & 0xffu64) != o || ((y >> 32u64) & 0xffu64) != e)
            && (((x >> 40u64) & 0xffu64) != c || ((u >> 40u64) & 0xffu64) != o || ((y >> 40u64) & 0xffu64) != e)
            && (((x >> 48u64) & 0xffu64) != c || ((u >> 48u64) & 0xffu64) != o || ((y >> 48u64) & 0xffu64) != e)
            && (((x >> 56u64) & 0xffu64) != c || ((u >> 56u64) & 0xffu64) != o || ((y >> 56u64) & 0xffu64) != e)
    ) by (bit_vector)
        requires
            c < 256,
            o < 256,
            e < 256,
            bc == c | (c << 8u64) | (c << 16u64) | (c << 24u64) | (c << 32u64) | (c << 40u64) | (c << 48u64)
                | (c << 56u64),
            bo == o | (o << 8u64) | (o << 16u64) | (o << 24u64) | (o << 32u64) | (o << 40u64) | (o << 48u64)
                | (o << 56u64),
            be == e | (e << 8u64) | (e << 16u64) | (e << 24u64) | (e << 32u64) | (e << 40u64) | (e << 48u64)
                | (e << 56u64);
    assert forall|j: u64| j < 8 implies #[trigger] byte_of(x, j) != c || byte_of(u, j) != o || byte_of(y, j) != e by {
        if j == 0 {
        } else if j == 1 {
        } else if j == 2 {
        } else if j == 3 {
        } else if j == 4 {
        } else if j == 5 {
        } else if j == 6 {
        } else {
            assert(j == 7);
        }
    }
}

fn cand_exec(x: u64, u: u64, y: u64, bc: u64, bo: u64, be: u64) -> (r: u64)
    ensures r == cand_mask(x, u, y, bc, bo, be),
    no_unwind
{
    let d = (x ^ bc) | (u ^ bo) | (y ^ be);
    proof {
        assert((d & 0x7f7f_7f7f_7f7f_7f7fu64) <= 0x7f7f_7f7f_7f7f_7f7fu64) by (bit_vector);
    }
    (((d & 0x7f7f_7f7f_7f7f_7f7fu64) + 0x7f7f_7f7f_7f7f_7f7fu64) | d) & 0x8080_8080_8080_8080u64
        ^ 0x8080_8080_8080_8080u64
}

/// The 64 bytes `s[at .. at + 64]` as a slice of known length (two `split_at`, `no_unwind`), so that indexing it
/// by a counter below 64 needs no bounds check.
fn block64(s: &[u8], at: usize) -> (r: &[u8])
    requires at + 64 <= s@.len(),
    ensures r@ == s@.subrange(at as int, at + 64),
    no_unwind
{
    let (_, tail) = s.split_at(at);
    let (w, _) = tail.split_at(64);
    proof {
        assert(w@ =~= s@.subrange(at as int, at + 64));
    }
    w
}

/// Some `j < 64` has `a[j] == c`, `b[j] == o` and `d[j] == e`: a reduction without an early exit over three
/// blocks of known length (the compiler turns it into a few vector compares).
fn block_any(a: &[u8], b: &[u8], d: &[u8], c: u8, o: u8, e: u8) -> (r: bool)
    requires
        a@.len() == 64,
        b@.len() == 64,
        d@.len() == 64,
    ensures
        !r ==> forall|j: int| 0 <= j < 64 ==> !(#[trigger] a@[j] == c && b@[j] == o && d@[j] == e),
    no_unwind
{
    let mut acc: u8 = 0;
    let mut j: usize = 0;
    while j < 64
        invariant
            j <= 64,
            a@.len() == 64,
            b@.len() == 64,
            d@.len() == 64,
            acc == 0 ==> forall|jj: int| 0 <= jj < j ==> !(#[trigger] a@[jj] == c && b@[jj] == o && d@[jj] == e),
        decreases 64 - j,
    {
        let t = (a[j] ^ c) | (b[j] ^ o) | (d[j] ^ e);
        let z: u8 = if t == 0u8 { 1 } else { 0 };
        proof {
            let x = a@[j as int];
            let y = b@[j as int];
            let w = d@[j as int];
            assert(((x ^ c) | (y ^ o) | (w ^ e)) == 0u8 <==> (x == c && y == o && w == e)) by (bit_vector);
            assert((acc | z) == 0u8 ==> acc == 0u8 && z == 0u8) by (bit_vector);
        }
        acc = acc | z;
        j = j + 1;
    }
    acc != 0
}

/// The starts `k .. k + cnt` (those whose window fits the text) tested one by one: the first holding the needle
/// `p[q .. q + m]`, or none.
fn scan_starts(s: &[u8], lo: usize, n: usize, p: &Vec<u8>, q: usize, m: usize, k: usize, cnt: usize, hi: usize)
    -> (r: Option<usize>)
    requires
        lo + n == hi,
        hi <= s@.len(),
        q + m <= p@.len(),
        1 <= m,
        k + m <= n,
    ensures
        match r {
            Some(kk) => k <= kk < k + cnt && kk + m <= n && bytes_at(s@, lo + kk, p@, q as int, m as int)
                && forall|x: int| k <= x < kk ==> !#[trigger] bytes_at(s@, lo + x, p@, q as int, m as int),
            None => forall|x: int| k <= x < k + cnt && x + m <= n ==> !#[trigger] bytes_at(s@, lo + x, p@, q as int, m as int),
        },
    no_unwind
{
    let _pl = p.len();
    let c0 = p[q];
    let last = n - m;
    let mut j: usize = 0;
    while j < cnt
        invariant
            k <= last,
            last + m == n,
            lo + n == hi,
            hi <= s@.len(),
            q + m <= p@.len(),
            _pl == p@.len(),
            1 <= m,
            c0 == p@[q as int],
            forall|x: int| k <= x < k + j && x + m <= n ==> !#[trigger] bytes_at(s@, lo + x, p@, q as int, m as int),
        decreases cnt - j,
    {
        if j > last - k {
            return None;
        }
        let kk = k + j;
        if s[lo + kk] == c0 {
            if eq_at(s, lo + kk, p, q, m, hi) {
                return Some(kk);
            }
        } else {
            proof {
                assert(s@[lo + kk + 0] != p@[q + 0]);
            }
        }
        j = j + 1;
    }
    None
}

/// The needle's bytes tested at three offsets of a window: its first byte, the next one (`o1`, adjacent bytes are a
/// far rarer candidate than single ones) and its last; broadcast into words for the word steps.
pub open spec fn probe_ok(p: Seq<u8>, q: int, m: int, o1: int, c0: u8, c1: u8, cl: u8, bc: u64, bo: u64, be: u64) -> bool {
    &&& 0 <= o1 < m
    &&& c0 == p[q]
    &&& c1 == p[q + o1]
    &&& cl == p[q + m - 1]
    &&& bc == bcast(c0 as u64)
    &&& bo == bcast(c1 as u64)
    &&& be == bcast(cl as u64)
}

/// The starts `k .. k + 8` (those whose window fits the text) by one word step: the words at the three probe
/// offsets; a candidate step tests its starts one by one.
fn word_step(s: &[u8], lo: usize, n: usize, p: &Vec<u8>, q: usize, m: usize, k: usize, hi: usize, o1: usize,
    c0: u8, c1: u8, cl: u8, bc: u64, bo: u64, be: u64) -> (r: Option<usize>)
    requires
        lo + n == hi,
        hi <= s@.len(),
        q + m <= p@.len(),
        1 <= m,
        k + m <= n,
        lo + k + m + 7 <= s@.len(),
        probe_ok(p@, q as int, m as int, o1 as int, c0, c1, cl, bc, bo, be),
    ensures
        match r {
            Some(kk) => k <= kk < k + 8 && kk + m <= n && bytes_at(s@, lo + kk, p@, q as int, m as int)
                && forall|x: int| k <= x < kk ==> !#[trigger] bytes_at(s@, lo + x, p@, q as int, m as int),
            None => forall|x: int| k <= x < k + 8 && x + m <= n ==> !#[trigger] bytes_at(s@, lo + x, p@, q as int, m as int),
        },
    no_unwind
{
    let at = lo + k;
    let x = load8(s, at);
    let u = load8(s, at + o1);
    let y = load8(s, at + (m - 1));
    let z = cand_exec(x, u, y, bc, bo, be);
    if z != 0 {
        return scan_starts(s, lo, n, p, q, m, k, 8, hi);
    }
    proof {
        lemma_cand_zero(x, u, y, c0 as u64, c1 as u64, cl as u64);
        assert forall|kk: int| k <= kk < k + 8 && kk + m <= n implies
            !#[trigger] bytes_at(s@, lo + kk, p@, q as int, m as int) by {
            let j = (kk - k) as u64;
            assert(byte_of(x, j) == s@[at + j] as u64);
            assert(byte_of(u, j) == s@[at + o1 + j] as u64);
            assert(byte_of(y, j) == s@[at + (m - 1) + j] as u64);
            if bytes_at(s@, lo + kk, p@, q as int, m as int) {
                assert(s@[lo + kk + 0] == p@[q + 0]);
                assert(s@[lo + kk + o1] == p@[q + o1]);
                assert(s@[lo + kk + (m - 1)] == p@[q + (m - 1)]);
            }
        }
    }
    None
}

/// The leftmost `k` in `[i, n - m]` where the text `s[lo .. lo + n]` holds the pattern bytes `p[q .. q + m]`
/// (`m >= 1`). Sixty-four window starts per step while the blocks fit in the text: the 64-byte blocks at the three
/// probe offsets of the windows against the needle's bytes there (vector compares; a candidate block goes on by
/// word steps); then eight starts per word step while the words fit in the slice. The rest by `find_tail`.
pub fn find_plain(s: &[u8], lo: usize, n: usize, p: &Vec<u8>, q: usize, m: usize, i: usize, hi: usize, w0: u64, w1: u64)
    -> (r: Option<usize>)
    requires
        forall|j: int| 0 <= j < m ==> maybe_in(w0, w1, #[trigger] p@[q + j]),
        lo + n == hi,
        hi <= s@.len(),
        q + m <= p@.len(),
        1 <= m,
        i <= n,
    ensures
        match r {
            Some(k) => i <= k && k + m <= n && bytes_at(s@, lo + k, p@, q as int, m as int)
                && forall|kk: int| i <= kk < k ==> !#[trigger] bytes_at(s@, lo + kk, p@, q as int, m as int),
            None => forall|kk: int| i <= kk && kk + m <= n ==> !#[trigger] bytes_at(s@, lo + kk, p@, q as int, m as int),
        },
    no_unwind
{
    if m > n - i {
        return None;
    }
    let _pl = p.len();
    let c0 = p[q];
    let cl = p[q + (m - 1)];
    let o1: usize = if m >= 2 { 1 } else { 0 };
    let c1 = p[q + o1];
    let last = n - m;
    // `ext`: seven bytes after the text are in the slice too, so the words of every start up to `last` can be read
    // (the starts past `last` of the final step are ignored); else the words stay inside the text.
    let ext = hi <= usize::MAX - 7 && match s.split_at_checked(hi + 7) {
        Some(_) => true,
        None => false,
    };
    let bc: u64 = bcast_exec(c0 as u64);
    let bo: u64 = bcast_exec(c1 as u64);
    let be: u64 = bcast_exec(cl as u64);
    let mut k = i;
    while k <= last && 63 <= last - k
        invariant
            i <= k,
            last + m == n,
            lo + n == hi,
            hi <= s@.len(),
            q + m <= p@.len(),
            1 <= m,
            probe_ok(p@, q as int, m as int, o1 as int, c0, c1, cl, bc, bo, be),
            forall|kk: int| i <= kk < k && kk + m <= n ==> !#[trigger] bytes_at(s@, lo + kk, p@, q as int, m as int),
        decreases last + 1 - k,
    {
        let at = lo + k;
        let ba = block64(s, at);
        let bu = block64(s, at + o1);
        let bb = block64(s, at + (m - 1));
        if block_any(ba, bu, bb, c0, c1, cl) {
            // A candidate block: its eight word steps.
            let mut t: usize = 0;
            while t < 64
                invariant
                    i <= k,
                    k + 63 <= last,
                    last + m == n,
                    lo + n == hi,
                    hi <= s@.len(),
                    q + m <= p@.len(),
                    1 <= m,
                    t <= 64,
                    t % 8 == 0,
                    probe_ok(p@, q as int, m as int, o1 as int, c0, c1, cl, bc, bo, be),
                    forall|kk: int| i <= kk < k + t && kk + m <= n ==> !#[trigger] bytes_at(s@, lo + kk, p@, q as int, m as int),
                decreases 64 - t,
            {
                match word_step(s, lo, n, p, q, m, k + t, hi, o1, c0, c1, cl, bc, bo, be) {
                    Some(kk) => {
                        return Some(kk);
                    },
                    None => {},
                }
                t = t + 8;
            }
        } else {
            proof {
                assert forall|kk: int| k <= kk < k + 64 && kk + m <= n implies
                    !#[trigger] bytes_at(s@, lo + kk, p@, q as int, m as int) by {
                    let j = kk - k;
                    assert(ba@[j] == s@[at + j]);
                    assert(bu@[j] == s@[at + o1 + j]);
                    assert(bb@[j] == s@[at + (m - 1) + j]);
                    if bytes_at(s@, lo + kk, p@, q as int, m as int) {
                        assert(s@[lo + kk + 0] == p@[q + 0]);
                        assert(s@[lo + kk + o1] == p@[q + o1]);
                        assert(s@[lo + kk + (m - 1)] == p@[q + (m - 1)]);
                    }
                }
            }
        }
        k = k + 64;
    }
    while k <= last && (ext || 7 <= last - k)
        invariant
            i <= k,
            last + m == n,
            lo + n == hi,
            hi <= s@.len(),
            ext ==> hi + 7 <= s@.len(),
            q + m <= p@.len(),
            1 <= m,
            probe_ok(p@, q as int, m as int, o1 as int, c0, c1, cl, bc, bo, be),
            forall|kk: int| i <= kk < k && kk + m <= n ==> !#[trigger] bytes_at(s@, lo + kk, p@, q as int, m as int),
        decreases last + 1 - k,
    {
        match word_step(s, lo, n, p, q, m, k, hi, o1, c0, c1, cl, bc, bo, be) {
            Some(kk) => {
                return Some(kk);
            },
            None => {},
        }
        if last - k < 8 {
            return None;
        }
        k = k + 8;
    }
    if k > last {
        return None;
    }
    find_tail(s, lo, n, p, q, m, i, k, hi, w0, w1)
}

/// `find_plain` from the start `k0` on (the starts `i .. k0` hold no occurrence), one start at a time. The last
/// byte of each window is read first: when it is no needle byte, no window covering it matches and the search moves
/// `m` positions on; otherwise the first byte is tested before the full comparison.
fn find_tail(s: &[u8], lo: usize, n: usize, p: &Vec<u8>, q: usize, m: usize, i: usize, k0: usize, hi: usize, w0: u64, w1: u64)
    -> (r: Option<usize>)
    requires
        forall|j: int| 0 <= j < m ==> maybe_in(w0, w1, #[trigger] p@[q + j]),
        lo + n == hi,
        hi <= s@.len(),
        q + m <= p@.len(),
        1 <= m,
        i <= k0,
        k0 + m <= n,
        forall|kk: int| i <= kk < k0 ==> !#[trigger] bytes_at(s@, lo + kk, p@, q as int, m as int),
    ensures
        match r {
            Some(k) => i <= k && k + m <= n && bytes_at(s@, lo + k, p@, q as int, m as int)
                && forall|kk: int| i <= kk < k ==> !#[trigger] bytes_at(s@, lo + kk, p@, q as int, m as int),
            None => forall|kk: int| i <= kk && kk + m <= n ==> !#[trigger] bytes_at(s@, lo + kk, p@, q as int, m as int),
        },
    no_unwind
{
    let c0 = p[q];
    let last = n - m;
    let mut k = k0;
    while k <= last
        invariant
            i <= k,
            last + m == n,
            lo + n == hi,
            hi <= s@.len(),
            q + m <= p@.len(),
            1 <= m,
            c0 == p@[q as int],
            forall|j: int| 0 <= j < m ==> maybe_in(w0, w1, #[trigger] p@[q + j]),
            forall|kk: int| i <= kk < k ==> !#[trigger] bytes_at(s@, lo + kk, p@, q as int, m as int),
        decreases last + 1 - k,
    {
        let at = lo + k;
        let b = s[at + (m - 1)];
        let first: u64 = if s[at] == c0 { 1 } else { 0 };
        let mi = maybe_bit(w0, w1, b);
        // A candidate: the last byte may be a needle byte and the first byte is the needle's first (no branch on
        // either alone).
        if (mi & first) != 0 {
            if eq_at(s, at, p, q, m, hi) {
                return Some(k);
            }
        }
        proof {
            assert((mi & first) != 0 <==> (mi == 1 && first == 1)) by (bit_vector) requires mi <= 1, first <= 1;
            if first == 0 {
                assert(s@[at + 0] != p@[q + 0]);
            }
        }
        // Not a needle byte: no window covering it matches, move `m` positions on; else one.
        let step = if mi == 0 { m } else { 1 };
        proof {
            assert forall|kk: int| i <= kk < k + step implies !#[trigger] bytes_at(s@, lo + kk, p@, q as int, m as int) by {
                if kk >= k && bytes_at(s@, lo + kk, p@, q as int, m as int) {
                    if mi == 0 {
                        let j = k + m - 1 - kk;
                        assert(s@[lo + kk + j] == p@[q + j]);
                        assert(maybe_in(w0, w1, p@[q + j]));
                    } else {
                        assert(kk == k);
                    }
                }
            }
        }
        if last - k < step {
            return None;
        }
        k = k + step;
    }
    None
}

/// `ls(byte_chars(s[lo .. hi]), ptoks(p, e, 0), 0)` for a pattern of plain bytes and `%` (`None`: the pattern has a
/// `_` or the escape character).
pub fn like_plain(s: &[u8], lo: usize, hi: usize, p: &Vec<u8>, e: Option<u8>) -> (r: Option<bool>)
    requires lo <= hi <= s@.len(),
    ensures r matches Some(b) ==> b == ls(byte_chars(s@.subrange(lo as int, hi as int)), ptoks(p@, e, 0), 0),
    no_unwind
{
    let ghost x = s@.subrange(lo as int, hi as int);
    let ghost t = byte_chars(x);
    let n = hi - lo;
    let pl = p.len();
    // The first segment, anchored at the start.
    let (q0, k0) = plain_end(p, e, 0);
    if k0 == 2 {
        return None;
    }
    let m0 = q0;
    proof {
        assert(t.len() == n);
        lemma_plain_seg(x, p@, e, 0, q0 as int);
        lemma_seg_split(t, ptoks(p@, e, 0), 0);
    }
    if m0 > n {
        return Some(false);
    }
    let first = eq_at(s, lo, p, 0, m0, hi);
    proof {
        lemma_bytes_range(s@, lo as int, n as int, 0, p@, 0, m0 as int);
        assert(seg_ok(t, ptoks(p@, e, 0), 0) == first);
    }
    if !first {
        return Some(false);
    }
    if q0 >= pl {
        proof {
            lemma_toks_end(p@, e);
            lemma_ls_step(t, ptoks(p@, e, q0 as int), m0 as int);
        }
        return Some(m0 == n);
    }
    proof {
        let r0 = ptoks(p@, e, q0 as int);
        lemma_tok_any(p@, e, q0 as int);
        lemma_any_from(t, r0, m0 as int);
    }
    let mut i = m0;
    let mut q = q0 + 1;
    loop
        invariant
            i <= n,
            q <= pl,
            n == hi - lo,
            lo <= hi <= s@.len(),
            pl == p@.len(),
            x == s@.subrange(lo as int, hi as int),
            t == byte_chars(x),
            t.len() == n,
            lsf(t, ptoks(p@, e, q as int), i as int) == ls(t, ptoks(p@, e, 0), 0),
        decreases pl - q,
    {
        let ghost cur = ptoks(p@, e, q as int);
        if q >= pl {
            proof {
                lemma_toks_end(p@, e);
                lemma_lsf_empty(t, cur, i as int);
            }
            return Some(true);
        }
        let (qe, kd) = plain_end(p, e, q);
        if kd == 2 {
            return None;
        }
        if qe == q {
            // A `%` (a run of them): dropped from the search.
            proof {
                lemma_tok_any(p@, e, q as int);
                lemma_lsf_any(t, cur, i as int);
            }
            q = q + 1;
        } else {
            let m = qe - q;
            proof {
                lemma_plain_seg(x, p@, e, q as int, qe as int);
            }
            if qe >= pl {
                // The last segment, anchored at the end.
                proof {
                    lemma_toks_end(p@, e);
                    lemma_lsf_last(t, cur, i as int);
                }
                if m > n - i {
                    return Some(false);
                }
                let b = eq_at(s, lo + (n - m), p, q, m, hi);
                proof {
                    lemma_bytes_range(s@, lo as int, n as int, (n - m) as int, p@, q as int, m as int);
                }
                return Some(b);
            }
            // A middle segment: its leftmost occurrence.
            let (w0, w1) = needle_bits(p, q, m);
            match find_plain(s, lo, n, p, q, m, i, hi, w0, w1) {
                None => {
                    proof {
                        assert forall|k: int| i <= k && k + seg_len(cur) <= t.len() implies !#[trigger] seg_ok(t, cur, k) by {
                            lemma_bytes_range(s@, lo as int, n as int, k, p@, q as int, m as int);
                            assert(!bytes_at(s@, lo + k, p@, q as int, m as int));
                        }
                        lemma_lsf_none(t, cur, i as int);
                    }
                    return Some(false);
                },
                Some(k) => {
                    proof {
                        lemma_bytes_range(s@, lo as int, n as int, k as int, p@, q as int, m as int);
                        assert forall|kk: int| i <= kk < k implies !#[trigger] seg_ok(t, cur, kk) by {
                            lemma_bytes_range(s@, lo as int, n as int, kk, p@, q as int, m as int);
                            assert(!bytes_at(s@, lo + kk, p@, q as int, m as int));
                        }
                        lemma_tok_any(p@, e, qe as int);
                        lemma_lsf_leftmost(t, cur, i as int, k as int);
                    }
                    i = k + m;
                    q = qe + 1;
                },
            }
        }
    }
}

/// The plain runs of a pattern, by start position: `ends[q]` is the end of the run from `q` (as `plain_end`),
/// `kinds[q]` the kind of the byte there (0 at the pattern's end), `b0[q]`, `b1[q]` the run's needle bit sets.
pub struct PrePat {
    pub ends: Vec<usize>,
    pub kinds: Vec<u8>,
    pub b0: Vec<u64>,
    pub b1: Vec<u64>,
}

pub open spec fn pre_ok(pp: PrePat, p: Seq<u8>, e: Option<u8>) -> bool {
    &&& pp.ends@.len() == p.len()
    &&& pp.kinds@.len() == p.len()
    &&& pp.b0@.len() == p.len()
    &&& pp.b1@.len() == p.len()
    &&& forall|q: int| #![trigger pp.ends@[q]] 0 <= q < p.len() ==> {
        &&& q <= pp.ends@[q] <= p.len()
        &&& (forall|j: int| q <= j < pp.ends@[q] ==> pkind(#[trigger] p[j], e) == 0)
        &&& (pp.ends@[q] == p.len() ==> pp.kinds@[q] == 0)
        &&& (pp.ends@[q] < p.len() ==> pp.kinds@[q] == pkind(p[pp.ends@[q] as int], e) && pp.kinds@[q] != 0)
        &&& (forall|j: int| 0 <= j < pp.ends@[q] - q ==> maybe_in(pp.b0@[q], pp.b1@[q], #[trigger] p[q + j]))
    }
}

/// The run table of a pattern (calling thread).
pub fn pre_compile(p: &Vec<u8>, e: Option<u8>) -> (pp: PrePat)
    ensures pre_ok(pp, p@, e),
{
    let pl = p.len();
    let mut ends: Vec<usize> = Vec::new();
    let mut kinds: Vec<u8> = Vec::new();
    let mut b0: Vec<u64> = Vec::new();
    let mut b1: Vec<u64> = Vec::new();
    let mut q: usize = 0;
    while q < pl
        invariant
            pl == p@.len(),
            q <= pl,
            ends@.len() == q,
            kinds@.len() == q,
            b0@.len() == q,
            b1@.len() == q,
            forall|x: int| #![trigger ends@[x]] 0 <= x < q ==> {
                &&& x <= ends@[x] <= p@.len()
                &&& (forall|j: int| x <= j < ends@[x] ==> pkind(#[trigger] p@[j], e) == 0)
                &&& (ends@[x] == p@.len() ==> kinds@[x] == 0)
                &&& (ends@[x] < p@.len() ==> kinds@[x] == pkind(p@[ends@[x] as int], e) && kinds@[x] != 0)
                &&& (forall|j: int| 0 <= j < ends@[x] - x ==> maybe_in(b0@[x], b1@[x], #[trigger] p@[x + j]))
            },
        decreases pl - q,
    {
        let (qe, kd) = plain_end(p, e, q);
        let (w0, w1) = needle_bits(p, q, qe - q);
        let ghost e0 = ends@;
        let ghost k0 = kinds@;
        let ghost c0 = b0@;
        let ghost c1 = b1@;
        ends.push(qe);
        kinds.push(kd);
        b0.push(w0);
        b1.push(w1);
        proof {
            assert forall|x: int| #![trigger ends@[x]] 0 <= x < q + 1 implies {
                &&& x <= ends@[x] <= p@.len()
                &&& (forall|j: int| x <= j < ends@[x] ==> pkind(#[trigger] p@[j], e) == 0)
                &&& (ends@[x] == p@.len() ==> kinds@[x] == 0)
                &&& (ends@[x] < p@.len() ==> kinds@[x] == pkind(p@[ends@[x] as int], e) && kinds@[x] != 0)
                &&& (forall|j: int| 0 <= j < ends@[x] - x ==> maybe_in(b0@[x], b1@[x], #[trigger] p@[x + j]))
            } by {
                if x < q {
                    assert(ends@[x] == e0[x] && kinds@[x] == k0[x] && b0@[x] == c0[x] && b1@[x] == c1[x]);
                }
            }
        }
        q = q + 1;
    }
    PrePat { ends, kinds, b0, b1 }
}

/// The run `p[hq .. hq + hm]` (`hm >= 1`) of the table is the pattern's first segment after only `%` bytes, and it
/// ends at a `%` or at the pattern's end: a text without it does not match.
pub open spec fn hint_ok(pp: PrePat, p: Seq<u8>, e: Option<u8>, hq: int, hm: int) -> bool {
    &&& 1 <= hm
    &&& 0 <= hq < p.len()
    &&& pp.ends@[hq] == hq + hm
    &&& pp.kinds@[hq] != 2
    &&& forall|j: int| 0 <= j < hq ==> pkind(#[trigger] p[j], e) == 1
}

/// The run of a pattern searched across a whole block of texts (`hint_ok`; `(true, hq, hm)`), or none.
pub fn hint_run(pp: &PrePat, Ghost(p): Ghost<Seq<u8>>, Ghost(e): Ghost<Option<u8>>) -> (r: (bool, usize, usize))
    requires pre_ok(*pp, p, e),
    ensures
        r.0 ==> hint_ok(*pp, p, e, r.1 as int, r.2 as int),
    no_unwind
{
    let pl = pp.ends.len();
    let mut q: usize = 0;
    while q < pl
        invariant
            pre_ok(*pp, p, e),
            pl == p.len(),
            q <= pl,
            forall|j: int| 0 <= j < q ==> pkind(#[trigger] p[j], e) == 1,
        decreases pl - q,
    {
        let qe = pp.ends[q];
        let kd = pp.kinds[q];
        proof {
            assert(q <= pp.ends@[q as int] <= p.len());
        }
        if qe > q {
            if kd == 2 {
                return (false, 0, 0);
            }
            return (true, q, qe - q);
        }
        if kd != 1 {
            return (false, 0, 0);
        }
        q = q + 1;
    }
    (false, 0, 0)
}

proof fn lemma_lsf_pcts(t: Seq<Seq<u8>>, p: Seq<u8>, e: Option<u8>, q: int, hq: int)
    requires
        0 <= q <= hq <= p.len(),
        forall|j: int| 0 <= j < hq ==> pkind(#[trigger] p[j], e) == 1,
    ensures
        lsf(t, ptoks(p, e, q), 0) == lsf(t, ptoks(p, e, hq), 0),
    decreases hq - q,
{
    if q < hq {
        lemma_tok_any(p, e, q);
        lemma_lsf_any(t, ptoks(p, e, q), 0);
        lemma_lsf_pcts(t, p, e, q + 1, hq);
    }
}

pub proof fn lemma_hint_false(lp: LikePattern, pp: PrePat, hq: int, hm: int, x: Seq<u8>)
    requires
        like_pattern_wf(lp),
        pre_ok(pp, lp.pat@, lp.esc),
        hint_ok(pp, lp.pat@, lp.esc, hq, hm),
        is_ascii(x),
        forall|k: int| 0 <= k && k + hm <= x.len() ==> !#[trigger] bytes_at(x, k, lp.pat@, hq, hm),
    ensures
        !like_truth(lp, x),
{
    let p = lp.pat@;
    let e = lp.esc;
    let t = byte_chars(x);
    assert(t.len() == x.len());
    assert(hq <= pp.ends@[hq] <= p.len());
    let qe = hq + hm;
    assert(qe == p.len() || pkind(p[qe], e) == 1);
    lemma_plain_seg(x, p, e, hq, qe);
    let cur = ptoks(p, e, hq);
    if hq == 0 {
        lemma_seg_split(t, cur, 0);
        assert(!seg_ok(t, cur, 0));
    } else {
        lemma_tok_any(p, e, 0);
        lemma_any_from(t, ptoks(p, e, 0), 0);
        lemma_lsf_pcts(t, p, e, 1, hq);
        assert forall|k: int| 0 <= k && k + seg_len(cur) <= t.len() implies !#[trigger] seg_ok(t, cur, k) by {
            assert(!bytes_at(x, k, p, hq, hm));
        }
        lemma_lsf_none(t, cur, 0);
    }
    assert(!ls(t, ptoks(p, e, 0), 0));
    lemma_like_core(x, p, e, false);
}

/// `like_plain` with the pattern's runs and needle bit sets read from a table built once (`pre_compile`).
fn like_pre(pp: &PrePat, s: &[u8], lo: usize, hi: usize, p: &Vec<u8>, e: Option<u8>, hint: bool, hq: usize, hm: usize)
    -> (r: Option<bool>)
    requires
        lo <= hi <= s@.len(),
        pre_ok(*pp, p@, e),
        hint ==> hq + hm <= p@.len()
            && forall|k: int| 0 <= k && k + hm <= hi - lo ==> !#[trigger] bytes_at(s@, lo + k, p@, hq as int, hm as int),
    ensures r matches Some(b) ==> b == ls(byte_chars(s@.subrange(lo as int, hi as int)), ptoks(p@, e, 0), 0),
    no_unwind
{
    let ghost x = s@.subrange(lo as int, hi as int);
    let ghost t = byte_chars(x);
    let n = hi - lo;
    let pl = p.len();
    // The first segment, anchored at the start.
    let (q0, k0) = if pl == 0 {
        (0, 0)
    } else {
        proof {
            assert(0 <= pp.ends@[0] <= p@.len());
        }
        (pp.ends[0], pp.kinds[0])
    };
    if k0 == 2 {
        return None;
    }
    let m0 = q0;
    proof {
        assert(t.len() == n);
        lemma_plain_seg(x, p@, e, 0, q0 as int);
        lemma_seg_split(t, ptoks(p@, e, 0), 0);
    }
    if m0 > n {
        return Some(false);
    }
    // The hint: the run is nowhere in the text, in particular not at the start.
    let first = if hint && hq == 0 && hm == m0 {
        proof {
            assert(!bytes_at(s@, lo + 0, p@, 0, m0 as int));
        }
        false
    } else {
        eq_at(s, lo, p, 0, m0, hi)
    };
    proof {
        lemma_bytes_range(s@, lo as int, n as int, 0, p@, 0, m0 as int);
        assert(seg_ok(t, ptoks(p@, e, 0), 0) == first);
    }
    if !first {
        return Some(false);
    }
    if q0 >= pl {
        proof {
            lemma_toks_end(p@, e);
            lemma_ls_step(t, ptoks(p@, e, q0 as int), m0 as int);
        }
        return Some(m0 == n);
    }
    proof {
        let r0 = ptoks(p@, e, q0 as int);
        lemma_tok_any(p@, e, q0 as int);
        lemma_any_from(t, r0, m0 as int);
    }
    let mut i = m0;
    let mut q = q0 + 1;
    loop
        invariant
            i <= n,
            q <= pl,
            n == hi - lo,
            lo <= hi <= s@.len(),
            pl == p@.len(),
            pre_ok(*pp, p@, e),
            hint ==> hq + hm <= p@.len()
                && forall|k: int| 0 <= k && k + hm <= hi - lo ==> !#[trigger] bytes_at(s@, lo + k, p@, hq as int, hm as int),
            x == s@.subrange(lo as int, hi as int),
            t == byte_chars(x),
            t.len() == n,
            lsf(t, ptoks(p@, e, q as int), i as int) == ls(t, ptoks(p@, e, 0), 0),
        decreases pl - q,
    {
        let ghost cur = ptoks(p@, e, q as int);
        if q >= pl {
            proof {
                lemma_toks_end(p@, e);
                lemma_lsf_empty(t, cur, i as int);
            }
            return Some(true);
        }
        proof {
            assert(q <= pp.ends@[q as int] <= p@.len());
        }
        let qe = pp.ends[q];
        let kd = pp.kinds[q];
        if kd == 2 {
            return None;
        }
        if qe == q {
            // A `%` (a run of them): dropped from the search.
            proof {
                lemma_tok_any(p@, e, q as int);
                lemma_lsf_any(t, cur, i as int);
            }
            q = q + 1;
        } else {
            let m = qe - q;
            proof {
                lemma_plain_seg(x, p@, e, q as int, qe as int);
            }
            if qe >= pl {
                // The last segment, anchored at the end.
                proof {
                    lemma_toks_end(p@, e);
                    lemma_lsf_last(t, cur, i as int);
                }
                if m > n - i {
                    return Some(false);
                }
                let b = if hint && q == hq && m == hm {
                    proof {
                        assert(!bytes_at(s@, lo + (n - m), p@, q as int, m as int));
                    }
                    false
                } else {
                    eq_at(s, lo + (n - m), p, q, m, hi)
                };
                proof {
                    lemma_bytes_range(s@, lo as int, n as int, (n - m) as int, p@, q as int, m as int);
                }
                return Some(b);
            }
            // A middle segment: its leftmost occurrence.
            let w0 = pp.b0[q];
            let w1 = pp.b1[q];
            let found = if hint && q == hq && m == hm {
                // The hint: the run is nowhere in the text.
                None
            } else {
                find_plain(s, lo, n, p, q, m, i, hi, w0, w1)
            };
            match found {
                None => {
                    proof {
                        assert forall|k: int| i <= k && k + seg_len(cur) <= t.len() implies !#[trigger] seg_ok(t, cur, k) by {
                            lemma_bytes_range(s@, lo as int, n as int, k, p@, q as int, m as int);
                            assert(!bytes_at(s@, lo + k, p@, q as int, m as int));
                        }
                        lemma_lsf_none(t, cur, i as int);
                    }
                    return Some(false);
                },
                Some(k) => {
                    proof {
                        lemma_bytes_range(s@, lo as int, n as int, k as int, p@, q as int, m as int);
                        assert forall|kk: int| i <= kk < k implies !#[trigger] seg_ok(t, cur, kk) by {
                            lemma_bytes_range(s@, lo as int, n as int, kk, p@, q as int, m as int);
                            assert(!bytes_at(s@, lo + kk, p@, q as int, m as int));
                        }
                        lemma_tok_any(p@, e, qe as int);
                        lemma_lsf_leftmost(t, cur, i as int, k as int);
                    }
                    i = k + m;
                    q = qe + 1;
                },
            }
        }
    }
}

/// `like_range` on a range already known to be ASCII, with the pattern's run table (`pre_compile`).
pub fn like_ascii_pre(lp: &LikePattern, pp: &PrePat, s: &[u8], lo: usize, hi: usize, hint: bool, hq: usize, hm: usize)
    -> (r: Option<bool>)
    requires
        like_pattern_wf(*lp),
        pre_ok(*pp, lp.pat@, lp.esc),
        hint ==> hq + hm <= lp.pat@.len()
            && forall|k: int| 0 <= k && k + hm <= hi - lo ==> !#[trigger] bytes_at(s@, lo + k, lp.pat@, hq as int, hm as int),
        lo <= hi <= s@.len(),
        is_ascii(s@.subrange(lo as int, hi as int)),
    ensures
        r matches Some(x) ==> x == like_truth(*lp, s@.subrange(lo as int, hi as int)),
    no_unwind
{
    match like_pre(pp, s, lo, hi, &lp.pat, lp.esc, hint, hq, hm) {
        Some(b) => {
            proof {
                lemma_like_core(s@.subrange(lo as int, hi as int), lp.pat@, lp.esc, b);
            }
            Some(b)
        },
        None => like_range(lp, s, lo, hi),
    }
}

/// PostgreSQL's LIKE truth of the text `s[lo .. hi]` against a checked pattern, without allocation and without
/// unwinding (usable in worker bodies); `None` when the range is not ASCII. Patterns without `_` and escape
/// characters go to `literal_like_matcher::like_plain` (word-at-a-time segment search), the others to `like_core`.
pub fn like_range(lp: &LikePattern, s: &[u8], lo: usize, hi: usize) -> (r: Option<bool>)
    requires
        like_pattern_wf(*lp),
        lo <= hi <= s@.len(),
    ensures
        r matches Some(x) ==> x == like_truth(*lp, s@.subrange(lo as int, hi as int)),
    no_unwind
{
    // Short texts by words, long ones by the vectorized byte loop.
    let asc = if hi - lo < 128 { ascii_words(s, lo, hi) } else { ascii_fast(s, lo, hi) };
    if !asc {
        return None;
    }
    // Patterns of plain bytes and `%`: the word-scanning matcher of `literal_like_matcher`.
    let b = match like_plain(s, lo, hi, &lp.pat, lp.esc) {
        Some(b) => {
            proof {
                assert(range_chars(s@, lo as int, hi as int) == byte_chars(s@.subrange(lo as int, hi as int)));
            }
            b
        },
        None => like_core(s, lo, hi, &lp.pat, lp.esc),
    };
    proof {
        lemma_like_core(s@.subrange(lo as int, hi as int), lp.pat@, lp.esc, b);
    }
    Some(b)
}

} // verus!
