//! `s LIKE p` (escape backslash) for any pattern without a dangling escape, as a byte-level dynamic program over
//! the pattern's tokens (`dp_match`), valid for text whose characters are its bytes: ASCII text, and the proxy text
//! of any other text (`proxy`: one byte per character, `0x80` for a character that is not one ASCII byte) when every
//! literal of the pattern is one ASCII byte (`lemma_like_proxy`). The pattern is read into tokens once (`byte_toks`):
//! kind 0 a one-byte literal, 1 a literal of another length (it matches no ASCII character), 2 `_`, 3 `%`.
//! A text that matches holds the bytes of the pattern's longest run of one-byte literals (`lemma_run_bytes`, any
//! text), found by a word-at-a-time search (`find_sub_w`); under `%run%` the run found decides (`lemma_contains`,
//! `lemma_contains_at`).
//!
//! Meaning: with no dangling escape, `LIKE` never raises and is the standard matching `like_std` of the text's
//! characters (`bridge::fns::like::lemma_like_mt_std`, `lemma_like_general`). The program fills `like_std(t, p, i, j)`
//! row by row from `i = n` down to `0`, each row from `j = m` down to `0`, straight from its definition; its cost is
//! (text length + 1) x (tokens + 1), whatever the pattern.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::chars::*;
use crate::spec::fns::like::*;
use crate::exec::fns::like::*;
use crate::bridge::fns::like::{no_dangling, lemma_like_mt_std};
use crate::agent::common::like_prefix::{backslash, lemma_chars_ascii, lemma_chars_append};
use crate::agent::common::bitset::{bit, lemma_first_bit, lemma_clear_lowest};
use crate::agent::common::tz::tz64;

verus! {

/// The characters of an ASCII text: one per byte.
pub open spec fn asc(b: Seq<u8>) -> Seq<Seq<u8>> { Seq::new(b.len(), |i: int| seq![b[i]]) }

/// The byte tokens `kind[0..m]`, `byte[0..m]` are the tokens `p`.
pub open spec fn btoks_ok(kind: Seq<u8>, byte: Seq<u8>, m: int, p: Seq<LikeTok>) -> bool {
    &&& kind.len() == m && byte.len() == m && p.len() == m
    &&& forall|j: int| 0 <= j < m ==> match #[trigger] p[j] {
        LikeTok::Lit(c) => (kind[j] == 0 && c == seq![byte[j]]) || (kind[j] == 1 && c.len() != 1),
        LikeTok::One => kind[j] == 2,
        LikeTok::Any => kind[j] == 3,
        LikeTok::Dangling => false,
    }
}

/// The byte tokens of `toks`; `None` when a token is a dangling escape.
pub fn byte_toks(toks: &Vec<ETok>) -> (r: Option<(Vec<u8>, Vec<u8>)>)
    ensures r matches Some(x) ==> btoks_ok(x.0@, x.1@, toks@.len() as int, view_toks(toks@)),
{
    let ghost p = view_toks(toks@);
    let m = toks.len();
    let mut kind: Vec<u8> = Vec::with_capacity(m);
    let mut byte: Vec<u8> = Vec::with_capacity(m);
    let mut j: usize = 0;
    while j < m
        invariant
            j <= m, m == toks@.len(), p == view_toks(toks@), kind@.len() == j, byte@.len() == j,
            forall|k: int| 0 <= k < j ==> match #[trigger] p[k] {
                LikeTok::Lit(c) => (kind@[k] == 0 && c == seq![byte@[k]]) || (kind@[k] == 1 && c.len() != 1),
                LikeTok::One => kind@[k] == 2,
                LikeTok::Any => kind@[k] == 3,
                LikeTok::Dangling => false,
            },
        decreases m - j,
    {
        match &toks[j] {
            ETok::Lit(c) => {
                if c.len() == 1 {
                    kind.push(0);
                    byte.push(c[0]);
                    proof { assert(c@ =~= seq![c@[0]]); }
                } else {
                    kind.push(1);
                    byte.push(0);
                }
            },
            ETok::One => { kind.push(2); byte.push(0); },
            ETok::Any => { kind.push(3); byte.push(0); },
            ETok::Dangling => { return None; },
        }
        proof { assert(p[j as int] == view_tok(toks@[j as int])); }
        j = j + 1;
    }
    Some((kind, byte))
}

/// With no dangling escape, `s LIKE pat` (escape backslash) is the standard matching of the characters.
pub proof fn lemma_like_general(s: Seq<u8>, pat: Seq<u8>, p: Seq<LikeTok>)
    requires p == like_tokens(chars(pat), Some(backslash()), 0), no_dangling(p),
    ensures like_value(Val::Text(s), Val::Text(pat), Val::Text(backslash())) == Ok::<Val, SqlError>(Val::Bool(like_std(chars(s), p, 0, 0))),
{
    lemma_chars_ascii(backslash());
    assert(chars(backslash()) =~= seq![seq![0x5Cu8]]);
    assert(escape_of(chars(backslash())) == Some(backslash()));
    lemma_like_mt_std(chars(s), p);
}

/// `like_std` over the text `t[i..]` at a literal of one byte.
proof fn lemma_lit_byte(t: Seq<u8>, c: Seq<u8>, b: u8, i: int)
    requires 0 <= i < t.len(), c == seq![b],
    ensures (asc(t)[i] == c) == (t[i] == b),
{
    if t[i] == b { assert(asc(t)[i] =~= c); } else { assert(asc(t)[i][0] != c[0]); }
}

/// Whether the ASCII text `bytes[s..e]` matches the tokens `p` (`no_unwind`), with two scratch rows of `m + 1`.
pub fn dp_match(bytes: &[u8], s: usize, e: usize, kind: &Vec<u8>, byte: &Vec<u8>, m: usize, cur: &mut Vec<bool>,
    nxt: &mut Vec<bool>, Ghost(p): Ghost<Seq<LikeTok>>) -> (r: bool)
    requires
        s <= e <= bytes@.len(), btoks_ok(kind@, byte@, m as int, p), m < usize::MAX,
        old(cur)@.len() > m, old(nxt)@.len() > m,
    ensures
        final(cur)@.len() == old(cur)@.len(), final(nxt)@.len() == old(nxt)@.len(),
        r == like_std(asc(bytes@.subrange(s as int, e as int)), p, 0, 0),
    no_unwind
{
    let ghost tb = bytes@.subrange(s as int, e as int);
    let ghost t = asc(tb);
    let n = e - s;
    let mut i = n;
    let mut first = true;
    loop
        invariant
            s <= e <= bytes@.len(), btoks_ok(kind@, byte@, m as int, p), m < usize::MAX, n == e - s,
            tb == bytes@.subrange(s as int, e as int), t == asc(tb), t.len() == n,
            cur@.len() == old(cur)@.len(), nxt@.len() == old(nxt)@.len(), cur@.len() > m, nxt@.len() > m,
            i <= n, first == (i == n),
            !first ==> forall|k: int| 0 <= k <= m ==> #[trigger] nxt@[k] == like_std(t, p, i + 1, k),
        decreases i,
    {
        // row i
        cur[m] = i == n;
        let mut j = m;
        while j > 0
            invariant
                s <= e <= bytes@.len(), btoks_ok(kind@, byte@, m as int, p), m < usize::MAX, n == e - s,
                tb == bytes@.subrange(s as int, e as int), t == asc(tb), t.len() == n,
                cur@.len() == old(cur)@.len(), nxt@.len() == old(nxt)@.len(), cur@.len() > m, nxt@.len() > m,
                i <= n, first == (i == n), j <= m,
                !first ==> forall|k: int| 0 <= k <= m ==> #[trigger] nxt@[k] == like_std(t, p, i + 1, k),
                forall|k: int| j <= k <= m ==> #[trigger] cur@[k] == like_std(t, p, i as int, k),
            decreases j,
        {
            let jj = j - 1;
            let k = kind[jj];
            let v = if k == 0 {
                proof {
                    match p[jj as int] { LikeTok::Lit(c) => { if i < n { lemma_lit_byte(tb, c, byte@[jj as int], i as int); } }, _ => {} }
                }
                !first && bytes[s + i] == byte[jj] && nxt[j]
            } else if k == 1 {
                proof {
                    match p[jj as int] { LikeTok::Lit(c) => { if i < n { assert(t[i as int].len() == 1); } }, _ => {} }
                }
                false
            } else if k == 2 {
                !first && nxt[j]
            } else {
                cur[j] || (!first && nxt[jj])
            };
            proof {
                assert(like_std(t, p, i as int, jj as int) == v);
            }
            cur[jj] = v;
            j = jj;
        }
        if i == 0 {
            proof { assert(tb =~= bytes@.subrange(s as int, e as int)); }
            return cur[0];
        }
        // the row becomes the next row
        let mut x: usize = 0;
        while x <= m
            invariant
                x <= m + 1, m < usize::MAX, cur@.len() == old(cur)@.len(), cur@.len() > m, nxt@.len() == old(nxt)@.len(), nxt@.len() > m,
                forall|k: int| 0 <= k <= m ==> #[trigger] cur@[k] == like_std(t, p, i as int, k),
                forall|k: int| 0 <= k < x ==> #[trigger] nxt@[k] == cur@[k],
            decreases m + 1 - x,
        {
            nxt[x] = cur[x];
            x = x + 1;
        }
        i = i - 1;
        first = false;
    }
}

// ------------------------------------------------------------------------------------------------ proxy text

/// The proxy byte of a character: the byte of a one-byte ASCII character, else `0x80`, which no ASCII literal
/// matches.
pub open spec fn pxb(c: Seq<u8>) -> u8 { if c.len() == 1 && c[0] < 0x80u8 { c[0] } else { 0x80u8 } }

/// The proxy text of the characters `t`: one byte per character.
pub open spec fn proxy(t: Seq<Seq<u8>>) -> Seq<u8> { Seq::new(t.len(), |k: int| pxb(t[k])) }

/// Every literal token is one ASCII byte.
pub open spec fn lits_ascii(kind: Seq<u8>, byte: Seq<u8>, m: int) -> bool {
    forall|j: int| 0 <= j < m ==> #[trigger] kind[j] != 1 && (kind[j] == 0 ==> byte[j] < 0x80u8)
}

/// Whether every literal token is one ASCII byte.
pub fn lits_ascii_exec(kind: &Vec<u8>, byte: &Vec<u8>, m: usize) -> (r: bool)
    requires kind@.len() == m, byte@.len() == m,
    ensures r == lits_ascii(kind@, byte@, m as int),
{
    let mut j: usize = 0;
    while j < m
        invariant kind@.len() == m, byte@.len() == m, j <= m,
            forall|k: int| 0 <= k < j ==> #[trigger] kind@[k] != 1 && (kind@[k] == 0 ==> byte@[k] < 0x80u8),
        decreases m - j,
    {
        if kind[j] == 1 || (kind[j] == 0 && byte[j] >= 0x80u8) {
            return false;
        }
        j = j + 1;
    }
    true
}

/// With one-byte ASCII literals only, a text matches exactly when its proxy does: a literal `b` equals a character
/// exactly when it equals the character's proxy byte, and `_` and `%` count characters only.
pub proof fn lemma_like_proxy(t: Seq<Seq<u8>>, p: Seq<LikeTok>, kind: Seq<u8>, byte: Seq<u8>, m: int, i: int, j: int)
    requires btoks_ok(kind, byte, m, p), lits_ascii(kind, byte, m),
    ensures like_std(t, p, i, j) == like_std(asc(proxy(t)), p, i, j),
    decreases (t.len() - i) + (p.len() - j),
{
    let u = asc(proxy(t));
    assert(u.len() == t.len());
    if i < 0 || i > t.len() || j < 0 {
    } else if j >= p.len() {
    } else {
        match p[j] {
            LikeTok::Lit(c) => {
                if i < t.len() {
                    assert(kind[j] != 1);
                    assert(kind[j] == 0 && c == seq![byte[j]]);
                    let b = byte[j];
                    assert(b < 0x80u8);
                    assert(u[i] == seq![pxb(t[i])]);
                    if t[i] == c {
                        assert(t[i].len() == 1 && t[i][0] == b);
                        assert(u[i] =~= c);
                    }
                    if u[i] == c {
                        assert(seq![pxb(t[i])][0] == c[0]);
                        assert(pxb(t[i]) == b);
                        assert(t[i].len() == 1 && t[i][0] == b);
                        assert(t[i] =~= c);
                    }
                    lemma_like_proxy(t, p, kind, byte, m, i + 1, j + 1);
                }
            },
            LikeTok::One => {
                if i < t.len() {
                    lemma_like_proxy(t, p, kind, byte, m, i + 1, j + 1);
                }
            },
            LikeTok::Any => {
                lemma_like_proxy(t, p, kind, byte, m, i, j + 1);
                if i < t.len() {
                    lemma_like_proxy(t, p, kind, byte, m, i + 1, j);
                }
            },
            LikeTok::Dangling => {},
        }
    }
}

/// The proxy of the characters of `bytes[s..e]`, written into `q` (its old content is dropped), in one pass: a
/// continuation byte extends the last character (whose proxy becomes `0x80`), any other byte starts one.
pub fn proxy_of(bytes: &[u8], s: usize, e: usize, q: &mut Vec<u8>)
    requires s <= e <= bytes@.len(),
    ensures final(q)@ == proxy(chars(bytes@.subrange(s as int, e as int))),
{
    q.clear();
    let mut x = s;
    proof {
        assert(bytes@.subrange(s as int, s as int) =~= Seq::<u8>::empty());
        assert(q@ =~= proxy(chars(bytes@.subrange(s as int, s as int))));
    }
    while x < e
        invariant s <= x <= e <= bytes@.len(), q@ == proxy(chars(bytes@.subrange(s as int, x as int))),
        decreases e - x,
    {
        let b = bytes[x];
        let ghost a = bytes@.subrange(s as int, x as int);
        let ghost a2 = bytes@.subrange(s as int, x as int + 1);
        let ghost cs = chars(a);
        let ghost q0 = q@;
        proof {
            assert(a2.drop_last() =~= a);
            assert(a2.last() == b);
            lemma_chars_nonempty(a);
        }
        if 0x80u8 <= b && b < 0xC0u8 && q.len() > 0 {
            let l = q.len() - 1;
            q.set(l, 0x80u8);
            proof {
                let r = cs.drop_last().push(cs.last().push(b));
                assert(chars(a2) == r);
                assert(cs.last() == cs[cs.len() - 1]);
                assert(cs.last().len() > 0);
                assert(r[r.len() - 1].len() > 1);
                assert(q@ =~= proxy(r)) by {
                    assert forall|k: int| 0 <= k < r.len() implies q@[k] == #[trigger] pxb(r[k]) by {
                        if k < r.len() - 1 { assert(r[k] == cs[k]); assert(q@[k] == q0[k]); }
                    }
                }
            }
        } else {
            let pb = if b < 0x80u8 { b } else { 0x80u8 };
            q.push(pb);
            proof {
                let r = cs.push(seq![b]);
                assert(chars(a2) == r);
                assert(pxb(seq![b]) == pb);
                assert(q@ =~= proxy(r)) by {
                    assert forall|k: int| 0 <= k < r.len() implies q@[k] == #[trigger] pxb(r[k]) by {
                        if k < r.len() - 1 { assert(r[k] == cs[k]); assert(q@[k] == q0[k]); }
                    }
                }
            }
        }
        x = x + 1;
    }
}

// ------------------------------------------------------------------------------------------------ literal runs

/// `w` occurs in `b` at position `x`.
pub open spec fn occurs_at(b: Seq<u8>, w: Seq<u8>, x: int) -> bool {
    forall|d: int| 0 <= d < w.len() ==> b[x + d] == #[trigger] w[d]
}

/// The 8 bytes `bytes[i .. i + 8]` as one little-endian word (one load once the slice's length is known).
#[inline(always)]
pub fn load8(bytes: &[u8], i: usize) -> (w: u64)
    requires i + 8 <= bytes@.len(), i + 8 <= usize::MAX,
    ensures
        bytes@[i as int] as u64 == w & 0xffu64,
        bytes@[i + 1] as u64 == (w >> 8u64) & 0xffu64,
        bytes@[i + 2] as u64 == (w >> 16u64) & 0xffu64,
        bytes@[i + 3] as u64 == (w >> 24u64) & 0xffu64,
        bytes@[i + 4] as u64 == (w >> 32u64) & 0xffu64,
        bytes@[i + 5] as u64 == (w >> 40u64) & 0xffu64,
        bytes@[i + 6] as u64 == (w >> 48u64) & 0xffu64,
        bytes@[i + 7] as u64 == (w >> 56u64) & 0xffu64,
{
    let s = vstd::slice::slice_subrange(bytes, i, i + 8);
    let s0 = s[0] as u64;
    let s1 = s[1] as u64;
    let s2 = s[2] as u64;
    let s3 = s[3] as u64;
    let s4 = s[4] as u64;
    let s5 = s[5] as u64;
    let s6 = s[6] as u64;
    let s7 = s[7] as u64;
    let w = s0 | s1 << 8u64 | s2 << 16u64 | s3 << 24u64 | s4 << 32u64 | s5 << 40u64 | s6 << 48u64 | s7 << 56u64;
    proof {
        assert((s0 < 256 && s1 < 256 && s2 < 256 && s3 < 256 && s4 < 256 && s5 < 256 && s6 < 256 && s7 < 256
            && w == s0 | s1 << 8u64 | s2 << 16u64 | s3 << 24u64 | s4 << 32u64 | s5 << 40u64 | s6 << 48u64 | s7 << 56u64) ==>
            (s0 == w & 0xffu64 && s1 == (w >> 8u64) & 0xffu64 && s2 == (w >> 16u64) & 0xffu64 && s3 == (w >> 24u64) & 0xffu64
            && s4 == (w >> 32u64) & 0xffu64 && s5 == (w >> 40u64) & 0xffu64 && s6 == (w >> 48u64) & 0xffu64
            && s7 == (w >> 56u64) & 0xffu64)) by (bit_vector);
        assert(s@[0] == bytes@[i as int] && s@[1] == bytes@[i + 1] && s@[2] == bytes@[i + 2] && s@[3] == bytes@[i + 3]);
        assert(s@[4] == bytes@[i + 4] && s@[5] == bytes@[i + 5] && s@[6] == bytes@[i + 6] && s@[7] == bytes@[i + 7]);
    }
    w
}

/// `f` in each byte of a word.
pub open spec fn spread(f: u64) -> u64 {
    f | f << 8u64 | f << 16u64 | f << 24u64 | f << 32u64 | f << 40u64 | f << 48u64 | f << 56u64
}

/// The high bit of each byte of `w` that equals `f` (`ff == spread(f)`), every other bit clear: no carry crosses
/// a byte, since `(v & 0x7f) + 0x7f` is at most `0xfe`.
pub open spec fn eqmask(w: u64, ff: u64) -> u64 {
    !(((w ^ ff) & 0x7f7f7f7f7f7f7f7fu64).wrapping_add(0x7f7f7f7f7f7f7f7fu64) | (w ^ ff)) & 0x8080808080808080u64
}

/// Byte `k` of `w` equals `f` exactly when bit `8 k + 7` of `eqmask(w, spread(f))` is set.
pub proof fn lemma_eqmask(w: u64, f: u64)
    requires f < 256,
    ensures
        (eqmask(w, spread(f)) & 0x80u64 != 0) == (w & 0xffu64 == f),
        (eqmask(w, spread(f)) & 0x8000u64 != 0) == ((w >> 8u64) & 0xffu64 == f),
        (eqmask(w, spread(f)) & 0x800000u64 != 0) == ((w >> 16u64) & 0xffu64 == f),
        (eqmask(w, spread(f)) & 0x80000000u64 != 0) == ((w >> 24u64) & 0xffu64 == f),
        (eqmask(w, spread(f)) & 0x8000000000u64 != 0) == ((w >> 32u64) & 0xffu64 == f),
        (eqmask(w, spread(f)) & 0x800000000000u64 != 0) == ((w >> 40u64) & 0xffu64 == f),
        (eqmask(w, spread(f)) & 0x80000000000000u64 != 0) == ((w >> 48u64) & 0xffu64 == f),
        (eqmask(w, spread(f)) & 0x8000000000000000u64 != 0) == ((w >> 56u64) & 0xffu64 == f),
{
    let ff = spread(f);
    let z = eqmask(w, ff);
    assert(f < 256 && ff == f | f << 8u64 | f << 16u64 | f << 24u64 | f << 32u64 | f << 40u64 | f << 48u64 | f << 56u64
        && z == !(((w ^ ff) & 0x7f7f7f7f7f7f7f7fu64).wrapping_add(0x7f7f7f7f7f7f7f7fu64) | (w ^ ff)) & 0x8080808080808080u64 ==>
        (z & 0x80u64 != 0) == (w & 0xffu64 == f)
        && (z & 0x8000u64 != 0) == ((w >> 8u64) & 0xffu64 == f)
        && (z & 0x800000u64 != 0) == ((w >> 16u64) & 0xffu64 == f)
        && (z & 0x80000000u64 != 0) == ((w >> 24u64) & 0xffu64 == f)) by (bit_vector);
    assert(f < 256 && ff == f | f << 8u64 | f << 16u64 | f << 24u64 | f << 32u64 | f << 40u64 | f << 48u64 | f << 56u64
        && z == !(((w ^ ff) & 0x7f7f7f7f7f7f7f7fu64).wrapping_add(0x7f7f7f7f7f7f7f7fu64) | (w ^ ff)) & 0x8080808080808080u64 ==>
        (z & 0x8000000000u64 != 0) == ((w >> 32u64) & 0xffu64 == f)
        && (z & 0x800000000000u64 != 0) == ((w >> 40u64) & 0xffu64 == f)
        && (z & 0x80000000000000u64 != 0) == ((w >> 48u64) & 0xffu64 == f)
        && (z & 0x8000000000000000u64 != 0) == ((w >> 56u64) & 0xffu64 == f)) by (bit_vector);
}

/// Whether some of the 8 positions `x .. x + 8` holds `f` (`ff == spread(f)`) and, `l - 1` bytes later, `g`
/// (`gg == spread(g)`): `false` only when none does.
#[inline(always)]
fn cand8(bytes: &[u8], x: usize, l: usize, f: u8, g: u8, ff: u64, gg: u64) -> (r: bool)
    requires l >= 1, x + l + 7 <= bytes@.len(), x + l + 7 <= usize::MAX, ff == spread(f as u64), gg == spread(g as u64),
    ensures !r ==> forall|t: int| 0 <= t < 8 ==> !(#[trigger] bytes@[x + t] == f && bytes@[x + t + l - 1] == g),
{
    let w1 = load8(bytes, x);
    let w2 = load8(bytes, x + l - 1);
    let v1 = w1 ^ ff;
    let v2 = w2 ^ gg;
    let m = (!((v1 & 0x7f7f7f7f7f7f7f7fu64).wrapping_add(0x7f7f7f7f7f7f7f7fu64) | v1) & 0x8080808080808080u64)
        & (!((v2 & 0x7f7f7f7f7f7f7f7fu64).wrapping_add(0x7f7f7f7f7f7f7f7fu64) | v2) & 0x8080808080808080u64);
    proof {
        assert(m == eqmask(w1, ff) & eqmask(w2, gg));
        lemma_eqmask(w1, f as u64);
        lemma_eqmask(w2, g as u64);
        let z1 = eqmask(w1, ff);
        let z2 = eqmask(w2, gg);
        if m == 0 {
            assert(z1 & z2 == 0u64 ==> (!(z1 & 0x80u64 != 0 && z2 & 0x80u64 != 0)
                && !(z1 & 0x8000u64 != 0 && z2 & 0x8000u64 != 0)
                && !(z1 & 0x800000u64 != 0 && z2 & 0x800000u64 != 0)
                && !(z1 & 0x80000000u64 != 0 && z2 & 0x80000000u64 != 0)
                && !(z1 & 0x8000000000u64 != 0 && z2 & 0x8000000000u64 != 0)
                && !(z1 & 0x800000000000u64 != 0 && z2 & 0x800000000000u64 != 0)
                && !(z1 & 0x80000000000000u64 != 0 && z2 & 0x80000000000000u64 != 0)
                && !(z1 & 0x8000000000000000u64 != 0 && z2 & 0x8000000000000000u64 != 0))) by (bit_vector);
            let y = x + l - 1;
            assert forall|t: int| 0 <= t < 8 implies !(#[trigger] bytes@[x + t] == f && bytes@[x + t + l - 1] == g) by {
                assert(x + t + l - 1 == y + t);
                if t == 0 {
                    assert(bytes@[x + t] == bytes@[x as int] && bytes@[y + t] == bytes@[y as int]);
                } else if t == 1 {
                    assert(bytes@[x + t] == bytes@[x + 1] && bytes@[y + t] == bytes@[y + 1]);
                } else if t == 2 {
                    assert(bytes@[x + t] == bytes@[x + 2] && bytes@[y + t] == bytes@[y + 2]);
                } else if t == 3 {
                    assert(bytes@[x + t] == bytes@[x + 3] && bytes@[y + t] == bytes@[y + 3]);
                } else if t == 4 {
                    assert(bytes@[x + t] == bytes@[x + 4] && bytes@[y + t] == bytes@[y + 4]);
                } else if t == 5 {
                    assert(bytes@[x + t] == bytes@[x + 5] && bytes@[y + t] == bytes@[y + 5]);
                } else if t == 6 {
                    assert(bytes@[x + t] == bytes@[x + 6] && bytes@[y + t] == bytes@[y + 6]);
                } else {
                    assert(bytes@[x + t] == bytes@[x + 7] && bytes@[y + t] == bytes@[y + 7]);
                }
            }
        }
    }
    m != 0
}

/// Whether some of the 8 positions `x .. x + 8` holds `f`, `o` bytes later `h` and `l - 1` bytes later `g`
/// (`ff`, `hh`, `gg` the bytes spread): `false` only when none does. A third byte makes a candidate block rarer on
/// text of few letters.
#[inline(always)]
fn cand8_3(bytes: &[u8], x: usize, l: usize, o: usize, f: u8, g: u8, h: u8, ff: u64, gg: u64, hh: u64) -> (r: bool)
    requires
        l >= 1, o < l, x + l + 7 <= bytes@.len(), x + l + 7 <= usize::MAX,
        ff == spread(f as u64), gg == spread(g as u64), hh == spread(h as u64),
    ensures
        !r ==> forall|t: int| 0 <= t < 8 ==> !(#[trigger] bytes@[x + t] == f && bytes@[x + t + l - 1] == g && bytes@[x + t + o] == h),
{
    let w1 = load8(bytes, x);
    let w2 = load8(bytes, x + l - 1);
    let w3 = load8(bytes, x + o);
    let v1 = w1 ^ ff;
    let v2 = w2 ^ gg;
    let v3 = w3 ^ hh;
    let m = (!((v1 & 0x7f7f7f7f7f7f7f7fu64).wrapping_add(0x7f7f7f7f7f7f7f7fu64) | v1) & 0x8080808080808080u64)
        & (!((v2 & 0x7f7f7f7f7f7f7f7fu64).wrapping_add(0x7f7f7f7f7f7f7f7fu64) | v2) & 0x8080808080808080u64)
        & (!((v3 & 0x7f7f7f7f7f7f7f7fu64).wrapping_add(0x7f7f7f7f7f7f7f7fu64) | v3) & 0x8080808080808080u64);
    proof {
        assert(m == eqmask(w1, ff) & eqmask(w2, gg) & eqmask(w3, hh));
        lemma_eqmask(w1, f as u64);
        lemma_eqmask(w2, g as u64);
        lemma_eqmask(w3, h as u64);
        let z1 = eqmask(w1, ff);
        let z2 = eqmask(w2, gg);
        let z3 = eqmask(w3, hh);
        if m == 0 {
            assert(z1 & z2 & z3 == 0u64 ==> (!(z1 & 0x80u64 != 0 && z2 & 0x80u64 != 0 && z3 & 0x80u64 != 0)
                && !(z1 & 0x8000u64 != 0 && z2 & 0x8000u64 != 0 && z3 & 0x8000u64 != 0)
                && !(z1 & 0x800000u64 != 0 && z2 & 0x800000u64 != 0 && z3 & 0x800000u64 != 0)
                && !(z1 & 0x80000000u64 != 0 && z2 & 0x80000000u64 != 0 && z3 & 0x80000000u64 != 0)
                && !(z1 & 0x8000000000u64 != 0 && z2 & 0x8000000000u64 != 0 && z3 & 0x8000000000u64 != 0)
                && !(z1 & 0x800000000000u64 != 0 && z2 & 0x800000000000u64 != 0 && z3 & 0x800000000000u64 != 0)
                && !(z1 & 0x80000000000000u64 != 0 && z2 & 0x80000000000000u64 != 0 && z3 & 0x80000000000000u64 != 0)
                && !(z1 & 0x8000000000000000u64 != 0 && z2 & 0x8000000000000000u64 != 0 && z3 & 0x8000000000000000u64 != 0)))
                by (bit_vector);
            let y = x + l - 1;
            let q = x + o;
            assert forall|t: int| 0 <= t < 8 implies !(#[trigger] bytes@[x + t] == f && bytes@[x + t + l - 1] == g && bytes@[x + t + o] == h) by {
                assert(x + t + l - 1 == y + t);
                assert(x + t + o == q + t);
                if t == 0 {
                    assert(bytes@[x + t] == bytes@[x as int] && bytes@[y + t] == bytes@[y as int] && bytes@[q + t] == bytes@[q as int]);
                } else if t == 1 {
                    assert(bytes@[x + t] == bytes@[x + 1] && bytes@[y + t] == bytes@[y + 1] && bytes@[q + t] == bytes@[q + 1]);
                } else if t == 2 {
                    assert(bytes@[x + t] == bytes@[x + 2] && bytes@[y + t] == bytes@[y + 2] && bytes@[q + t] == bytes@[q + 2]);
                } else if t == 3 {
                    assert(bytes@[x + t] == bytes@[x + 3] && bytes@[y + t] == bytes@[y + 3] && bytes@[q + t] == bytes@[q + 3]);
                } else if t == 4 {
                    assert(bytes@[x + t] == bytes@[x + 4] && bytes@[y + t] == bytes@[y + 4] && bytes@[q + t] == bytes@[q + 4]);
                } else if t == 5 {
                    assert(bytes@[x + t] == bytes@[x + 5] && bytes@[y + t] == bytes@[y + 5] && bytes@[q + t] == bytes@[q + 5]);
                } else if t == 6 {
                    assert(bytes@[x + t] == bytes@[x + 6] && bytes@[y + t] == bytes@[y + 6] && bytes@[q + t] == bytes@[q + 6]);
                } else {
                    assert(bytes@[x + t] == bytes@[x + 7] && bytes@[y + t] == bytes@[y + 7] && bytes@[q + t] == bytes@[q + 7]);
                }
            }
        }
    }
    m != 0
}

/// The candidate mask of the 8 positions `x .. x + 8`: bit `8 u + 7` is set exactly when position `x + u` holds `f`,
/// `l - 1` bytes later `g` and, with `use3`, `o` bytes later `h`; every other bit is clear.
#[inline(always)]
fn cand_mask(bytes: &[u8], x: usize, l: usize, o: usize, f: u8, g: u8, h: u8, ff: u64, gg: u64, hh: u64, use3: bool) -> (m: u64)
    requires
        l >= 1, o < l, x + l + 7 <= bytes@.len(), x + l + 7 <= usize::MAX,
        ff == spread(f as u64), gg == spread(g as u64), hh == spread(h as u64),
    ensures
        m & 0x7f7f7f7f7f7f7f7fu64 == 0,
        forall|u: int| 0 <= u < 8 ==> #[trigger] bit(m, (8 * u + 7) as u64)
            == (bytes@[x + u] == f && bytes@[x + u + l - 1] == g && (use3 ==> bytes@[x + u + o] == h)),
{
    let w1 = load8(bytes, x);
    let w2 = load8(bytes, x + l - 1);
    let v1 = w1 ^ ff;
    let v2 = w2 ^ gg;
    let z1 = !((v1 & 0x7f7f7f7f7f7f7f7fu64).wrapping_add(0x7f7f7f7f7f7f7f7fu64) | v1) & 0x8080808080808080u64;
    let z2 = !((v2 & 0x7f7f7f7f7f7f7f7fu64).wrapping_add(0x7f7f7f7f7f7f7f7fu64) | v2) & 0x8080808080808080u64;
    let m2 = z1 & z2;
    proof {
        assert(z1 == eqmask(w1, ff));
        assert(z2 == eqmask(w2, gg));
        lemma_mask_bytes(bytes@, x as int, w1, f, z1);
        lemma_mask_bytes(bytes@, x + l - 1, w2, g, z2);
        assert(z1 & 0x7f7f7f7f7f7f7f7fu64 == 0u64) by (bit_vector)
            requires z1 == !((v1 & 0x7f7f7f7f7f7f7f7fu64).wrapping_add(0x7f7f7f7f7f7f7f7fu64) | v1) & 0x8080808080808080u64;
        assert(m2 & 0x7f7f7f7f7f7f7f7fu64 == 0u64) by (bit_vector) requires m2 == z1 & z2, z1 & 0x7f7f7f7f7f7f7f7fu64 == 0u64;
        assert forall|k: u64| k < 64 implies #[trigger] bit(m2, k) == (bit(z1, k) && bit(z2, k)) by {
            assert(((z1 & z2) >> k) & 1u64 == 1u64 <==> (((z1 >> k) & 1u64 == 1u64) && ((z2 >> k) & 1u64 == 1u64))) by (bit_vector);
        }
        assert forall|u: int| 0 <= u < 8 implies #[trigger] bit(m2, (8 * u + 7) as u64)
            == (bytes@[x + u] == f && bytes@[x + u + l - 1] == g) by {
            assert(bit(z1, (8 * u + 7) as u64) == (bytes@[x + u] == f));
            assert(bit(z2, (8 * u + 7) as u64) == (bytes@[x + l - 1 + u] == g));
        }
    }
    if !use3 {
        return m2;
    }
    let w3 = load8(bytes, x + o);
    let v3 = w3 ^ hh;
    let z3 = !((v3 & 0x7f7f7f7f7f7f7f7fu64).wrapping_add(0x7f7f7f7f7f7f7f7fu64) | v3) & 0x8080808080808080u64;
    let m3 = m2 & z3;
    proof {
        assert(z3 == eqmask(w3, hh));
        lemma_mask_bytes(bytes@, x + o, w3, h, z3);
        assert(m3 & 0x7f7f7f7f7f7f7f7fu64 == 0u64) by (bit_vector) requires m3 == m2 & z3, m2 & 0x7f7f7f7f7f7f7f7fu64 == 0u64;
        assert forall|k: u64| k < 64 implies #[trigger] bit(m3, k) == (bit(m2, k) && bit(z3, k)) by {
            assert(((m2 & z3) >> k) & 1u64 == 1u64 <==> (((m2 >> k) & 1u64 == 1u64) && ((z3 >> k) & 1u64 == 1u64))) by (bit_vector);
        }
        assert forall|u: int| 0 <= u < 8 implies #[trigger] bit(m3, (8 * u + 7) as u64)
            == (bytes@[x + u] == f && bytes@[x + u + l - 1] == g && bytes@[x + u + o] == h) by {
            assert(bit(m2, (8 * u + 7) as u64) == (bytes@[x + u] == f && bytes@[x + u + l - 1] == g));
            assert(bit(z3, (8 * u + 7) as u64) == (bytes@[x + o + u] == h));
        }
    }
    m3
}

/// Two words with the same 8 bytes are equal.
proof fn lemma_bytes_eq(w: u64, v: u64)
    requires
        w & 0xffu64 == v & 0xffu64, (w >> 8u64) & 0xffu64 == (v >> 8u64) & 0xffu64,
        (w >> 16u64) & 0xffu64 == (v >> 16u64) & 0xffu64, (w >> 24u64) & 0xffu64 == (v >> 24u64) & 0xffu64,
        (w >> 32u64) & 0xffu64 == (v >> 32u64) & 0xffu64, (w >> 40u64) & 0xffu64 == (v >> 40u64) & 0xffu64,
        (w >> 48u64) & 0xffu64 == (v >> 48u64) & 0xffu64, (w >> 56u64) & 0xffu64 == (v >> 56u64) & 0xffu64,
    ensures w == v,
{
    assert(w == v) by (bit_vector)
        requires
            w & 0xffu64 == v & 0xffu64, (w >> 8u64) & 0xffu64 == (v >> 8u64) & 0xffu64,
            (w >> 16u64) & 0xffu64 == (v >> 16u64) & 0xffu64, (w >> 24u64) & 0xffu64 == (v >> 24u64) & 0xffu64,
            (w >> 32u64) & 0xffu64 == (v >> 32u64) & 0xffu64, (w >> 40u64) & 0xffu64 == (v >> 40u64) & 0xffu64,
            (w >> 48u64) & 0xffu64 == (v >> 48u64) & 0xffu64, (w >> 56u64) & 0xffu64 == (v >> 56u64) & 0xffu64;
}

/// The word `w` read at `y` differs from `rb`'s first word `wn`: `rb` does not occur at `y`.
proof fn lemma_word_ne(b: Seq<u8>, rb: Seq<u8>, y: int, w: u64, wn: u64)
    requires
        0 <= y, y + 8 <= b.len(), rb.len() >= 8, w != wn,
        b[y] as u64 == w & 0xffu64, b[y + 1] as u64 == (w >> 8u64) & 0xffu64,
        b[y + 2] as u64 == (w >> 16u64) & 0xffu64, b[y + 3] as u64 == (w >> 24u64) & 0xffu64,
        b[y + 4] as u64 == (w >> 32u64) & 0xffu64, b[y + 5] as u64 == (w >> 40u64) & 0xffu64,
        b[y + 6] as u64 == (w >> 48u64) & 0xffu64, b[y + 7] as u64 == (w >> 56u64) & 0xffu64,
        rb[0] as u64 == wn & 0xffu64, rb[1] as u64 == (wn >> 8u64) & 0xffu64,
        rb[2] as u64 == (wn >> 16u64) & 0xffu64, rb[3] as u64 == (wn >> 24u64) & 0xffu64,
        rb[4] as u64 == (wn >> 32u64) & 0xffu64, rb[5] as u64 == (wn >> 40u64) & 0xffu64,
        rb[6] as u64 == (wn >> 48u64) & 0xffu64, rb[7] as u64 == (wn >> 56u64) & 0xffu64,
    ensures !occurs_at(b, rb, y),
{
    if occurs_at(b, rb, y) {
        assert(b[y] == rb[0] && b[y + 1] == rb[1] && b[y + 2] == rb[2] && b[y + 3] == rb[3]);
        assert(b[y + 4] == rb[4] && b[y + 5] == rb[5] && b[y + 6] == rb[6] && b[y + 7] == rb[7]);
        lemma_bytes_eq(w, wn);
    }
}

proof fn lemma_win1(lo: u64, hi: u64, w: u64)
    requires w == (lo >> 8u64) | (hi << 56u64),
    ensures
        w & 0xffu64 == (lo >> 8u64) & 0xffu64,
        (w >> 8u64) & 0xffu64 == (lo >> 16u64) & 0xffu64,
        (w >> 16u64) & 0xffu64 == (lo >> 24u64) & 0xffu64,
        (w >> 24u64) & 0xffu64 == (lo >> 32u64) & 0xffu64,
        (w >> 32u64) & 0xffu64 == (lo >> 40u64) & 0xffu64,
        (w >> 40u64) & 0xffu64 == (lo >> 48u64) & 0xffu64,
        (w >> 48u64) & 0xffu64 == (lo >> 56u64) & 0xffu64,
        (w >> 56u64) & 0xffu64 == hi & 0xffu64,
{
    assert(w & 0xffu64 == (lo >> 8u64) & 0xffu64 && (w >> 8u64) & 0xffu64 == (lo >> 16u64) & 0xffu64 && (w >> 16u64) & 0xffu64 == (lo >> 24u64) & 0xffu64 && (w >> 24u64) & 0xffu64 == (lo >> 32u64) & 0xffu64 && (w >> 32u64) & 0xffu64 == (lo >> 40u64) & 0xffu64 && (w >> 40u64) & 0xffu64 == (lo >> 48u64) & 0xffu64 && (w >> 48u64) & 0xffu64 == (lo >> 56u64) & 0xffu64 && (w >> 56u64) & 0xffu64 == hi & 0xffu64) by (bit_vector) requires w == (lo >> 8u64) | (hi << 56u64);
}

proof fn lemma_win2(lo: u64, hi: u64, w: u64)
    requires w == (lo >> 16u64) | (hi << 48u64),
    ensures
        w & 0xffu64 == (lo >> 16u64) & 0xffu64,
        (w >> 8u64) & 0xffu64 == (lo >> 24u64) & 0xffu64,
        (w >> 16u64) & 0xffu64 == (lo >> 32u64) & 0xffu64,
        (w >> 24u64) & 0xffu64 == (lo >> 40u64) & 0xffu64,
        (w >> 32u64) & 0xffu64 == (lo >> 48u64) & 0xffu64,
        (w >> 40u64) & 0xffu64 == (lo >> 56u64) & 0xffu64,
        (w >> 48u64) & 0xffu64 == hi & 0xffu64,
        (w >> 56u64) & 0xffu64 == (hi >> 8u64) & 0xffu64,
{
    assert(w & 0xffu64 == (lo >> 16u64) & 0xffu64 && (w >> 8u64) & 0xffu64 == (lo >> 24u64) & 0xffu64 && (w >> 16u64) & 0xffu64 == (lo >> 32u64) & 0xffu64 && (w >> 24u64) & 0xffu64 == (lo >> 40u64) & 0xffu64 && (w >> 32u64) & 0xffu64 == (lo >> 48u64) & 0xffu64 && (w >> 40u64) & 0xffu64 == (lo >> 56u64) & 0xffu64 && (w >> 48u64) & 0xffu64 == hi & 0xffu64 && (w >> 56u64) & 0xffu64 == (hi >> 8u64) & 0xffu64) by (bit_vector) requires w == (lo >> 16u64) | (hi << 48u64);
}

proof fn lemma_win3(lo: u64, hi: u64, w: u64)
    requires w == (lo >> 24u64) | (hi << 40u64),
    ensures
        w & 0xffu64 == (lo >> 24u64) & 0xffu64,
        (w >> 8u64) & 0xffu64 == (lo >> 32u64) & 0xffu64,
        (w >> 16u64) & 0xffu64 == (lo >> 40u64) & 0xffu64,
        (w >> 24u64) & 0xffu64 == (lo >> 48u64) & 0xffu64,
        (w >> 32u64) & 0xffu64 == (lo >> 56u64) & 0xffu64,
        (w >> 40u64) & 0xffu64 == hi & 0xffu64,
        (w >> 48u64) & 0xffu64 == (hi >> 8u64) & 0xffu64,
        (w >> 56u64) & 0xffu64 == (hi >> 16u64) & 0xffu64,
{
    assert(w & 0xffu64 == (lo >> 24u64) & 0xffu64 && (w >> 8u64) & 0xffu64 == (lo >> 32u64) & 0xffu64 && (w >> 16u64) & 0xffu64 == (lo >> 40u64) & 0xffu64 && (w >> 24u64) & 0xffu64 == (lo >> 48u64) & 0xffu64 && (w >> 32u64) & 0xffu64 == (lo >> 56u64) & 0xffu64 && (w >> 40u64) & 0xffu64 == hi & 0xffu64 && (w >> 48u64) & 0xffu64 == (hi >> 8u64) & 0xffu64 && (w >> 56u64) & 0xffu64 == (hi >> 16u64) & 0xffu64) by (bit_vector) requires w == (lo >> 24u64) | (hi << 40u64);
}

proof fn lemma_win4(lo: u64, hi: u64, w: u64)
    requires w == (lo >> 32u64) | (hi << 32u64),
    ensures
        w & 0xffu64 == (lo >> 32u64) & 0xffu64,
        (w >> 8u64) & 0xffu64 == (lo >> 40u64) & 0xffu64,
        (w >> 16u64) & 0xffu64 == (lo >> 48u64) & 0xffu64,
        (w >> 24u64) & 0xffu64 == (lo >> 56u64) & 0xffu64,
        (w >> 32u64) & 0xffu64 == hi & 0xffu64,
        (w >> 40u64) & 0xffu64 == (hi >> 8u64) & 0xffu64,
        (w >> 48u64) & 0xffu64 == (hi >> 16u64) & 0xffu64,
        (w >> 56u64) & 0xffu64 == (hi >> 24u64) & 0xffu64,
{
    assert(w & 0xffu64 == (lo >> 32u64) & 0xffu64 && (w >> 8u64) & 0xffu64 == (lo >> 40u64) & 0xffu64 && (w >> 16u64) & 0xffu64 == (lo >> 48u64) & 0xffu64 && (w >> 24u64) & 0xffu64 == (lo >> 56u64) & 0xffu64 && (w >> 32u64) & 0xffu64 == hi & 0xffu64 && (w >> 40u64) & 0xffu64 == (hi >> 8u64) & 0xffu64 && (w >> 48u64) & 0xffu64 == (hi >> 16u64) & 0xffu64 && (w >> 56u64) & 0xffu64 == (hi >> 24u64) & 0xffu64) by (bit_vector) requires w == (lo >> 32u64) | (hi << 32u64);
}

proof fn lemma_win5(lo: u64, hi: u64, w: u64)
    requires w == (lo >> 40u64) | (hi << 24u64),
    ensures
        w & 0xffu64 == (lo >> 40u64) & 0xffu64,
        (w >> 8u64) & 0xffu64 == (lo >> 48u64) & 0xffu64,
        (w >> 16u64) & 0xffu64 == (lo >> 56u64) & 0xffu64,
        (w >> 24u64) & 0xffu64 == hi & 0xffu64,
        (w >> 32u64) & 0xffu64 == (hi >> 8u64) & 0xffu64,
        (w >> 40u64) & 0xffu64 == (hi >> 16u64) & 0xffu64,
        (w >> 48u64) & 0xffu64 == (hi >> 24u64) & 0xffu64,
        (w >> 56u64) & 0xffu64 == (hi >> 32u64) & 0xffu64,
{
    assert(w & 0xffu64 == (lo >> 40u64) & 0xffu64 && (w >> 8u64) & 0xffu64 == (lo >> 48u64) & 0xffu64 && (w >> 16u64) & 0xffu64 == (lo >> 56u64) & 0xffu64 && (w >> 24u64) & 0xffu64 == hi & 0xffu64 && (w >> 32u64) & 0xffu64 == (hi >> 8u64) & 0xffu64 && (w >> 40u64) & 0xffu64 == (hi >> 16u64) & 0xffu64 && (w >> 48u64) & 0xffu64 == (hi >> 24u64) & 0xffu64 && (w >> 56u64) & 0xffu64 == (hi >> 32u64) & 0xffu64) by (bit_vector) requires w == (lo >> 40u64) | (hi << 24u64);
}

proof fn lemma_win6(lo: u64, hi: u64, w: u64)
    requires w == (lo >> 48u64) | (hi << 16u64),
    ensures
        w & 0xffu64 == (lo >> 48u64) & 0xffu64,
        (w >> 8u64) & 0xffu64 == (lo >> 56u64) & 0xffu64,
        (w >> 16u64) & 0xffu64 == hi & 0xffu64,
        (w >> 24u64) & 0xffu64 == (hi >> 8u64) & 0xffu64,
        (w >> 32u64) & 0xffu64 == (hi >> 16u64) & 0xffu64,
        (w >> 40u64) & 0xffu64 == (hi >> 24u64) & 0xffu64,
        (w >> 48u64) & 0xffu64 == (hi >> 32u64) & 0xffu64,
        (w >> 56u64) & 0xffu64 == (hi >> 40u64) & 0xffu64,
{
    assert(w & 0xffu64 == (lo >> 48u64) & 0xffu64 && (w >> 8u64) & 0xffu64 == (lo >> 56u64) & 0xffu64 && (w >> 16u64) & 0xffu64 == hi & 0xffu64 && (w >> 24u64) & 0xffu64 == (hi >> 8u64) & 0xffu64 && (w >> 32u64) & 0xffu64 == (hi >> 16u64) & 0xffu64 && (w >> 40u64) & 0xffu64 == (hi >> 24u64) & 0xffu64 && (w >> 48u64) & 0xffu64 == (hi >> 32u64) & 0xffu64 && (w >> 56u64) & 0xffu64 == (hi >> 40u64) & 0xffu64) by (bit_vector) requires w == (lo >> 48u64) | (hi << 16u64);
}

proof fn lemma_win7(lo: u64, hi: u64, w: u64)
    requires w == (lo >> 56u64) | (hi << 8u64),
    ensures
        w & 0xffu64 == (lo >> 56u64) & 0xffu64,
        (w >> 8u64) & 0xffu64 == hi & 0xffu64,
        (w >> 16u64) & 0xffu64 == (hi >> 8u64) & 0xffu64,
        (w >> 24u64) & 0xffu64 == (hi >> 16u64) & 0xffu64,
        (w >> 32u64) & 0xffu64 == (hi >> 24u64) & 0xffu64,
        (w >> 40u64) & 0xffu64 == (hi >> 32u64) & 0xffu64,
        (w >> 48u64) & 0xffu64 == (hi >> 40u64) & 0xffu64,
        (w >> 56u64) & 0xffu64 == (hi >> 48u64) & 0xffu64,
{
    assert(w & 0xffu64 == (lo >> 56u64) & 0xffu64 && (w >> 8u64) & 0xffu64 == hi & 0xffu64 && (w >> 16u64) & 0xffu64 == (hi >> 8u64) & 0xffu64 && (w >> 24u64) & 0xffu64 == (hi >> 16u64) & 0xffu64 && (w >> 32u64) & 0xffu64 == (hi >> 24u64) & 0xffu64 && (w >> 40u64) & 0xffu64 == (hi >> 32u64) & 0xffu64 && (w >> 48u64) & 0xffu64 == (hi >> 40u64) & 0xffu64 && (w >> 56u64) & 0xffu64 == (hi >> 48u64) & 0xffu64) by (bit_vector) requires w == (lo >> 56u64) | (hi << 8u64);
}

/// `lemma_word_ne` for the word at position `u` of a block `bk = b[x .. x + 16]`.
proof fn lemma_block_ne(b: Seq<u8>, x: int, bk: Seq<u8>, rb: Seq<u8>, u: int, w: u64, wn: u64)
    requires
        0 <= x, x + 16 <= b.len(), bk == b.subrange(x, x + 16), 0 <= u < 8, rb.len() >= 8, w != wn,
        bk[u] as u64 == w & 0xffu64, bk[u + 1] as u64 == (w >> 8u64) & 0xffu64,
        bk[u + 2] as u64 == (w >> 16u64) & 0xffu64, bk[u + 3] as u64 == (w >> 24u64) & 0xffu64,
        bk[u + 4] as u64 == (w >> 32u64) & 0xffu64, bk[u + 5] as u64 == (w >> 40u64) & 0xffu64,
        bk[u + 6] as u64 == (w >> 48u64) & 0xffu64, bk[u + 7] as u64 == (w >> 56u64) & 0xffu64,
        rb[0] as u64 == wn & 0xffu64, rb[1] as u64 == (wn >> 8u64) & 0xffu64,
        rb[2] as u64 == (wn >> 16u64) & 0xffu64, rb[3] as u64 == (wn >> 24u64) & 0xffu64,
        rb[4] as u64 == (wn >> 32u64) & 0xffu64, rb[5] as u64 == (wn >> 40u64) & 0xffu64,
        rb[6] as u64 == (wn >> 48u64) & 0xffu64, rb[7] as u64 == (wn >> 56u64) & 0xffu64,
    ensures !occurs_at(b, rb, x + u),
{
    assert(bk[u] == b[x + u] && bk[u + 1] == b[x + u + 1] && bk[u + 2] == b[x + u + 2] && bk[u + 3] == b[x + u + 3]);
    assert(bk[u + 4] == b[x + u + 4] && bk[u + 5] == b[x + u + 5] && bk[u + 6] == b[x + u + 6] && bk[u + 7] == b[x + u + 7]);
    lemma_word_ne(b, rb, x + u, w, wn);
}

/// Whether `rb` occurs at `y` (byte by byte).
#[inline(always)]
fn occ_at(bytes: &[u8], y: usize, rb: &Vec<u8>) -> (r: bool)
    requires y + rb@.len() <= bytes@.len(), y + rb@.len() <= usize::MAX,
    ensures r == occurs_at(bytes@, rb@, y as int),
{
    let l = rb.len();
    let mut d: usize = 0;
    while d < l && bytes[y + d] == rb[d]
        invariant d <= l, l == rb@.len(), y + l <= bytes@.len(), y + l <= usize::MAX, forall|k: int| 0 <= k < d ==> bytes@[y + k] == #[trigger] rb@[k],
        decreases l - d,
    {
        d = d + 1;
    }
    if d < l {
        proof { assert(bytes@[y + d] != rb@[d as int]); }
    }
    d == l
}

/// `find_sub_w` for a run of at least 8 bytes: each position's 8 bytes are compared with the run's first 8 as one
/// word (8 independent loads and compares per 8 positions, whatever the text), and only a position whose word equals
/// it is compared in full: about a quarter cycle per byte on any text that holds few such positions.
fn find_sub_8(bytes: &[u8], s: usize, e: usize, rb: &Vec<u8>) -> (r: Option<usize>)
    requires s <= e <= bytes@.len(), rb@.len() >= 8,
    ensures
        r matches Some(x) ==> s <= x && x + rb@.len() <= e && occurs_at(bytes@, rb@, x as int)
            && forall|y: int| s <= y < x ==> !#[trigger] occurs_at(bytes@, rb@, y),
        r is None ==> !exists|x: int| s <= x && x + rb@.len() <= e && #[trigger] occurs_at(bytes@, rb@, x),
{
    let l = rb.len();
    if e - s < l {
        return None;
    }
    let last = e - l;
    let wn = load8(rb.as_slice(), 0);
    let mut x = s;
    while last - x >= 8
        invariant
            s <= x <= last, last + l == e, e <= bytes@.len(), l == rb@.len(), l >= 8,
            rb@[0] as u64 == wn & 0xffu64, rb@[1] as u64 == (wn >> 8u64) & 0xffu64,
            rb@[2] as u64 == (wn >> 16u64) & 0xffu64, rb@[3] as u64 == (wn >> 24u64) & 0xffu64,
            rb@[4] as u64 == (wn >> 32u64) & 0xffu64, rb@[5] as u64 == (wn >> 40u64) & 0xffu64,
            rb@[6] as u64 == (wn >> 48u64) & 0xffu64, rb@[7] as u64 == (wn >> 56u64) & 0xffu64,
            forall|y: int| s <= y < x ==> !#[trigger] occurs_at(bytes@, rb@, y),
        decreases last - x,
    {
        // the 16 bytes of the block, one bounds check: the words at its first 8 positions
        let blk = vstd::slice::slice_subrange(bytes, x, x + 16);
        let lo = load8(blk, 0);
        let hi = load8(blk, 8);
        let w0 = lo;
        let w1 = (lo >> 8u64) | (hi << 56u64);
        let w2 = (lo >> 16u64) | (hi << 48u64);
        let w3 = (lo >> 24u64) | (hi << 40u64);
        let w4 = (lo >> 32u64) | (hi << 32u64);
        let w5 = (lo >> 40u64) | (hi << 24u64);
        let w6 = (lo >> 48u64) | (hi << 16u64);
        let w7 = (lo >> 56u64) | (hi << 8u64);
        let (a0, a1, a2, a3) = (w0 == wn, w1 == wn, w2 == wn, w3 == wn);
        let (a4, a5, a6, a7) = (w4 == wn, w5 == wn, w6 == wn, w7 == wn);
        if a0 || a1 || a2 || a3 || a4 || a5 || a6 || a7 {
            let mut u: usize = 0;
            while u < 8
                invariant
                    s <= x <= last, x + 8 <= last, last + l == e, e <= bytes@.len(), l == rb@.len(), u <= 8,
                    forall|y: int| s <= y < x + u ==> !#[trigger] occurs_at(bytes@, rb@, y),
                decreases 8 - u,
            {
                if occ_at(bytes, x + u, rb) {
                    return Some(x + u);
                }
                u = u + 1;
            }
        } else {
            proof {
                let b = bytes@;
                let bk = blk@;
                assert(bk == b.subrange(x as int, x + 16));
                lemma_win1(lo, hi, w1); lemma_win2(lo, hi, w2); lemma_win3(lo, hi, w3); lemma_win4(lo, hi, w4);
                lemma_win5(lo, hi, w5); lemma_win6(lo, hi, w6); lemma_win7(lo, hi, w7);
                lemma_block_ne(b, x as int, bk, rb@, 0, w0, wn);
                lemma_block_ne(b, x as int, bk, rb@, 1, w1, wn);
                lemma_block_ne(b, x as int, bk, rb@, 2, w2, wn);
                lemma_block_ne(b, x as int, bk, rb@, 3, w3, wn);
                lemma_block_ne(b, x as int, bk, rb@, 4, w4, wn);
                lemma_block_ne(b, x as int, bk, rb@, 5, w5, wn);
                lemma_block_ne(b, x as int, bk, rb@, 6, w6, wn);
                lemma_block_ne(b, x as int, bk, rb@, 7, w7, wn);
                assert forall|y: int| s <= y < x + 8 implies !#[trigger] occurs_at(b, rb@, y) by {
                    if y >= x {
                        let t = y - x;
                        if t == 0 {} else if t == 1 {} else if t == 2 {} else if t == 3 {}
                        else if t == 4 {} else if t == 5 {} else if t == 6 {} else {}
                    }
                }
            }
        }
        x = x + 8;
    }
    while x <= last
        invariant
            s <= x, last + l == e, e <= bytes@.len(), l == rb@.len(),
            forall|y: int| s <= y < x ==> !#[trigger] occurs_at(bytes@, rb@, y),
        decreases last + 1 - x,
    {
        if occ_at(bytes, x, rb) {
            return Some(x);
        }
        x = x + 1;
    }
    None
}

/// The first position of `rb` in the bytes `[s, e)`, if any: blocks of 8 positions are skipped by one word test of
/// the run's first and last bytes (`cand8`; also its middle byte, `cand8_3`, once a block passed in vain); a block
/// that may hold them, and the last positions, are compared directly; about a byte a cycle on text without `rb`.
pub fn find_sub_w(bytes: &[u8], s: usize, e: usize, rb: &Vec<u8>) -> (r: Option<usize>)
    requires s <= e <= bytes@.len(), rb@.len() >= 1,
    ensures
        r matches Some(x) ==> s <= x && x + rb@.len() <= e && occurs_at(bytes@, rb@, x as int)
            && forall|y: int| s <= y < x ==> !#[trigger] occurs_at(bytes@, rb@, y),
        r is None ==> !exists|x: int| s <= x && x + rb@.len() <= e && #[trigger] occurs_at(bytes@, rb@, x),
{
    let l = rb.len();
    if l >= 8 {
        return find_sub_8(bytes, s, e, rb);
    }
    if e - s < l {
        return None;
    }
    let last = e - l;
    let f = rb[0];
    let g = rb[l - 1];
    let ff = (f as u64) | (f as u64) << 8u64 | (f as u64) << 16u64 | (f as u64) << 24u64 | (f as u64) << 32u64
        | (f as u64) << 40u64 | (f as u64) << 48u64 | (f as u64) << 56u64;
    let gg = (g as u64) | (g as u64) << 8u64 | (g as u64) << 16u64 | (g as u64) << 24u64 | (g as u64) << 32u64
        | (g as u64) << 40u64 | (g as u64) << 48u64 | (g as u64) << 56u64;
    // a third byte, from the middle of the run
    let o = l / 2;
    let h = rb[o];
    let hh = (h as u64) | (h as u64) << 8u64 | (h as u64) << 16u64 | (h as u64) << 24u64 | (h as u64) << 32u64
        | (h as u64) << 40u64 | (h as u64) << 48u64 | (h as u64) << 56u64;
    // the third byte only after a block passed the two-byte test without holding the run (text whose bytes
    // repeat often): on other text the extra load buys nothing
    let mut use3 = false;
    let mut x = s;
    while last - x >= 8
        invariant
            s <= x <= last, last + l == e, e <= bytes@.len(), l == rb@.len(), l >= 1, f == rb@[0], g == rb@[l - 1],
            ff == spread(f as u64), gg == spread(g as u64), o < l, h == rb@[o as int], hh == spread(h as u64),
            forall|y: int| s <= y < x ==> !#[trigger] occurs_at(bytes@, rb@, y),
        decreases last - x,
    {
        let m = cand_mask(bytes, x, l, o, f, g, h, ff, gg, hh, use3);
        if m != 0 {
            // only the candidate positions, lowest first
            let mut mm = m;
            let ghost mut pos: int = 0;
            while mm != 0
                invariant
                    s <= x <= last, x + 8 <= last, last + l == e, e <= bytes@.len(), l == rb@.len(), l >= 1,
                    f == rb@[0], g == rb@[l - 1], o < l, h == rb@[o as int], 0 <= pos <= 8,
                    mm & 0x7f7f7f7f7f7f7f7fu64 == 0,
                    forall|u: int| 0 <= u < 8 ==> #[trigger] bit(mm, (8 * u + 7) as u64) == (pos <= u && bit(m, (8 * u + 7) as u64)),
                    forall|u: int| 0 <= u < 8 ==> #[trigger] bit(m, (8 * u + 7) as u64)
                        == (bytes@[x + u] == f && bytes@[x + u + l - 1] == g && (use3 ==> bytes@[x + u + o] == h)),
                    forall|z: int| s <= z < x + pos ==> !#[trigger] occurs_at(bytes@, rb@, z),
                decreases mm,
            {
                proof { lemma_first_bit(mm); }
                let tz = tz64(mm) as u64;
                let t = (tz >> 3u64) as usize;
                proof {
                    assert(bit(mm, tz));
                    assert(tz & 7u64 == 7u64) by (bit_vector)
                        requires tz < 64u64, (mm >> tz) & 1u64 == 1u64, mm & 0x7f7f7f7f7f7f7f7fu64 == 0u64;
                    assert(8 * (tz >> 3u64) + 7 == tz) by (bit_vector) requires tz & 7u64 == 7u64, tz < 64u64;
                    assert(t < 8);
                    assert(bit(mm, (8 * (t as int) + 7) as u64));
                    assert(pos <= t);
                    assert forall|z: int| s <= z < x + t implies !#[trigger] occurs_at(bytes@, rb@, z) by {
                        if z >= x + pos {
                            let u = z - x;
                            assert(((8 * u + 7) as u64) < tz);
                            assert(!bit(mm, (8 * u + 7) as u64));
                            assert(!bit(m, (8 * u + 7) as u64));
                            if occurs_at(bytes@, rb@, z) {
                                assert(bytes@[z + 0] == rb@[0]);
                                assert(bytes@[z + (l - 1)] == rb@[l - 1]);
                                assert(bytes@[z + o] == rb@[o as int]);
                            }
                        }
                    }
                }
                let y = x + t;
                let mut d: usize = 0;
                while d < l && bytes[y + d] == rb[d]
                    invariant
                        d <= l, y <= last, last + l == e, e <= bytes@.len(), l == rb@.len(),
                        forall|k: int| 0 <= k < d ==> bytes@[y + k] == #[trigger] rb@[k],
                    decreases l - d,
                {
                    d = d + 1;
                }
                if d == l {
                    proof { assert(occurs_at(bytes@, rb@, y as int)); }
                    return Some(y);
                }
                proof { assert(bytes@[y + d] != rb@[d as int]); }
                let ghost m0 = mm;
                let mm1 = mm & (mm - 1);
                assert(mm1 < mm) by (bit_vector) requires mm1 == mm & sub(mm, 1u64), mm != 0u64;
                mm = mm1;
                proof {
                    assert forall|u: int| 0 <= u < 8 implies #[trigger] bit(mm, (8 * u + 7) as u64) == (t + 1 <= u && bit(m, (8 * u + 7) as u64)) by {
                        lemma_clear_lowest(m0, tz, (8 * u + 7) as u64);
                        if u < t {
                            assert(((8 * u + 7) as u64) < tz);
                        }
                    }
                    assert(mm & 0x7f7f7f7f7f7f7f7fu64 == 0u64) by (bit_vector)
                        requires mm == m0 & (sub(m0, 1u64)), m0 & 0x7f7f7f7f7f7f7f7fu64 == 0u64;
                    pos = t + 1;
                }
            }
            proof {
                assert forall|z: int| s <= z < x + 8 implies !#[trigger] occurs_at(bytes@, rb@, z) by {
                    if z >= x + pos {
                        let u = z - x;
                        crate::agent::common::bitset::lemma_bit_zero((8 * u + 7) as u64);
                        assert(!bit(m, (8 * u + 7) as u64));
                        if occurs_at(bytes@, rb@, z) {
                            assert(bytes@[z + 0] == rb@[0]);
                            assert(bytes@[z + (l - 1)] == rb@[l - 1]);
                            assert(bytes@[z + o] == rb@[o as int]);
                        }
                    }
                }
            }
            use3 = true;
        } else {
            proof {
                assert forall|z: int| s <= z < x + 8 implies !#[trigger] occurs_at(bytes@, rb@, z) by {
                    if z >= x {
                        let u = z - x;
                        crate::agent::common::bitset::lemma_bit_zero((8 * u + 7) as u64);
                        assert(!bit(m, (8 * u + 7) as u64));
                        if occurs_at(bytes@, rb@, z) {
                            assert(bytes@[z + 0] == rb@[0]);
                            assert(bytes@[z + (l - 1)] == rb@[l - 1]);
                            assert(bytes@[z + o] == rb@[o as int]);
                        }
                    }
                }
            }
        }
        x = x + 8;
    }
    while x <= last
        invariant
            s <= x, last + l == e, e <= bytes@.len(), l == rb@.len(), l >= 1,
            forall|y: int| s <= y < x ==> !#[trigger] occurs_at(bytes@, rb@, y),
        decreases last + 1 - x,
    {
        let mut d: usize = 0;
        while d < l && bytes[x + d] == rb[d]
            invariant
                d <= l, x <= last, last + l == e, e <= bytes@.len(), l == rb@.len(),
                forall|k: int| 0 <= k < d ==> bytes@[x + k] == #[trigger] rb@[k],
            decreases l - d,
        {
            d = d + 1;
        }
        if d == l {
            proof { assert(occurs_at(bytes@, rb@, x as int)); }
            return Some(x);
        }
        proof { assert(bytes@[x + d] != rb@[d as int]); }
        x = x + 1;
    }
    None
}

/// Whether `rb` occurs in the bytes `[s, e)` (`find_sub_w`).
pub fn has_sub_w(bytes: &[u8], s: usize, e: usize, rb: &Vec<u8>) -> (r: bool)
    requires s <= e <= bytes@.len(), rb@.len() >= 1,
    ensures r == exists|x: int| s <= x && x + rb@.len() <= e && #[trigger] occurs_at(bytes@, rb@, x),
{
    match find_sub_w(bytes, s, e, rb) {
        Some(x) => {
            proof { assert(occurs_at(bytes@, rb@, x as int)); }
            true
        },
        None => false,
    }
}

/// The text of a concatenation is the concatenation of the texts.
pub proof fn lemma_concat_append(a: Seq<Seq<u8>>, c: Seq<Seq<u8>>)
    ensures concat(a + c) == concat(a) + concat(c),
    decreases c.len(),
{
    if c.len() == 0 {
        assert(a + c =~= a);
        assert(concat(a) + concat(c) =~= concat(a));
    } else {
        assert((a + c).drop_last() =~= a + c.drop_last());
        assert((a + c).last() == c.last());
        lemma_concat_append(a, c.drop_last());
        assert(concat(a + c) =~= concat(a) + concat(c));
    }
}

/// The text of one-byte characters is their bytes.
pub proof fn lemma_concat_bytes(rb: Seq<u8>)
    ensures concat(Seq::new(rb.len(), |d: int| seq![rb[d]])) == rb,
    decreases rb.len(),
{
    let run = Seq::new(rb.len(), |d: int| seq![rb[d]]);
    if rb.len() > 0 {
        let r2 = rb.drop_last();
        lemma_concat_bytes(r2);
        assert(run.drop_last() =~= Seq::new(r2.len(), |d: int| seq![r2[d]]));
        assert(concat(run) =~= rb);
    } else {
        assert(concat(run) =~= rb);
    }
}

/// A text matching tokens with a run of one-byte literals holds the run's bytes, whatever its characters.
pub proof fn lemma_run_bytes(b: Seq<u8>, toks: Seq<LikeTok>, kind: Seq<u8>, byte: Seq<u8>, m: int, ra: int, rb: Seq<u8>)
    requires
        btoks_ok(kind, byte, m, toks), run_ok(kind, byte, m, ra, rb), rb.len() > 0, 0 <= ra,
        like_std(chars(b), toks, 0, 0),
    ensures exists|x: int| 0 <= x && x + rb.len() <= b.len() && #[trigger] occurs_at(b, rb, x),
{
    let t = chars(b);
    let l = rb.len() as int;
    let run = Seq::new(rb.len(), |d: int| seq![rb[d]]);
    assert forall|d: int| 0 <= d < run.len() implies toks[ra + d] == LikeTok::Lit(#[trigger] run[d]) by {
        assert(byte[ra + d] == rb[d]);
        assert(kind[ra + d] == 0);
        match toks[ra + d] {
            LikeTok::Lit(c) => { assert(c == seq![byte[ra + d]]); },
            _ => {},
        }
    }
    lemma_run_needed(t, toks, run, ra, 0, 0);
    let x = choose|x: int| 0 <= x && x + run.len() <= t.len() && #[trigger] chars_at(t, run, x);
    let pa = t.subrange(0, x);
    let pr = t.subrange(x, x + l);
    let pb = t.subrange(x + l, t.len() as int);
    assert(pr =~= run) by {
        assert forall|d: int| 0 <= d < l implies pr[d] == run[d] by { assert(t[x + d] == run[d]); }
    }
    assert(t =~= pa + (pr + pb));
    lemma_concat_chars(b);
    lemma_concat_append(pa, pr + pb);
    lemma_concat_append(pr, pb);
    lemma_concat_bytes(rb);
    let w = concat(pa).len() as int;
    assert(b == concat(pa) + (rb + concat(pb)));
    assert(occurs_at(b, rb, w)) by {
        assert forall|d: int| 0 <= d < l implies b[w + d] == #[trigger] rb[d] by {
            assert((concat(pa) + (rb + concat(pb)))[w + d] == rb[d]);
        }
    }
}

/// The characters `run` lie in `t` from position `x`.
pub open spec fn chars_at(t: Seq<Seq<u8>>, run: Seq<Seq<u8>>, x: int) -> bool {
    forall|d: int| 0 <= d < run.len() ==> t[x + d] == #[trigger] run[d]
}

/// A run of literal tokens `p[a .. a + |run|]` (characters `run`) must occur in every text that `p[j..]` matches from
/// position `i`, for `j <= a`.
pub proof fn lemma_run_needed(t: Seq<Seq<u8>>, p: Seq<LikeTok>, run: Seq<Seq<u8>>, a: int, i: int, j: int)
    requires
        0 <= j <= a, a + run.len() <= p.len(),
        forall|d: int| 0 <= d < run.len() ==> p[a + d] == LikeTok::Lit(#[trigger] run[d]),
        like_std(t, p, i, j),
    ensures exists|x: int| i <= x && x + run.len() <= t.len() && #[trigger] chars_at(t, run, x),
    decreases (t.len() - i) + (p.len() - j),
{
    if j == a {
        lemma_run_at(t, p, run, a, i, 0);
        assert(chars_at(t, run, i));
    } else {
        match p[j] {
            LikeTok::Lit(c) => { lemma_run_needed(t, p, run, a, i + 1, j + 1); },
            LikeTok::One => { lemma_run_needed(t, p, run, a, i + 1, j + 1); },
            LikeTok::Any => {
                if like_std(t, p, i, j + 1) {
                    lemma_run_needed(t, p, run, a, i, j + 1);
                } else {
                    lemma_run_needed(t, p, run, a, i + 1, j);
                }
            },
            LikeTok::Dangling => {},
        }
    }
}

/// Matching the run from its `d`-th token at `i + d`: the run's characters lie at `i ..`.
proof fn lemma_run_at(t: Seq<Seq<u8>>, p: Seq<LikeTok>, run: Seq<Seq<u8>>, a: int, i: int, d: int)
    requires
        0 <= a, a + run.len() <= p.len(), 0 <= d <= run.len(),
        forall|k: int| 0 <= k < run.len() ==> p[a + k] == LikeTok::Lit(#[trigger] run[k]),
        like_std(t, p, i + d, a + d),
        forall|k: int| 0 <= k < d ==> t[i + k] == #[trigger] run[k],
        0 <= i,
    ensures i + run.len() <= t.len() && forall|k: int| 0 <= k < run.len() ==> t[i + k] == #[trigger] run[k],
    decreases run.len() - d,
{
    if d < run.len() {
        assert(p[a + d] == LikeTok::Lit(run[d]));
        assert forall|k: int| 0 <= k < d + 1 implies t[i + k] == #[trigger] run[k] by {
            if k == d {} else {}
        }
        lemma_run_at(t, p, run, a, i, d + 1);
    } else {
        assert(i + d <= t.len());
    }
}

/// `rb` (when not empty) is the bytes of the one-byte literal tokens `ra ..` of the byte tokens.
pub open spec fn run_ok(kind: Seq<u8>, byte: Seq<u8>, m: int, ra: int, rb: Seq<u8>) -> bool {
    rb.len() > 0 ==> (ra + rb.len() <= m && forall|d: int| 0 <= d < rb.len() ==> kind[ra + d] == 0 && byte[ra + d] == #[trigger] rb[d])
}

/// The longest run of one-byte literal tokens: its first token and its bytes (empty when there is none).
pub fn literal_run(kind: &Vec<u8>, byte: &Vec<u8>, m: usize) -> (r: (usize, Vec<u8>))
    requires kind@.len() == m, byte@.len() == m,
    ensures run_ok(kind@, byte@, m as int, r.0 as int, r.1@),
{
    let mut ba: usize = 0;
    let mut bl: usize = 0;
    let mut ca: usize = 0;
    let mut cl: usize = 0;
    let mut j: usize = 0;
    while j < m
        invariant
            kind@.len() == m, byte@.len() == m, j <= m, ca + cl == j, ba + bl <= m,
            forall|d: int| 0 <= d < bl ==> #[trigger] kind@[ba + d] == 0,
            forall|d: int| 0 <= d < cl ==> #[trigger] kind@[ca + d] == 0,
        decreases m - j,
    {
        if kind[j] == 0 {
            if cl == 0 {
                ca = j;
            }
            cl = cl + 1;
            proof {
                assert forall|d: int| 0 <= d < cl implies #[trigger] kind@[ca + d] == 0 by {
                    if d == cl - 1 { assert(ca + d == j); }
                }
            }
            if cl > bl {
                ba = ca;
                bl = cl;
            }
        } else {
            ca = j + 1;
            cl = 0;
        }
        j = j + 1;
    }
    let mut rb: Vec<u8> = Vec::with_capacity(bl);
    let mut d: usize = 0;
    while d < bl
        invariant
            kind@.len() == m, byte@.len() == m, ba + bl <= m, d <= bl, rb@.len() == d,
            forall|k: int| 0 <= k < bl ==> #[trigger] kind@[ba + k] == 0,
            forall|k: int| 0 <= k < d ==> byte@[ba + k] == #[trigger] rb@[k],
        decreases bl - d,
    {
        rb.push(byte[ba + d]);
        d = d + 1;
    }
    (ba, rb)
}

} // verus!

verus! {

// ------------------------------------------------------------------------------------------------ '%lit%'

/// The tokens are `%`, the one-byte literals `rb`, `%`: a text matches exactly when it contains `rb`.
pub open spec fn contains_toks(p: Seq<LikeTok>, rb: Seq<u8>) -> bool {
    &&& p.len() == rb.len() + 2 && rb.len() >= 1
    &&& p[0] == LikeTok::Any && p[rb.len() as int + 1] == LikeTok::Any
    &&& forall|d: int| 0 <= d < rb.len() ==> p[1 + d] == LikeTok::Lit(seq![#[trigger] rb[d]])
}

/// The byte tokens are `%`, the run `rb` from token 1, `%`.
pub open spec fn contains_shape(kind: Seq<u8>, m: int, ra: int, rl: int) -> bool {
    m >= 3 && ra == 1 && rl == m - 2 && kind[0] == 3 && kind[m - 1] == 3
}

/// Whether the byte tokens have the shape `%`, run, `%`.
pub fn contains_shape_exec(kind: &Vec<u8>, m: usize, ra: usize, rl: usize) -> (r: bool)
    requires kind@.len() == m,
    ensures r == contains_shape(kind@, m as int, ra as int, rl as int),
{
    m >= 3 && ra == 1 && rl == m - 2 && kind[0] == 3 && kind[m - 1] == 3
}

/// The shape gives the tokens.
pub proof fn lemma_contains_toks(kind: Seq<u8>, byte: Seq<u8>, m: int, p: Seq<LikeTok>, ra: int, rb: Seq<u8>)
    requires btoks_ok(kind, byte, m, p), run_ok(kind, byte, m, ra, rb), contains_shape(kind, m, ra, rb.len() as int),
    ensures contains_toks(p, rb),
{
    assert(p[0] == LikeTok::Any) by { match p[0] { LikeTok::Any => {}, _ => { assert(kind[0] != 3); } } }
    assert(p[m - 1] == LikeTok::Any) by { match p[m - 1] { LikeTok::Any => {}, _ => { assert(kind[m - 1] != 3); } } }
    assert forall|d: int| 0 <= d < rb.len() implies p[1 + d] == LikeTok::Lit(seq![#[trigger] rb[d]]) by {
        assert(rb.len() > 0 && ra == 1);
        assert(run_ok(kind, byte, m, ra, rb));
        assert(ra + rb.len() <= m);
        let rd = rb[d];
        assert(byte[ra + d] == rd);
        assert(kind[ra + d] == 0);
        match p[1 + d] { LikeTok::Lit(c) => { assert(c == seq![byte[1 + d]]); }, _ => {} }
    }
}

/// A trailing `%` matches every rest of the text.
proof fn lemma_any_tail(t: Seq<Seq<u8>>, p: Seq<LikeTok>, i: int, j: int)
    requires p.len() == j + 1, j >= 0, p[j] == LikeTok::Any, 0 <= i <= t.len(),
    ensures like_std(t, p, i, j),
    decreases t.len() - i,
{
    if i < t.len() {
        lemma_any_tail(t, p, i + 1, j);
    } else {
        assert(like_std(t, p, i, j + 1));
    }
}

/// The literals from `d` on, then the trailing `%`, match from `x + d`.
proof fn lemma_lits_from(t: Seq<Seq<u8>>, p: Seq<LikeTok>, rb: Seq<u8>, x: int, d: int)
    requires contains_toks(p, rb), 0 <= x, x + rb.len() <= t.len(), 0 <= d <= rb.len(),
        forall|k: int| 0 <= k < rb.len() ==> t[x + k] == seq![#[trigger] rb[k]],
    ensures like_std(t, p, x + d, 1 + d),
    decreases rb.len() - d,
{
    if d == rb.len() {
        lemma_any_tail(t, p, x + d, 1 + d);
    } else {
        lemma_lits_from(t, p, rb, x, d + 1);
        assert(t[x + d] == seq![rb[d]]);
    }
}

/// A leading `%` skips to `x`.
proof fn lemma_any_head(t: Seq<Seq<u8>>, p: Seq<LikeTok>, i: int, x: int)
    requires p.len() >= 1, p[0] == LikeTok::Any, 0 <= i <= x <= t.len(), like_std(t, p, x, 1),
    ensures like_std(t, p, i, 0),
    decreases x - i,
{
    if i < x {
        lemma_any_head(t, p, i + 1, x);
    }
}

/// Under `%`, run, `%` with an ASCII run, a text matches when its bytes hold the run at `w` and the byte after
/// it (if any) starts a character: the run's bytes are then characters of the text.
pub proof fn lemma_contains_at(b: Seq<u8>, p: Seq<LikeTok>, rb: Seq<u8>, w: int)
    requires
        contains_toks(p, rb), forall|d: int| 0 <= d < rb.len() ==> #[trigger] rb[d] < 0x80u8,
        0 <= w, w + rb.len() <= b.len(), occurs_at(b, rb, w), w + rb.len() == b.len() || !is_cont(b[w + rb.len()]),
    ensures like_std(chars(b), p, 0, 0),
{
    let l = rb.len() as int;
    let pa = b.subrange(0, w);
    let pr = b.subrange(w, w + l);
    let pb = b.subrange(w + l, b.len() as int);
    assert(pr =~= rb) by {
        assert forall|d: int| 0 <= d < l implies pr[d] == rb[d] by { assert(b[w + d] == rb[d]); }
    }
    assert(b =~= pa + (pr + pb));
    assert((pr + pb)[0] == rb[0]);
    lemma_chars_append(pa, pr + pb);
    if pb.len() > 0 { assert(pb[0] == b[w + l]); }
    lemma_chars_append(pr, pb);
    lemma_chars_ascii(pr);
    let t = chars(b);
    let x = chars(pa).len() as int;
    assert(t == chars(pa) + (chars(pr) + chars(pb)));
    assert forall|k: int| 0 <= k < rb.len() implies t[x + k] == seq![#[trigger] rb[k]] by {
        assert(t[x + k] == chars(pr)[k]);
        assert(chars(pr)[k] == seq![pr[k]]);
    }
    lemma_lits_from(t, p, rb, x, 0);
    lemma_any_head(t, p, 0, x);
}

/// Under `%`, run, `%` a one-byte-per-character text matches exactly when its bytes hold the run.
pub proof fn lemma_contains(b: Seq<u8>, p: Seq<LikeTok>, rb: Seq<u8>)
    requires contains_toks(p, rb),
    ensures like_std(asc(b), p, 0, 0) == exists|x: int| 0 <= x && x + rb.len() <= b.len() && #[trigger] occurs_at(b, rb, x),
{
    let t = asc(b);
    let l = rb.len() as int;
    if exists|x: int| 0 <= x && x + rb.len() <= b.len() && #[trigger] occurs_at(b, rb, x) {
        let x = choose|x: int| 0 <= x && x + rb.len() <= b.len() && #[trigger] occurs_at(b, rb, x);
        assert forall|k: int| 0 <= k < rb.len() implies t[x + k] == seq![#[trigger] rb[k]] by {
            assert(b[x + k] == rb[k]);
        }
        lemma_lits_from(t, p, rb, x, 0);
        lemma_any_head(t, p, 0, x);
    }
    if like_std(t, p, 0, 0) {
        let run = Seq::new(rb.len(), |d: int| seq![rb[d]]);
        assert forall|d: int| 0 <= d < run.len() implies p[1 + d] == LikeTok::Lit(#[trigger] run[d]) by {
            assert(p[1 + d] == LikeTok::Lit(seq![rb[d]]));
        }
        lemma_run_needed(t, p, run, 1, 0, 0);
        let x = choose|x: int| 0 <= x && x + run.len() <= t.len() && #[trigger] chars_at(t, run, x);
        assert(occurs_at(b, rb, x)) by {
            assert forall|d: int| 0 <= d < l implies b[x + d] == #[trigger] rb[d] by {
                assert(t[x + d] == run[d]);
                assert(t[x + d][0] == b[x + d]);
                assert(run[d][0] == rb[d]);
            }
        }
    }
}

} // verus!

verus! {

// ------------------------------------------------------------------------------------------------ literal runs of any characters

/// The bytes of a literal token (empty for any other token).
pub open spec fn lit_bytes(t: LikeTok) -> Seq<u8> {
    match t { LikeTok::Lit(c) => c, _ => Seq::empty() }
}

/// Tokens `a .. a + k` of `p` are literals whose characters spell `rb`.
pub open spec fn lrun_at(p: Seq<LikeTok>, a: int, k: int, rb: Seq<u8>) -> bool {
    &&& 0 <= a && 0 <= k && a + k <= p.len()
    &&& forall|d: int| 0 <= d < k ==> (#[trigger] p[a + d]) is Lit
    &&& concat(Seq::new(k as nat, |d: int| lit_bytes(p[a + d]))) == rb
}

/// `rb` (when not empty) is spelled by a run of literal tokens of `p`.
pub open spec fn prun_ok(p: Seq<LikeTok>, rb: Seq<u8>) -> bool {
    rb.len() > 0 ==> exists|a: int, k: int| #[trigger] lrun_at(p, a, k, rb)
}

/// One more character in a run's text.
proof fn lemma_concat_new_step(k: int, f: spec_fn(int) -> Seq<u8>)
    requires k >= 0,
    ensures concat(Seq::new((k + 1) as nat, f)) == concat(Seq::new(k as nat, f)) + f(k),
{
    let s = Seq::new((k + 1) as nat, f);
    assert(s.drop_last() =~= Seq::new(k as nat, f));
}

/// The text of the run of literal tokens with the most bytes (empty when the pattern has no literal).
pub fn literal_run_any(toks: &Vec<ETok>) -> (rb: Vec<u8>)
    ensures prun_ok(view_toks(toks@), rb@),
{
    let ghost p = view_toks(toks@);
    let m = toks.len();
    let mut ba: usize = 0;
    let mut bk: usize = 0;
    let mut bb: usize = 0;
    let mut ca: usize = 0;
    let mut cb: usize = 0;
    let mut j: usize = 0;
    while j < m
        invariant
            m == toks@.len(), p == view_toks(toks@), p.len() == m, j <= m, ca <= j, ba + bk <= m,
            forall|d: int| ca <= d < j ==> (#[trigger] p[d]) is Lit,
            forall|d: int| ba <= d < ba + bk ==> (#[trigger] p[d]) is Lit,
        decreases m - j,
    {
        proof { assert(p[j as int] == view_tok(toks@[j as int])); }
        match &toks[j] {
            ETok::Lit(c) => {
                cb = if cb <= usize::MAX - c.len() { cb + c.len() } else { usize::MAX };
                if cb > bb {
                    ba = ca;
                    bk = j + 1 - ca;
                    bb = cb;
                }
            },
            _ => {
                ca = j + 1;
                cb = 0;
            },
        }
        j = j + 1;
    }
    let ghost f = |e: int| lit_bytes(p[ba + e]);
    let mut rb: Vec<u8> = Vec::new();
    let mut d: usize = 0;
    proof { assert(Seq::new(0nat, f) =~= Seq::<Seq<u8>>::empty()); assert(rb@ =~= concat(Seq::new(0nat, f))); }
    while d < bk
        invariant
            m == toks@.len(), p == view_toks(toks@), p.len() == m, ba + bk <= m, d <= bk,
            forall|e: int| ba <= e < ba + bk ==> (#[trigger] p[e]) is Lit,
            f == (|e: int| lit_bytes(p[ba + e])),
            rb@ == concat(Seq::new(d as nat, f)),
        decreases bk - d,
    {
        proof { assert(p[ba + d] == view_tok(toks@[ba + d])); }
        match &toks[ba + d] {
            ETok::Lit(c) => {
                let ghost r0 = rb@;
                let mut x: usize = 0;
                while x < c.len()
                    invariant x <= c@.len(), rb@ == r0 + c@.subrange(0, x as int),
                    decreases c@.len() - x,
                {
                    rb.push(c[x]);
                    proof { assert(r0 + c@.subrange(0, x as int + 1) =~= (r0 + c@.subrange(0, x as int)).push(c@[x as int])); }
                    x = x + 1;
                }
                proof {
                    assert(c@.subrange(0, c@.len() as int) =~= c@);
                    assert(f(d as int) == c@);
                    lemma_concat_new_step(d as int, f);
                }
            },
            _ => {
                proof { assert(p[ba + d] is Lit); }
            },
        }
        d = d + 1;
    }
    proof {
        if rb@.len() > 0 {
            assert(Seq::new(bk as nat, f) =~= Seq::new(bk as nat, |e: int| lit_bytes(p[ba + e])));
            assert forall|e: int| 0 <= e < bk implies (#[trigger] p[ba + e]) is Lit by {}
            assert(lrun_at(p, ba as int, bk as int, rb@));
        }
    }
    rb
}

/// A text matching tokens with a run of literals holds the bytes the run spells, whatever its characters.
pub proof fn lemma_run_bytes_any(b: Seq<u8>, p: Seq<LikeTok>, a: int, k: int, rb: Seq<u8>)
    requires lrun_at(p, a, k, rb), rb.len() > 0, like_std(chars(b), p, 0, 0),
    ensures exists|x: int| 0 <= x && x + rb.len() <= b.len() && #[trigger] occurs_at(b, rb, x),
{
    let t = chars(b);
    let run = Seq::new(k as nat, |d: int| lit_bytes(p[a + d]));
    assert forall|d: int| 0 <= d < run.len() implies p[a + d] == LikeTok::Lit(#[trigger] run[d]) by {
        assert(p[a + d] is Lit);
    }
    lemma_run_needed(t, p, run, a, 0, 0);
    let x = choose|x: int| 0 <= x && x + run.len() <= t.len() && #[trigger] chars_at(t, run, x);
    let pa = t.subrange(0, x);
    let pr = t.subrange(x, x + k);
    let pb = t.subrange(x + k, t.len() as int);
    assert(pr =~= run) by {
        assert forall|d: int| 0 <= d < k implies pr[d] == run[d] by { assert(t[x + d] == run[d]); }
    }
    assert(t =~= pa + (pr + pb));
    lemma_concat_chars(b);
    lemma_concat_append(pa, pr + pb);
    lemma_concat_append(pr, pb);
    let w = concat(pa).len() as int;
    assert(b == concat(pa) + (rb + concat(pb)));
    assert(occurs_at(b, rb, w)) by {
        assert forall|d: int| 0 <= d < rb.len() implies b[w + d] == #[trigger] rb[d] by {
            assert((concat(pa) + (rb + concat(pb)))[w + d] == rb[d]);
        }
    }
}

/// The one-byte run is a run of literals.
pub proof fn lemma_prun_byte(kind: Seq<u8>, byte: Seq<u8>, m: int, p: Seq<LikeTok>, ra: int, rb: Seq<u8>)
    requires btoks_ok(kind, byte, m, p), run_ok(kind, byte, m, ra, rb), 0 <= ra,
    ensures prun_ok(p, rb),
{
    if rb.len() > 0 {
        let k = rb.len() as int;
        assert forall|d: int| 0 <= d < k implies (#[trigger] p[ra + d]) is Lit && lit_bytes(p[ra + d]) == seq![rb[d]] by {
            let rd = rb[d];
            assert(byte[ra + d] == rd);
            assert(kind[ra + d] == 0);
            match p[ra + d] { LikeTok::Lit(c) => { assert(c == seq![byte[ra + d]]); }, _ => {} }
        }
        assert(Seq::new(k as nat, |d: int| lit_bytes(p[ra + d])) =~= Seq::new(rb.len(), |d: int| seq![rb[d]]));
        lemma_concat_bytes(rb);
        assert(lrun_at(p, ra, k, rb));
    }
}

// ---- greedy matching by segments ----------------------------------------------------------------------------------
// A pattern is segments of `_` and literals between `%`s. The first segment must match at the start, the last at the
// end, and each middle segment may take its leftmost occurrence after the one before (a later one leaves the rest a
// shorter text; the `%` after it absorbs any gap, `lemma_any_mono`). Cost: per segment, a search of the text whose
// steps compare at most the segment's tokens, so linear in the text for short segments, and never more than the
// dynamic program's (text length + 1) x (tokens + 1).

/// Token `j` (not `%`) matches byte `b`: `_`, or the one-byte literal `b`.
pub open spec fn tmatch(kind: Seq<u8>, byte: Seq<u8>, j: int, b: u8) -> bool {
    kind[j] == 2 || (kind[j] == 0 && byte[j] == b)
}

/// Token `j + d` matches text byte `i + d`.
pub open spec fn tmd(tb: Seq<u8>, kind: Seq<u8>, byte: Seq<u8>, i: int, j: int, d: int) -> bool {
    tmatch(kind, byte, j + d, tb[i + d])
}

/// The `len` tokens from `j` match the text bytes from `i`.
pub open spec fn segm(tb: Seq<u8>, kind: Seq<u8>, byte: Seq<u8>, i: int, j: int, len: int) -> bool {
    0 <= i && i + len <= tb.len() && forall|d: int| 0 <= d < len ==> #[trigger] tmd(tb, kind, byte, i, j, d)
}

/// Token `j + d` is not `%`.
pub open spec fn not_any_at(kind: Seq<u8>, j: int, d: int) -> bool { kind[j + d] != 3 }

/// A `%` token is `Any`.
proof fn lemma_kind_any(kind: Seq<u8>, byte: Seq<u8>, m: int, p: Seq<LikeTok>, x: int)
    requires btoks_ok(kind, byte, m, p), 0 <= x < m, kind[x] == 3,
    ensures p[x] == LikeTok::Any,
{
    match p[x] { LikeTok::Lit(c) => {}, LikeTok::One => {}, LikeTok::Any => {}, LikeTok::Dangling => {} }
}

/// One token that is not `%`.
proof fn lemma_tok_step(tb: Seq<u8>, kind: Seq<u8>, byte: Seq<u8>, m: int, p: Seq<LikeTok>, i: int, j: int)
    requires btoks_ok(kind, byte, m, p), 0 <= j < m, kind[j] != 3, 0 <= i <= tb.len(),
    ensures like_std(asc(tb), p, i, j) == (i < tb.len() && tmatch(kind, byte, j, tb[i]) && like_std(asc(tb), p, i + 1, j + 1)),
{
    let t = asc(tb);
    match p[j] {
        LikeTok::Lit(c) => {
            if i < tb.len() {
                if kind[j] == 0 {
                    lemma_lit_byte(tb, c, byte[j], i);
                } else {
                    assert(t[i].len() == 1);
                    assert(t[i] != c);
                }
            }
        },
        LikeTok::One => {},
        LikeTok::Any => {},
        LikeTok::Dangling => {},
    }
}

/// A segment of `len` tokens without `%`: the text matches from `i` exactly when the segment matches at `i` and the
/// rest matches after it.
proof fn lemma_seg(tb: Seq<u8>, kind: Seq<u8>, byte: Seq<u8>, m: int, p: Seq<LikeTok>, i: int, j: int, len: int)
    requires
        btoks_ok(kind, byte, m, p), 0 <= j, 0 <= len, j + len <= m, 0 <= i <= tb.len(),
        forall|d: int| 0 <= d < len ==> #[trigger] not_any_at(kind, j, d),
    ensures
        like_std(asc(tb), p, i, j) == (segm(tb, kind, byte, i, j, len) && like_std(asc(tb), p, i + len, j + len)),
    decreases len,
{
    if len > 0 {
        assert(not_any_at(kind, j, 0));
        lemma_tok_step(tb, kind, byte, m, p, i, j);
        if i < tb.len() {
            assert forall|d: int| 0 <= d < len - 1 implies #[trigger] not_any_at(kind, j + 1, d) by {
                assert(not_any_at(kind, j, d + 1));
            }
            lemma_seg(tb, kind, byte, m, p, i + 1, j + 1, len - 1);
            if segm(tb, kind, byte, i, j, len) {
                assert(tmd(tb, kind, byte, i, j, 0));
                assert forall|d: int| 0 <= d < len - 1 implies #[trigger] tmd(tb, kind, byte, i + 1, j + 1, d) by {
                    assert(tmd(tb, kind, byte, i, j, d + 1));
                }
            }
            if tmatch(kind, byte, j, tb[i]) && segm(tb, kind, byte, i + 1, j + 1, len - 1) {
                assert forall|d: int| 0 <= d < len implies #[trigger] tmd(tb, kind, byte, i, j, d) by {
                    if d > 0 {
                        assert(tmd(tb, kind, byte, i + 1, j + 1, d - 1));
                    }
                }
            }
        }
    }
}

/// A `%` at `j` that matches from `k` matches from any earlier `i`.
proof fn lemma_any_mono(t: Seq<Seq<u8>>, p: Seq<LikeTok>, i: int, k: int, j: int)
    requires 0 <= j < p.len(), p[j] == LikeTok::Any, 0 <= i <= k, like_std(t, p, k, j),
    ensures like_std(t, p, i, j),
    decreases k - i,
{
    if i < k {
        lemma_any_mono(t, p, i + 1, k, j);
    }
}

/// A `%` at `j` matches from `i` exactly when the rest matches from some `k >= i`.
proof fn lemma_any_exists(t: Seq<Seq<u8>>, p: Seq<LikeTok>, i: int, j: int)
    requires 0 <= j < p.len(), p[j] == LikeTok::Any, 0 <= i <= t.len(),
    ensures like_std(t, p, i, j) == exists|k: int| i <= k <= t.len() && #[trigger] like_std(t, p, k, j + 1),
    decreases t.len() - i,
{
    if i < t.len() {
        lemma_any_exists(t, p, i + 1, j);
        if exists|k: int| i <= k <= t.len() && #[trigger] like_std(t, p, k, j + 1) {
            let k = choose|k: int| i <= k <= t.len() && #[trigger] like_std(t, p, k, j + 1);
            if k > i {
                assert(like_std(t, p, i + 1, j));
            }
        }
        if like_std(t, p, i, j) {
            if like_std(t, p, i, j + 1) {
                assert(i <= i <= t.len() && like_std(t, p, i, j + 1));
            } else {
                assert(like_std(t, p, i + 1, j));
                let k = choose|k: int| i + 1 <= k <= t.len() && #[trigger] like_std(t, p, k, j + 1);
                assert(i <= k <= t.len() && like_std(t, p, k, j + 1));
            }
        }
    } else {
        if like_std(t, p, i, j) {
            assert(like_std(t, p, i, j + 1));
        }
        if exists|k: int| i <= k <= t.len() && #[trigger] like_std(t, p, k, j + 1) {
            let k = choose|k: int| i <= k <= t.len() && #[trigger] like_std(t, p, k, j + 1);
            assert(k == i);
        }
    }
}

/// The characters that the tokens `p[j..]` need at least: one per token that is not `%`.
pub open spec fn nreq(p: Seq<LikeTok>, j: int) -> int
    decreases p.len() - j,
{
    if j < 0 || j >= p.len() { 0 } else { nreq(p, j + 1) + (if p[j] is Any { 0int } else { 1int }) }
}

/// A text that `p[j..]` matches from `i` has at least `nreq(p, j)` characters left.
pub proof fn lemma_nreq(t: Seq<Seq<u8>>, p: Seq<LikeTok>, i: int, j: int)
    requires 0 <= j, like_std(t, p, i, j),
    ensures t.len() - i >= nreq(p, j),
    decreases (t.len() - i) + (p.len() - j),
{
    if j < p.len() {
        match p[j] {
            LikeTok::Lit(c) => { lemma_nreq(t, p, i + 1, j + 1); },
            LikeTok::One => { lemma_nreq(t, p, i + 1, j + 1); },
            LikeTok::Any => {
                if like_std(t, p, i, j + 1) { lemma_nreq(t, p, i, j + 1); } else { lemma_nreq(t, p, i + 1, j); }
            },
            LikeTok::Dangling => {},
        }
    }
}

/// A segment of `len` tokens without `%` from `j` needs its `len` characters and what the rest needs.
proof fn lemma_nreq_seg(kind: Seq<u8>, byte: Seq<u8>, m: int, p: Seq<LikeTok>, j: int, len: int)
    requires
        btoks_ok(kind, byte, m, p), 0 <= j, 0 <= len, j + len <= m,
        forall|d: int| 0 <= d < len ==> #[trigger] not_any_at(kind, j, d),
    ensures nreq(p, j) == len + nreq(p, j + len),
    decreases len,
{
    if len > 0 {
        assert(not_any_at(kind, j, 0));
        assert(!(p[j] is Any)) by {
            match p[j] { LikeTok::Lit(c) => {}, LikeTok::One => {}, LikeTok::Any => {}, LikeTok::Dangling => {} }
        }
        assert forall|d: int| 0 <= d < len - 1 implies #[trigger] not_any_at(kind, j + 1, d) by {
            assert(not_any_at(kind, j, d + 1));
        }
        lemma_nreq_seg(kind, byte, m, p, j + 1, len - 1);
    }
}

/// `need[x]` is `nreq(p, x)` for every `x` in `0 ..= m`.
pub open spec fn need_ok(need: Seq<usize>, p: Seq<LikeTok>, m: int) -> bool {
    need.len() == m + 1 && forall|x: int| 0 <= x <= m ==> #[trigger] need[x] as int == nreq(p, x)
}

/// The characters each suffix of the tokens needs (`need_ok`), from the end.
pub fn need_of(kind: &Vec<u8>, m: usize, Ghost(byte): Ghost<Seq<u8>>, Ghost(p): Ghost<Seq<LikeTok>>) -> (need: Vec<usize>)
    requires btoks_ok(kind@, byte, m as int, p), m < usize::MAX,
    ensures need_ok(need@, p, m as int),
{
    let mut need: Vec<usize> = vec![0usize; m + 1];
    let mut j: usize = m;
    while j > 0
        invariant
            btoks_ok(kind@, byte, m as int, p), m < usize::MAX, j <= m, need@.len() == m + 1,
            forall|x: int| j <= x <= m ==> #[trigger] need@[x] as int == nreq(p, x) && nreq(p, x) <= m - x,
        decreases j,
    {
        let a: usize = if kind[j - 1] == 3 { 0 } else { 1 };
        proof {
            assert(need@[j as int] as int == nreq(p, j as int));
            match p[j - 1] { LikeTok::Lit(c) => {}, LikeTok::One => {}, LikeTok::Any => {}, LikeTok::Dangling => {} }
            assert(nreq(p, j - 1) == nreq(p, j as int) + a);
        }
        let v = need[j] + a;
        need.set(j - 1, v);
        j = j - 1;
    }
    proof { assert(nreq(p, m as int) == 0); }
    need
}

/// Token `j` against byte `b` (`no_unwind`).
#[inline(always)]
fn tmatch_exec(kind: &Vec<u8>, byte: &Vec<u8>, j: usize, b: u8) -> (r: bool)
    requires j < kind@.len(), j < byte@.len(),
    ensures r == tmatch(kind@, byte@, j as int, b),
    no_unwind
{
    let k = kind[j];
    k == 2 || (k == 0 && byte[j] == b)
}

/// Whether the `len` tokens from `j` match the text `bytes[s..e]` from its byte `i` (`no_unwind`).
#[inline(always)]
fn seg_exec(bytes: &[u8], s: usize, e: usize, kind: &Vec<u8>, byte: &Vec<u8>, m: usize, i: usize, j: usize, len: usize) -> (r: bool)
    requires s <= e <= bytes@.len(), kind@.len() == m, byte@.len() == m, j + len <= m, len <= e - s, i <= e - s - len,
    ensures r == segm(bytes@.subrange(s as int, e as int), kind@, byte@, i as int, j as int, len as int),
    no_unwind
{
    let ghost tb = bytes@.subrange(s as int, e as int);
    let mut d: usize = 0;
    while d < len
        invariant
            s <= e <= bytes@.len(), kind@.len() == m, byte@.len() == m, j + len <= m, len <= e - s, i <= e - s - len,
            tb == bytes@.subrange(s as int, e as int), d <= len,
            forall|d2: int| 0 <= d2 < d ==> #[trigger] tmd(tb, kind@, byte@, i as int, j as int, d2),
        decreases len - d,
    {
        let b = bytes[s + i + d];
        proof { assert(tb[i + d] == b); }
        if !tmatch_exec(kind, byte, j + d, b) {
            proof { assert(!tmd(tb, kind@, byte@, i as int, j as int, d as int)); }
            return false;
        }
        d = d + 1;
    }
    true
}

/// The equal-byte mask of a loaded word: bit `8 u + 7` is set exactly when byte `x + u` is `f`.
proof fn lemma_mask_bytes(bytes: Seq<u8>, x: int, w: u64, f: u8, mm: u64)
    requires
        0 <= x, x + 8 <= bytes.len(), mm == eqmask(w, spread(f as u64)),
        bytes[x] as u64 == w & 0xffu64,
        bytes[x + 1] as u64 == (w >> 8u64) & 0xffu64,
        bytes[x + 2] as u64 == (w >> 16u64) & 0xffu64,
        bytes[x + 3] as u64 == (w >> 24u64) & 0xffu64,
        bytes[x + 4] as u64 == (w >> 32u64) & 0xffu64,
        bytes[x + 5] as u64 == (w >> 40u64) & 0xffu64,
        bytes[x + 6] as u64 == (w >> 48u64) & 0xffu64,
        bytes[x + 7] as u64 == (w >> 56u64) & 0xffu64,
    ensures forall|u: int| 0 <= u < 8 ==> #[trigger] bit(mm, (8 * u + 7) as u64) == (bytes[x + u] == f),
{
    lemma_eqmask(w, f as u64);
    assert(bit(mm, 7u64) == (mm & 0x80u64 != 0)) by (bit_vector);
    assert(bit(mm, 15u64) == (mm & 0x8000u64 != 0)) by (bit_vector);
    assert(bit(mm, 23u64) == (mm & 0x800000u64 != 0)) by (bit_vector);
    assert(bit(mm, 31u64) == (mm & 0x80000000u64 != 0)) by (bit_vector);
    assert(bit(mm, 39u64) == (mm & 0x8000000000u64 != 0)) by (bit_vector);
    assert(bit(mm, 47u64) == (mm & 0x800000000000u64 != 0)) by (bit_vector);
    assert(bit(mm, 55u64) == (mm & 0x80000000000000u64 != 0)) by (bit_vector);
    assert(bit(mm, 63u64) == (mm & 0x8000000000000000u64 != 0)) by (bit_vector);
    assert forall|u: int| 0 <= u < 8 implies #[trigger] bit(mm, (8 * u + 7) as u64) == (bytes[x + u] == f) by {
        if u == 0 {} else if u == 1 {} else if u == 2 {} else if u == 3 {}
        else if u == 4 {} else if u == 5 {} else if u == 6 {} else {}
    }
}

/// The offset of the first of the 8 bytes `x .. x + 8` that is `f` (`ff == spread(f)`), or 8 when none is: one word
/// load, the equal-byte mask and its lowest set bit.
#[inline(always)]
fn first_eq8(bytes: &[u8], x: usize, f: u8, ff: u64) -> (r: usize)
    requires x + 8 <= bytes@.len(), x + 8 <= usize::MAX, ff == spread(f as u64),
    ensures
        r <= 8,
        forall|u: int| 0 <= u < r ==> #[trigger] bytes@[x + u] != f,
        r < 8 ==> bytes@[x + r] == f,
{
    let w = load8(bytes, x);
    let v = w ^ ff;
    let mm = !((v & 0x7f7f7f7f7f7f7f7fu64).wrapping_add(0x7f7f7f7f7f7f7f7fu64) | v) & 0x8080808080808080u64;
    proof {
        assert(mm == eqmask(w, ff));
        lemma_mask_bytes(bytes@, x as int, w, f, mm);
    }
    if mm == 0 {
        proof {
            assert forall|u: int| 0 <= u < 8 implies #[trigger] bytes@[x + u] != f by {
                assert(bit(mm, (8 * u + 7) as u64) == (bytes@[x + u] == f));
                crate::agent::common::bitset::lemma_bit_zero((8 * u + 7) as u64);
            }
        }
        return 8;
    }
    proof { lemma_first_bit(mm); }
    let tz = tz64(mm) as u64;
    let r = (tz >> 3u64) as usize;
    proof {
        assert(bit(mm, tz));
        assert(mm & 0x7f7f7f7f7f7f7f7fu64 == 0u64) by (bit_vector)
            requires mm == !((v & 0x7f7f7f7f7f7f7f7fu64).wrapping_add(0x7f7f7f7f7f7f7f7fu64) | v) & 0x8080808080808080u64;
        assert(tz & 7u64 == 7u64) by (bit_vector)
            requires tz < 64u64, (mm >> tz) & 1u64 == 1u64, mm & 0x7f7f7f7f7f7f7f7fu64 == 0u64;
        assert(8 * (tz >> 3u64) + 7 == tz) by (bit_vector) requires tz & 7u64 == 7u64, tz < 64u64;
        assert(r < 8);
        assert(bit(mm, (8 * (r as int) + 7) as u64));
        assert forall|u: int| 0 <= u < r implies #[trigger] bytes@[x + u] != f by {
            assert(((8 * u + 7) as u64) < tz);
            assert(!bit(mm, (8 * u + 7) as u64));
        }
    }
    r
}

/// Whether the ASCII text `bytes[s..e]` matches the tokens `p`: the segments between `%`s, each middle
/// one at its leftmost occurrence (see above). The same answer as `dp_match`.
pub fn greedy_match(bytes: &[u8], s: usize, e: usize, kind: &Vec<u8>, byte: &Vec<u8>, m: usize, need: &Vec<usize>, Ghost(p): Ghost<Seq<LikeTok>>) -> (r: bool)
    requires s <= e <= bytes@.len(), btoks_ok(kind@, byte@, m as int, p), need_ok(need@, p, m as int),
    ensures r == like_std(asc(bytes@.subrange(s as int, e as int)), p, 0, 0),
{
    let ghost tb = bytes@.subrange(s as int, e as int);
    let ghost t = asc(tb);
    let n = e - s;
    proof { assert(t.len() == n); }
    let mut i: usize = 0;
    let mut j: usize = 0;
    // the leading segment, at the start
    while j < m && kind[j] != 3
        invariant
            s <= e <= bytes@.len(), btoks_ok(kind@, byte@, m as int, p), n == e - s, tb == bytes@.subrange(s as int, e as int),
            t == asc(tb), t.len() == n, i <= n, j <= m,
            like_std(t, p, 0, 0) == like_std(t, p, i as int, j as int),
        decreases m - j,
    {
        proof { lemma_tok_step(tb, kind@, byte@, m as int, p, i as int, j as int); }
        if i < n {
            let b = bytes[s + i];
            proof { assert(tb[i as int] == b); }
            if tmatch_exec(kind, byte, j, b) {
                i = i + 1;
                j = j + 1;
            } else {
                return false;
            }
        } else {
            return false;
        }
    }
    if j == m {
        return i == n;
    }
    loop
        invariant
            s <= e <= bytes@.len(), btoks_ok(kind@, byte@, m as int, p), n == e - s, tb == bytes@.subrange(s as int, e as int),
            t == asc(tb), t.len() == n, i <= n, j < m, kind@[j as int] == 3, need_ok(need@, p, m as int),
            like_std(t, p, 0, 0) == like_std(t, p, i as int, j as int),
        decreases m - j,
    {
        proof {
            lemma_kind_any(kind@, byte@, m as int, p, j as int);
            lemma_any_exists(t, p, i as int, j as int);
        }
        if j + 1 == m {
            // a trailing `%`
            proof { assert(like_std(t, p, n as int, m as int)); }
            return true;
        }
        if kind[j + 1] == 3 {
            // `%%` is `%`
            proof {
                lemma_kind_any(kind@, byte@, m as int, p, j + 1);
                if like_std(t, p, i as int, j as int) {
                    let k = choose|k: int| i <= k <= t.len() && #[trigger] like_std(t, p, k, j + 1);
                    lemma_any_mono(t, p, i as int, k, j + 1);
                }
                if like_std(t, p, i as int, j + 1) {
                    assert(i <= i <= t.len() && like_std(t, p, i as int, j + 1));
                }
            }
            j = j + 1;
        } else {
            // the segment `j + 1 .. f`
            let mut f = j + 2;
            proof { assert(not_any_at(kind@, j + 1, 0)); }
            while f < m && kind[f] != 3
                invariant
                    j + 2 <= f <= m, kind@.len() == m,
                    forall|d: int| 0 <= d < f - (j + 1) ==> #[trigger] not_any_at(kind@, j + 1, d),
                decreases m - f,
            {
                proof {
                    assert forall|d: int| 0 <= d < f + 1 - (j + 1) implies #[trigger] not_any_at(kind@, j + 1, d) by {
                        if d == f - (j + 1) { assert(kind@[j + 1 + d] == kind@[f as int]); }
                    }
                }
                f = f + 1;
            }
            let len = f - (j + 1);
            proof {
                assert forall|k: int| i <= k <= n implies #[trigger] like_std(t, p, k, j + 1)
                    == (segm(tb, kind@, byte@, k, j + 1, len as int) && like_std(t, p, k + len, f as int)) by {
                    lemma_seg(tb, kind@, byte@, m as int, p, k, j + 1, len as int);
                }
            }
            if f == m {
                // the last segment, at the end
                if len > n - i {
                    proof {
                        if like_std(t, p, i as int, j as int) {
                            let k = choose|k: int| i <= k <= t.len() && #[trigger] like_std(t, p, k, j + 1);
                            assert(segm(tb, kind@, byte@, k, j + 1, len as int));
                        }
                    }
                    return false;
                }
                let k = n - len;
                let r = seg_exec(bytes, s, e, kind, byte, m, k, j + 1, len);
                proof {
                    assert(like_std(t, p, n as int, m as int));
                    if like_std(t, p, i as int, j as int) {
                        let k2 = choose|k2: int| i <= k2 <= t.len() && #[trigger] like_std(t, p, k2, j + 1);
                        assert(segm(tb, kind@, byte@, k2, j + 1, len as int));
                        assert(like_std(t, p, k2 + len, m as int));
                        assert(k2 == k);
                    }
                    if r {
                        assert(like_std(t, p, k as int, j + 1));
                    }
                }
                return r;
            }
            // a middle segment: its leftmost occurrence from `i`, among the positions that leave the characters the
            // rest of the pattern needs (`nd`: a later occurrence cannot match)
            proof {
                lemma_kind_any(kind@, byte@, m as int, p, f as int);
                lemma_nreq_seg(kind@, byte@, m as int, p, j + 1, len as int);
                assert(need@[f as int] as int == nreq(p, f as int));
                assert(need@[j + 1] as int == nreq(p, j + 1));
            }
            let nd = need[j + 1];
            // a segment that starts with a literal byte `b0` can only start where `b0` is: the search skips to the
            // next `b0` (`first_eq8`) before the segment is compared
            let fl = kind[j + 1] == 0;
            let b0 = byte[j + 1];
            let ff = (b0 as u64) | (b0 as u64) << 8u64 | (b0 as u64) << 16u64 | (b0 as u64) << 24u64 | (b0 as u64) << 32u64
                | (b0 as u64) << 40u64 | (b0 as u64) << 48u64 | (b0 as u64) << 56u64;
            let mut k = i;
            let mut found = false;
            while !found && nd <= n - k
                invariant
                    s <= e <= bytes@.len(), kind@.len() == m, byte@.len() == m, n == e - s, tb == bytes@.subrange(s as int, e as int),
                    i <= k <= n, j + 1 + len <= m, len >= 1, len <= nd, nd as int == nreq(p, j + 1) && nd as int == len + nreq(p, f as int), fl == (kind@[j + 1] == 0), b0 == byte@[j + 1], ff == spread(b0 as u64),
                    found ==> len <= n - k && segm(tb, kind@, byte@, k as int, j + 1, len as int),
                    forall|k2: int| i <= k2 < k ==> !#[trigger] segm(tb, kind@, byte@, k2, j + 1, len as int),
                decreases n - k + (if found { 0int } else { 1int }),
            {
                let ghost k0 = k;
                if fl {
                    // to the next `b0`: 8 bytes a step by their equal-byte mask, the last bytes one by one
                    let mut hitb = false;
                    while !hitb && nd <= n - k
                        invariant
                            s <= e <= bytes@.len(), kind@.len() == m, byte@.len() == m, n == e - s,
                            tb == bytes@.subrange(s as int, e as int), i <= k <= n, j + 1 + len <= m, len >= 1, len <= nd, k0 <= k,
                            nd as int == nreq(p, j + 1) && nd as int == len + nreq(p, f as int),
                            kind@[j + 1] == 0, b0 == byte@[j + 1], ff == spread(b0 as u64),
                            forall|k2: int| i <= k2 < k ==> !#[trigger] segm(tb, kind@, byte@, k2, j + 1, len as int),
                        decreases n - k + (if hitb { 0int } else { 1int }),
                    {
                        if n - k >= 8 {
                            let r = first_eq8(bytes, s + k, b0, ff);
                            proof {
                                assert forall|k2: int| i <= k2 < k + r implies !#[trigger] segm(tb, kind@, byte@, k2, j + 1, len as int) by {
                                    if k2 >= k {
                                        assert(bytes@[s + k + (k2 - k)] != b0);
                                        assert(tb[k2] == bytes@[s + k2]);
                                        assert(!tmd(tb, kind@, byte@, k2, j + 1, 0));
                                    }
                                }
                            }
                            k = k + r;
                            if r < 8 {
                                hitb = true;
                            }
                        } else if bytes[s + k] != b0 {
                            proof {
                                assert(tb[k as int] == bytes@[s + k]);
                                assert(!tmd(tb, kind@, byte@, k as int, j + 1, 0));
                            }
                            k = k + 1;
                        } else {
                            hitb = true;
                        }
                    }
                }
                if nd <= n - k {
                    if fl && len == 1 && bytes[s + k] == b0 {
                        // the byte found is the whole segment
                        proof {
                            assert(tb[k as int] == bytes@[s + k]);
                            assert(tmd(tb, kind@, byte@, k as int, j + 1, 0));
                        }
                        found = true;
                    } else if seg_exec(bytes, s, e, kind, byte, m, k, j + 1, len) {
                        found = true;
                    } else {
                        k = k + 1;
                    }
                }
            }
            if !found {
                proof {
                    if like_std(t, p, i as int, j as int) {
                        let k2 = choose|k2: int| i <= k2 <= t.len() && #[trigger] like_std(t, p, k2, j + 1);
                        assert(segm(tb, kind@, byte@, k2, j + 1, len as int));
                        assert(like_std(t, p, k2 + len, f as int));
                        lemma_nreq(t, p, k2 + len, f as int);
                    }
                }
                return false;
            }
            proof {
                if like_std(t, p, i as int, j as int) {
                    let k2 = choose|k2: int| i <= k2 <= t.len() && #[trigger] like_std(t, p, k2, j + 1);
                    assert(segm(tb, kind@, byte@, k2, j + 1, len as int));
                    assert(k2 >= k);
                    lemma_any_mono(t, p, k + len, k2 + len, f as int);
                }
                if like_std(t, p, k + len, f as int) {
                    assert(like_std(t, p, k as int, j + 1));
                }
            }
            i = k + len;
            j = f;
        }
    }
}

} // verus!
