//! `LIKE` without a dangling escape by greedy segments over a text's characters, each segment found by a bit-parallel scan.
//!
//! A pattern is `S0 % S1 % ... % Sk`, each `Sg` a run of literal and `_` tokens (`seg_run`). `S0` is matched at the
//! text's start, each middle segment at its leftmost place after the previous one (`lemma_from_mid`: a later place
//! leaves less text, so the leftmost one decides), and the last at the text's end (`lemma_from_last`); the standard
//! meaning `like_std` is PostgreSQL's matcher without a dangling escape (`bridge::fns::like::lemma_like_mt_std`).
//!
//! The scan of a segment of `len` tokens (`seg_scan`, Shift-And) keeps a state of `w = ceil(len / 64)` words: bit `r`
//! says that the segment's first `r + 1` tokens take the last `r + 1` characters. A character shifts the state by one
//! bit and ANDs the character's mask (bit `r`: token `r` takes it), so each character costs `O(w)` whatever the text
//! repeats. Masks of one-byte characters come from a table of 256 rows of `w` words (`SegTab`); a character of
//! several bytes compares its bytes with each literal token.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::chars::*;
use crate::spec::fns::like::*;
use crate::exec::fns::like::{ETok, view_toks, view_tok};
use crate::bridge::fns::like::{no_dangling, std_from, lemma_like_mt_std, lemma_std_any};
use crate::agent::common::like_text::*;
use crate::agent::common::zeroed::zeros_u64;
use crate::agent::common::segments::like_of;

verus! {

// ------------------------------------------------------------------------------------------------ the spec

/// Token `tk` takes the character `c`: a literal `c`, or `_`.
pub open spec fn takes(tk: LikeTok, c: Seq<u8>) -> bool {
    match tk {
        LikeTok::Lit(x) => x == c,
        LikeTok::One => true,
        _ => false,
    }
}

/// A token of a segment: a literal or `_`.
pub open spec fn plain(tk: LikeTok) -> bool {
    tk is Lit || tk is One
}

/// The tokens `p[j..j + len)` take the characters `t[s..s + len)` one by one.
pub open spec fn seg_at(t: Seq<Seq<u8>>, p: Seq<LikeTok>, j: int, len: int, s: int) -> bool {
    &&& 0 <= s && s + len <= t.len()
    &&& forall|r: int| 0 <= r < len ==> #[trigger] takes(p[j + r], t[s + r])
}

/// `p[j..j + len)` is a whole segment: plain tokens, then `%` or the pattern's end.
pub open spec fn seg_run(p: Seq<LikeTok>, j: int, len: int) -> bool {
    &&& 0 <= j && 1 <= len && j + len <= p.len()
    &&& forall|r: int| 0 <= r < len ==> plain(#[trigger] p[j + r])
    &&& j + len < p.len() ==> p[j + len] is Any
}

/// Bit `r` of the words `v[base..]` (bit `r % 64` of word `base + r / 64`).
pub open spec fn wbit(v: Seq<u64>, base: int, r: int) -> bool {
    bitv(v, base + r / 64, r % 64)
}

/// Bit `b` of word `x`.
pub open spec fn bitv(v: Seq<u64>, x: int, b: int) -> bool {
    (v[x] >> (b as u64)) & 1u64 == 1u64
}

/// The scan table of one segment: row `c` (`w` words from `c * w`) has bit `r` when token `r` takes the one-byte
/// character `c`; no bit at or past `len`.
/// `one`: bit `r` when token `r` is `_`; `lit1`: every literal of the segment is one byte (then a character of
/// several bytes is taken by the `_` tokens only, and its mask is `one`).
pub struct SegTab {
    pub j: usize,
    pub len: usize,
    pub w: usize,
    pub tab: Vec<u64>,
    pub one: Vec<u64>,
    pub lit1: bool,
}

pub open spec fn tab_ok(p: Seq<LikeTok>, st: SegTab) -> bool {
    &&& seg_run(p, st.j as int, st.len as int)
    &&& st.w >= 1 && st.len <= 64 * st.w
    &&& st.tab@.len() == 256 * st.w
    &&& forall|c: int, r: int| 0 <= c < 256 && 0 <= r < 64 * st.w ==>
            #[trigger] wbit(st.tab@, c * st.w, r) == (r < st.len && takes(p[st.j + r], seq![c as u8]))
    &&& st.one@.len() == st.w
    &&& forall|r: int| 0 <= r < 64 * st.w ==> #[trigger] wbit(st.one@, 0, r) == (r < st.len && p[st.j + r] is One)
    &&& st.lit1 ==> forall|r: int| 0 <= r < st.len ==> (#[trigger] p[st.j + r] is Lit ==> p[st.j + r]->Lit_0.len() == 1)
}

/// A pattern prepared for the segment matcher: the table of each segment after a `%` (`seg_of[j]` for the segment
/// starting at token `j`).
pub struct Shift {
    pub segs: Vec<SegTab>,
    pub seg_of: Vec<usize>,
    pub wmax: usize,
}

pub open spec fn shift_ok(p: Seq<LikeTok>, sh: Shift) -> bool {
    &&& no_dangling(p)
    &&& sh.seg_of@.len() == p.len() && sh.wmax >= 1
    &&& forall|g: int| 0 <= g < sh.segs@.len() ==> tab_ok(p, #[trigger] sh.segs@[g]) && sh.segs@[g].w <= sh.wmax
    &&& forall|j: int| #![trigger sh.seg_of@[j]] 1 <= j < p.len() && p[j - 1] is Any && plain(p[j]) ==>
            sh.seg_of@[j] < sh.segs@.len() && sh.segs@[sh.seg_of@[j] as int].j == j
}

// ------------------------------------------------------------------------------------------------ matching lemmas

/// The lazy view has one character per start.
proof fn lemma_lv_len(b: Seq<u8>, a: int, e: int)
    ensures lv(b, a, e).len() == nl(b, a, e),
{
}

/// A segment one token longer: one more character taken.
proof fn lemma_seg_grow(t: Seq<Seq<u8>>, p: Seq<LikeTok>, j: int, r: int, s: int)
    requires 0 <= r, 0 <= s,
    ensures seg_at(t, p, j, r + 1, s) == (seg_at(t, p, j, r, s) && s + r < t.len() && takes(p[j + r], t[s + r])),
{
    if seg_at(t, p, j, r, s) && s + r < t.len() && takes(p[j + r], t[s + r]) {
        assert forall|r2: int| 0 <= r2 < r + 1 implies #[trigger] takes(p[j + r2], t[s + r2]) by {
            if r2 < r { assert(takes(p[j + r2], t[s + r2])); }
        }
    }
    if seg_at(t, p, j, r + 1, s) {
        assert(takes(p[j + r], t[s + r]));
        assert forall|r2: int| 0 <= r2 < r implies #[trigger] takes(p[j + r2], t[s + r2]) by {
            assert(takes(p[j + r2], t[s + r2]));
        }
    }
}

/// A segment without its first token: the rest from the next character.
proof fn lemma_seg_tail(t: Seq<Seq<u8>>, p: Seq<LikeTok>, j: int, len: int, s: int)
    requires 1 <= len, 0 <= s,
    ensures seg_at(t, p, j, len, s) == (s < t.len() && takes(p[j], t[s]) && seg_at(t, p, j + 1, len - 1, s + 1)),
{
    if seg_at(t, p, j, len, s) {
        assert(takes(p[j + 0], t[s + 0]));
        assert forall|r: int| 0 <= r < len - 1 implies #[trigger] takes(p[j + 1 + r], t[s + 1 + r]) by {
            assert(takes(p[j + (r + 1)], t[s + (r + 1)]));
            assert(j + (r + 1) == j + 1 + r && s + (r + 1) == s + 1 + r);
        }
    }
    if s < t.len() && takes(p[j], t[s]) && seg_at(t, p, j + 1, len - 1, s + 1) {
        assert forall|r: int| 0 <= r < len implies #[trigger] takes(p[j + r], t[s + r]) by {
            if r > 0 {
                assert(takes(p[j + 1 + (r - 1)], t[s + 1 + (r - 1)]));
                assert(j + 1 + (r - 1) == j + r && s + 1 + (r - 1) == s + r);
            } else {
                assert(j + r == j && s + r == s);
            }
        }
    }
}

/// The standard meaning over `len` plain tokens: they take the next `len` characters, then the rest matches.
proof fn lemma_std_run(t: Seq<Seq<u8>>, p: Seq<LikeTok>, s: int, j: int, len: int)
    requires 0 <= s <= t.len(), 0 <= j, 0 <= len, j + len <= p.len(), forall|r: int| 0 <= r < len ==> plain(#[trigger] p[j + r]),
    ensures like_std(t, p, s, j) == (seg_at(t, p, j, len, s) && like_std(t, p, s + len, j + len)),
    decreases len,
{
    if len > 0 {
        assert(plain(p[j + 0]));
        lemma_seg_tail(t, p, j, len, s);
        if s < t.len() {
            assert forall|r: int| 0 <= r < len - 1 implies plain(#[trigger] p[j + 1 + r]) by {
                assert(plain(p[j + (r + 1)]));
                assert(j + (r + 1) == j + 1 + r);
            }
            lemma_std_run(t, p, s + 1, j + 1, len - 1);
            assert(s + 1 + (len - 1) == s + len && j + 1 + (len - 1) == j + len);
        }
    }
}

/// A later start is a stronger requirement.
proof fn lemma_from_mono(t: Seq<Seq<u8>>, p: Seq<LikeTok>, i: int, i2: int, j: int)
    requires i <= i2, std_from(t, p, i2, j),
    ensures std_from(t, p, i, j),
{
    let k = choose|k: int| i2 <= k <= t.len() && #[trigger] like_std(t, p, k, j);
    assert(i <= k <= t.len() && like_std(t, p, k, j));
}

/// `%` at `j`: it can be dropped.
proof fn lemma_from_any(t: Seq<Seq<u8>>, p: Seq<LikeTok>, i: int, j: int)
    requires 0 <= i <= t.len(), 0 <= j < p.len(), p[j] is Any,
    ensures std_from(t, p, i, j) == std_from(t, p, i, j + 1),
{
    if std_from(t, p, i, j) {
        let k = choose|k: int| i <= k <= t.len() && #[trigger] like_std(t, p, k, j);
        lemma_std_any(t, p, k, j);
        lemma_from_mono(t, p, i, k, j + 1);
    }
    if std_from(t, p, i, j + 1) {
        let k = choose|k: int| i <= k <= t.len() && #[trigger] like_std(t, p, k, j + 1);
        lemma_std_any(t, p, k, j);
        assert(std_from(t, p, k, j + 1));
        assert(like_std(t, p, k, j));
    }
}

/// Nothing left of the pattern: the text's end matches.
proof fn lemma_from_end(t: Seq<Seq<u8>>, p: Seq<LikeTok>, i: int)
    requires 0 <= i <= t.len(),
    ensures std_from(t, p, i, p.len() as int),
{
    assert(like_std(t, p, t.len() as int, p.len() as int));
}

/// A middle segment (`%` after it) whose leftmost place from `i` is `k`: what is left is the rest after it.
proof fn lemma_from_mid(t: Seq<Seq<u8>>, p: Seq<LikeTok>, i: int, j: int, len: int, k: int)
    requires
        0 <= i <= k, seg_run(p, j, len), j + len < p.len(), seg_at(t, p, j, len, k),
        forall|s: int| i <= s < k ==> !#[trigger] seg_at(t, p, j, len, s),
    ensures std_from(t, p, i, j) == std_from(t, p, k + len, j + len + 1),
{
    lemma_std_run(t, p, k, j, len);
    lemma_std_any(t, p, k + len, j + len);
    if std_from(t, p, i, j) {
        let k2 = choose|k2: int| i <= k2 <= t.len() && #[trigger] like_std(t, p, k2, j);
        lemma_std_run(t, p, k2, j, len);
        assert(seg_at(t, p, j, len, k2));
        assert(k <= k2);
        lemma_std_any(t, p, k2 + len, j + len);
        lemma_from_mono(t, p, k + len, k2 + len, j + len + 1);
    }
    if std_from(t, p, k + len, j + len + 1) {
        assert(like_std(t, p, k, j));
    }
}

/// A middle segment with no place from `i`: no match.
proof fn lemma_from_none(t: Seq<Seq<u8>>, p: Seq<LikeTok>, i: int, j: int, len: int)
    requires 0 <= i, seg_run(p, j, len), forall|s: int| i <= s ==> !#[trigger] seg_at(t, p, j, len, s),
    ensures !std_from(t, p, i, j),
{
    if std_from(t, p, i, j) {
        let k2 = choose|k2: int| i <= k2 <= t.len() && #[trigger] like_std(t, p, k2, j);
        lemma_std_run(t, p, k2, j, len);
        assert(seg_at(t, p, j, len, k2));
    }
}

/// Every character has a byte: the characters from `i` on are at most the bytes from their start.
proof fn lemma_chars_le_bytes(b: Seq<u8>, a: int, e: int, i: int, i2: int)
    requires lazy_ok(b, a, e), 0 <= i <= i2 <= nl(b, a, e),
    ensures ls(b, a, e, i2) - ls(b, a, e, i) >= i2 - i, ls(b, a, e, nl(b, a, e)) == e,
    decreases i2 - i,
{
    lemma_ls_end(b, a, e, nl(b, a, e));
    if i < i2 {
        lemma_ls_end(b, a, e, i2 - 1);
        lemma_chars_le_bytes(b, a, e, i, i2 - 1);
    }
}

/// The last segment: it must take the text's last `len` characters, starting at or after `i`.
proof fn lemma_from_last(t: Seq<Seq<u8>>, p: Seq<LikeTok>, i: int, j: int, len: int)
    requires 0 <= i <= t.len(), seg_run(p, j, len), j + len == p.len(),
    ensures std_from(t, p, i, j) == (i <= t.len() - len && seg_at(t, p, j, len, t.len() - len)),
{
    let n = t.len() as int;
    if std_from(t, p, i, j) {
        let k2 = choose|k2: int| i <= k2 <= n && #[trigger] like_std(t, p, k2, j);
        lemma_std_run(t, p, k2, j, len);
    }
    if i <= n - len && seg_at(t, p, j, len, n - len) {
        lemma_std_run(t, p, n - len, j, len);
        assert(like_std(t, p, n - len, j));
    }
}

// ------------------------------------------------------------------------------------------------ bit lemmas

proof fn lemma_bv_set(x: u64, b: u64, b2: u64)
    requires b < 64, b2 < 64,
    ensures ((x | (1u64 << b)) >> b2) & 1u64 == (if b2 == b { 1u64 } else { (x >> b2) & 1u64 }),
{
    assert(((x | (1u64 << b)) >> b2) & 1u64 == (if b2 == b { 1u64 } else { (x >> b2) & 1u64 })) by (bit_vector)
        requires b < 64, b2 < 64;
}

proof fn lemma_bv_zero(b: u64)
    ensures (0u64 >> b) & 1u64 != 1u64,
{
    assert((0u64 >> b) & 1u64 != 1u64) by (bit_vector);
}

/// One word of the shift: the low bit comes from `y`'s top bit (`y` the word below) and every other from the bit
/// below it, then ANDed with the mask word `m`.
proof fn lemma_bv_shift(x: u64, y: u64, m: u64, b: u64)
    requires b < 64,
    ensures
        ((((x << 1u64) | (y >> 63u64)) & m) >> b) & 1u64 == 1u64 <==>
            ((if b == 0 { (y >> 63u64) & 1u64 == 1u64 } else { (x >> ((b - 1) as u64)) & 1u64 == 1u64 }) && (m >> b) & 1u64 == 1u64),
{
    assert(((((x << 1u64) | (y >> 63u64)) & m) >> b) & 1u64 == 1u64 <==>
        ((if b == 0 { (y >> 63u64) & 1u64 == 1u64 } else { (x >> ((b - 1) as u64)) & 1u64 == 1u64 }) && (m >> b) & 1u64 == 1u64))
        by (bit_vector) requires b < 64;
}

/// The lowest word of the shift: a new start at bit 0.
proof fn lemma_bv_shift0(x: u64, m: u64, b: u64)
    requires b < 64,
    ensures
        ((((x << 1u64) | 1u64) & m) >> b) & 1u64 == 1u64 <==>
            ((b == 0 || (x >> ((b - 1) as u64)) & 1u64 == 1u64) && (m >> b) & 1u64 == 1u64),
{
    assert(((((x << 1u64) | 1u64) & m) >> b) & 1u64 == 1u64 <==>
        ((b == 0 || (x >> ((b - 1) as u64)) & 1u64 == 1u64) && (m >> b) & 1u64 == 1u64)) by (bit_vector) requires b < 64;
}

/// The change flag of the shift: no bit of `a | (x ^ y)` means no change so far and `x == y`.
proof fn lemma_bv_same(a: u64, x: u64, y: u64)
    ensures (a | (x ^ y)) == 0u64 ==> a == 0u64 && x == y,
{
    assert((a | (x ^ y)) == 0u64 ==> a == 0u64 && x == y) by (bit_vector);
}

/// Bit `r` lies in word `r / 64`; bit `r - 1` in the same word or, at bit 0, at the top of the word below.
proof fn lemma_idx(r: int)
    requires r >= 0,
    ensures
        r == 64 * (r / 64) + r % 64, 0 <= r % 64 < 64, r / 64 >= 0,
        r >= 1 && r % 64 != 0 ==> (r - 1) / 64 == r / 64 && (r - 1) % 64 == r % 64 - 1,
        r >= 1 && r % 64 == 0 ==> (r - 1) / 64 == r / 64 - 1 && (r - 1) % 64 == 63,
{
}

proof fn lemma_row(c: int, w: int, k: int)
    requires 0 <= c < 256, 0 <= k < w,
    ensures 0 <= c * w + k < 256 * w, c * w + w <= 256 * w, 0 <= c * w,
{
    assert(0 <= c * w + k < 256 * w && c * w + w <= 256 * w && 0 <= c * w) by (nonlinear_arith)
        requires 0 <= c < 256, 0 <= k < w;
}

/// Set bit `r` of the words from `base`: that bit set, every other bit of the vector unchanged.
fn set_bit(v: &mut Vec<u64>, base: usize, r: usize)
    requires base + r / 64 < old(v)@.len(),
    ensures
        final(v)@.len() == old(v)@.len(), final(v)@ == old(v)@.update(base + r / 64, old(v)@[base + r / 64] | (1u64 << ((r % 64) as u64))),
        wbit(final(v)@, base as int, r as int),
        forall|x: int, b: int| 0 <= x < old(v)@.len() && 0 <= b < 64 && (x != base + r / 64 || b != r % 64) ==>
            #[trigger] bitv(final(v)@, x, b) == bitv(old(v)@, x, b),
{
    let vl = v.len();
    let x = base + r / 64;
    let b = (r % 64) as u64;
    let old_w = v[x];
    v[x] = old_w | (1u64 << b);
    proof {
        lemma_bv_set(old_w, b, b);
        assert forall|x2: int, b2: int| 0 <= x2 < old(v)@.len() && 0 <= b2 < 64 && (x2 != base + r / 64 || b2 != r % 64) implies
            #[trigger] bitv(v@, x2, b2) == bitv(old(v)@, x2, b2) by {
            if x2 == x { lemma_bv_set(old_w, b, b2 as u64); }
        }
    }
}

// ------------------------------------------------------------------------------------------------ building

/// The length of the segment starting at token `j` (plain tokens until `%` or the end).
fn seg_len(p: &Vec<ETok>, j: usize) -> (len: usize)
    requires j < p@.len(), plain(view_toks(p@)[j as int]), no_dangling(view_toks(p@)),
    ensures seg_run(view_toks(p@), j as int, len as int),
{
    let ghost pv = view_toks(p@);
    let mut k = j + 1;
    while k < p.len() && !(match &p[k] { ETok::Any => true, _ => false })
        invariant
            j < k <= p@.len(), pv == view_toks(p@), no_dangling(pv),
            forall|r: int| 0 <= r < k - j ==> plain(#[trigger] pv[j + r]),
        decreases p@.len() - k,
    {
        proof {
            assert(pv[k as int] == view_tok(p@[k as int]));
            assert(!(pv[k as int] is Dangling));
            assert forall|r: int| 0 <= r < k + 1 - j implies plain(#[trigger] pv[j + r]) by {
                if r == k - j { assert(j + r == k); }
            }
        }
        k = k + 1;
    }
    proof {
        if k < p.len() { assert(pv[k as int] == view_tok(p@[k as int])); }
        assert(plain(pv[j + 0]));
    }
    k - j
}

/// The scan table of the segment of `len` tokens at `j`.
fn seg_tab(p: &Vec<ETok>, j: usize, len: usize) -> (st: SegTab)
    requires seg_run(view_toks(p@), j as int, len as int), len < 0x1000_0000,
    ensures tab_ok(view_toks(p@), st), st.j == j, st.len == len, st.w == (len + 63) / 64,
{
    let ghost pv = view_toks(p@);
    let pl = p.len();
    let w = (len + 63) / 64;
    let mut tab = zeros_u64(256 * w);
    let tl = tab.len();
    proof {
        assert forall|c: int, r: int| 0 <= c < 256 && 0 <= r < 64 * w implies !#[trigger] wbit(tab@, c * w, r) by {
            lemma_idx(r);
            lemma_row(c, w as int, r / 64);
            lemma_bv_zero((r % 64) as u64);
        }
    }
    let mut one = zeros_u64(w);
    let mut lit1 = true;
    proof {
        assert forall|r: int| 0 <= r < 64 * w implies !#[trigger] wbit(one@, 0, r) by {
            lemma_idx(r);
            assert(r / 64 < w) by (nonlinear_arith) requires r < 64 * w, r == 64 * (r / 64) + r % 64, 0 <= r % 64;
            lemma_bv_zero((r % 64) as u64);
        }
    }
    let mut r: usize = 0;
    while r < len
        invariant
            r <= len, len < 0x1000_0000, w == (len + 63) / 64, w >= 1, len <= 64 * w, tab@.len() == 256 * w, tl == tab@.len(), pl == p@.len(),
            pv == view_toks(p@), seg_run(pv, j as int, len as int),
            forall|c: int, r2: int| 0 <= c < 256 && 0 <= r2 < 64 * w ==>
                #[trigger] wbit(tab@, c * w, r2) == (r2 < r && takes(pv[j + r2], seq![c as u8])),
            one@.len() == w,
            forall|r2: int| 0 <= r2 < 64 * w ==> #[trigger] wbit(one@, 0, r2) == (r2 < r && pv[j + r2] is One),
            lit1 ==> forall|r2: int| 0 <= r2 < r ==> (#[trigger] pv[j + r2] is Lit ==> pv[j + r2]->Lit_0.len() == 1),
        decreases len - r,
    {
        proof { assert(pv[j + r] == view_tok(p@[j + r])); assert(plain(pv[j + r as int])); }
        let ghost t0 = tab@;
        let ghost o0 = one@;
        let is_one = match &p[j + r] { ETok::One => true, _ => false };
        if is_one {
            proof { lemma_idx(r as int); assert(r / 64 < w) by (nonlinear_arith) requires r < len, len <= 64 * w, r == 64 * (r / 64) + r % 64, 0 <= r % 64; }
            set_bit(&mut one, 0, r);
        }
        let lone = match &p[j + r] { ETok::Lit(v) => v.len() == 1, _ => true };
        if !lone {
            lit1 = false;
        }
        proof {
            assert forall|r2: int| 0 <= r2 < 64 * w implies #[trigger] wbit(one@, 0, r2) == (r2 < r + 1 && pv[j + r2] is One) by {
                lemma_idx(r2);
                assert(r2 / 64 < w) by (nonlinear_arith) requires r2 < 64 * w, r2 == 64 * (r2 / 64) + r2 % 64, 0 <= r2 % 64;
                assert(wbit(o0, 0, r2) == (r2 < r && pv[j + r2] is One));
                if is_one && !(r2 / 64 == r / 64 && r2 % 64 == r % 64) {
                    assert(bitv(one@, 0 + r2 / 64, r2 % 64) == bitv(o0, 0 + r2 / 64, r2 % 64));
                }
                if r2 / 64 == r / 64 && r2 % 64 == r % 64 { assert(r2 == r); }
            }
            if lit1 {
                assert forall|r2: int| 0 <= r2 < r + 1 implies (#[trigger] pv[j + r2] is Lit ==> pv[j + r2]->Lit_0.len() == 1) by {
                    if r2 == r as int && pv[j + r2] is Lit {
                        assert(pv[j + r2] == view_tok(p@[j + r]));
                    }
                }
            }
        }
        match &p[j + r] {
            ETok::One => {
                let mut c: usize = 0;
                while c < 256
                    invariant
                        c <= 256, r < len, len <= 64 * w, w >= 1, tab@.len() == 256 * w, t0.len() == 256 * w, tl == tab@.len(),
                        pv[j + r] is One,
                        one@.len() == w,
                        forall|r2: int| 0 <= r2 < 64 * w ==> #[trigger] wbit(one@, 0, r2) == (r2 < r + 1 && pv[j + r2] is One),
                        lit1 ==> forall|r2: int| 0 <= r2 < r + 1 ==> (#[trigger] pv[j + r2] is Lit ==> pv[j + r2]->Lit_0.len() == 1),
                        forall|c2: int, r2: int| 0 <= c2 < 256 && 0 <= r2 < 64 * w ==>
                            #[trigger] wbit(t0, c2 * w, r2) == (r2 < r && takes(pv[j + r2], seq![c2 as u8])),
                        forall|c2: int, r2: int| 0 <= c2 < 256 && 0 <= r2 < 64 * w ==>
                            #[trigger] wbit(tab@, c2 * w, r2) == (r2 < r + (if c2 < c { 1int } else { 0int })
                                && takes(pv[j + r2], seq![c2 as u8])),
                    decreases 256 - c,
                {
                    proof { lemma_idx(r as int); lemma_row(c as int, w as int, (r / 64) as int); }
                    let ghost t1 = tab@;
                    set_bit(&mut tab, c * w, r);
                    proof {
                        assert forall|c2: int, r2: int| 0 <= c2 < 256 && 0 <= r2 < 64 * w implies
                            #[trigger] wbit(tab@, c2 * w, r2) == (r2 < r + (if c2 < c + 1 { 1int } else { 0int })
                                && takes(pv[j + r2], seq![c2 as u8])) by {
                            lemma_idx(r2);
                            lemma_row(c2, w as int, r2 / 64);
                            assert(wbit(t1, c2 * w, r2) == (r2 < r + (if c2 < c { 1int } else { 0int }) && takes(pv[j + r2], seq![c2 as u8])));
                            if c2 * w + r2 / 64 == c * w + r / 64 && r2 % 64 == r % 64 {
                                // the same word and bit: the same row and token (rows are `w` words apart)
                                assert(c2 == c && r2 == r) by (nonlinear_arith)
                                    requires c2 * w + r2 / 64 == c * w + r / 64, r2 % 64 == r % 64, 0 <= r2 / 64 < w,
                                        0 <= r / 64 < w, r2 == 64 * (r2 / 64) + r2 % 64, r == 64 * (r / 64) + r % 64,
                                        0 <= c2, 0 <= c, w >= 1;
                            } else {
                                assert(bitv(tab@, c2 * w + r2 / 64, r2 % 64) == bitv(t1, c2 * w + r2 / 64, r2 % 64));
                            }
                        }
                    }
                    c = c + 1;
                }
            },
            ETok::Lit(v) => {
                if v.len() == 1 {
                    let c = v[0] as usize;
                    proof { lemma_idx(r as int); lemma_row(c as int, w as int, (r / 64) as int); }
                    set_bit(&mut tab, c * w, r);
                    proof {
                        assert forall|c2: int, r2: int| 0 <= c2 < 256 && 0 <= r2 < 64 * w implies
                            #[trigger] wbit(tab@, c2 * w, r2) == (r2 < r + 1 && takes(pv[j + r2], seq![c2 as u8])) by {
                            lemma_idx(r2);
                            lemma_row(c2, w as int, r2 / 64);
                            assert(wbit(t0, c2 * w, r2) == (r2 < r && takes(pv[j + r2], seq![c2 as u8])));
                            if c2 * w + r2 / 64 == c * w + r / 64 && r2 % 64 == r % 64 {
                                assert(c2 == c && r2 == r) by (nonlinear_arith)
                                    requires c2 * w + r2 / 64 == c * w + r / 64, r2 % 64 == r % 64, 0 <= r2 / 64 < w,
                                        0 <= r / 64 < w, r2 == 64 * (r2 / 64) + r2 % 64, r == 64 * (r / 64) + r % 64,
                                        0 <= c2, 0 <= c, w >= 1;
                                assert(v@ =~= seq![c2 as u8]);
                            } else {
                                assert(bitv(tab@, c2 * w + r2 / 64, r2 % 64) == bitv(t0, c2 * w + r2 / 64, r2 % 64));
                                if r2 == r {
                                    assert(c2 != c);
                                    assert(v@[0] != (seq![c2 as u8])[0]);
                                }
                            }
                        }
                    }
                } else {
                    proof {
                        assert forall|c2: int, r2: int| 0 <= c2 < 256 && 0 <= r2 < 64 * w implies
                            #[trigger] wbit(tab@, c2 * w, r2) == (r2 < r + 1 && takes(pv[j + r2], seq![c2 as u8])) by {
                            if r2 == r { assert(v@.len() != (seq![c2 as u8]).len()); }
                        }
                    }
                }
            },
            _ => {
                proof { assert(false); }
            },
        }
        r = r + 1;
    }
    SegTab { j, len, w, tab, one, lit1 }
}

/// Tokens of a segment after its first literal run up to which the character matcher of `like_text` stays linear:
/// it matches that rest again after each place where the run matches, so its cost per character is at most this.
pub const SHORT_REST: usize = 8;

/// The segment matcher for a pattern without a dangling escape that has a segment after a `%` whose tokens after its
/// first literal run are more than `SHORT_REST` (there `like_text` costs the row length times that rest), else
/// `None`.
pub fn shift_new(p: &Vec<ETok>) -> (r: Option<Shift>)
    ensures r matches Some(sh) ==> shift_ok(view_toks(p@), sh),
{
    let ghost pv = view_toks(p@);
    let n = p.len();
    // no dangling escape; a long rest after the first literal run of a segment after a `%`. `phase`: 3 before the
    // first `%`, 0 after a `%` (its leading `_`s), 1 in the segment's first literal run, 2 in the rest
    let mut phase: u8 = 3;
    let mut rest: usize = 0;
    let mut wanted = false;
    let mut k: usize = 0;
    while k < n
        invariant k <= n, n == p@.len(), pv == view_toks(p@), forall|k2: int| 0 <= k2 < k ==> !(#[trigger] pv[k2] is Dangling),
        decreases n - k,
    {
        proof { assert(pv[k as int] == view_tok(p@[k as int])); }
        match &p[k] {
            ETok::Dangling => { return None; },
            ETok::Any => { phase = 0; rest = 0; },
            ETok::One => {
                if phase == 1 { phase = 2; rest = 1; } else if phase == 2 && rest < SHORT_REST + 1 { rest = rest + 1; }
            },
            ETok::Lit(_) => {
                if phase == 0 { phase = 1; } else if phase == 2 && rest < SHORT_REST + 1 { rest = rest + 1; }
            },
        }
        if phase == 2 && rest > SHORT_REST {
            wanted = true;
        }
        k = k + 1;
    }
    if n == 0 || !wanted || n >= 0x1000_0000 {
        return None;
    }
    let mut segs: Vec<SegTab> = Vec::new();
    let mut seg_of: Vec<usize> = Vec::new();
    let mut wmax: usize = 1;
    seg_of.push(0);
    let mut j: usize = 1;
    while j < n
        invariant
            1 <= j <= n, n == p@.len(), n < 0x1000_0000, pv == view_toks(p@), no_dangling(pv), seg_of@.len() == j, wmax >= 1,
            forall|g: int| 0 <= g < segs@.len() ==> tab_ok(pv, #[trigger] segs@[g]) && segs@[g].w <= wmax,
            forall|j2: int| #![trigger seg_of@[j2]] 1 <= j2 < j && pv[j2 - 1] is Any && plain(pv[j2]) ==>
                seg_of@[j2] < segs@.len() && segs@[seg_of@[j2] as int].j == j2,
        decreases n - j,
    {
        proof {
            assert(pv[j as int] == view_tok(p@[j as int]));
            assert(pv[j - 1] == view_tok(p@[j - 1]));
        }
        let starts = (match &p[j - 1] { ETok::Any => true, _ => false })
            && (match &p[j] { ETok::Lit(_) => true, ETok::One => true, _ => false });
        if starts {
            let len = seg_len(p, j);
            let st = seg_tab(p, j, len);
            if st.w > wmax {
                wmax = st.w;
            }
            seg_of.push(segs.len());
            segs.push(st);
        } else {
            seg_of.push(0);
        }
        j = j + 1;
    }
    Some(Shift { segs, seg_of, wmax })
}

/// A one-byte character `c` that leaves the state `d` as it is: the state of character `i` is also the state of
/// character `i + 1`.
proof fn lemma_fix_adv(b: Seq<u8>, a: int, e: int, i0: int, i: int, d: Seq<u64>, p: Seq<LikeTok>, st: SegTab, c: int)
    requires
        lazy_ok(b, a, e), 0 <= i0 <= i < nl(b, a, e), tab_ok(p, st), 0 <= c < 256,
        b[ls(b, a, e, i)] == c as u8, ls(b, a, e, i) + 1 == e || !is_cont(b[ls(b, a, e, i) + 1]),
        forall|r: int| 0 <= r < 64 * st.w ==> #[trigger] wbit(d, 0, r)
            == (r < st.len && i0 <= i - r - 1 && seg_at(lv(b, a, e), p, st.j as int, r + 1, i - r - 1)),
        forall|r: int| 0 <= r < 64 * st.w ==> #[trigger] wbit(d, 0, r)
            == ((r == 0 || wbit(d, 0, r - 1)) && wbit(st.tab@, c * st.w, r)),
    ensures
        ls(b, a, e, i + 1) == ls(b, a, e, i) + 1,
        forall|r: int| 0 <= r < 64 * st.w ==> #[trigger] wbit(d, 0, r)
            == (r < st.len && i0 <= (i + 1) - r - 1 && seg_at(lv(b, a, e), p, st.j as int, r + 1, (i + 1) - r - 1)),
{
    let tv = lv(b, a, e);
    let sj = st.j as int;
    let len = st.len as int;
    let w = st.w as int;
    lemma_one_byte(b, a, e, i, seq![c as u8], true);
    lemma_lv_len(b, a, e);
    assert forall|r: int| 0 <= r < 64 * w implies #[trigger] wbit(d, 0, r)
        == (r < len && i0 <= (i + 1) - r - 1 && seg_at(tv, p, sj, r + 1, (i + 1) - r - 1)) by {
        assert(wbit(st.tab@, c * w, r) == (r < len && takes(p[sj + r], seq![c as u8])));
        assert(wbit(d, 0, r) == ((r == 0 || wbit(d, 0, r - 1)) && wbit(st.tab@, c * w, r)));
        if i - r >= 0 { lemma_seg_grow(tv, p, sj, r, i - r); }
        if r > 0 {
            assert(wbit(d, 0, r - 1) == (r - 1 < len && i0 <= i - (r - 1) - 1 && seg_at(tv, p, sj, r, i - (r - 1) - 1)));
        } else {
            assert(seg_at(tv, p, sj, 0, i));
        }
        assert(i - r + r == i);
    }
}

/// `lemma_fix_adv` for a one-word state.
proof fn lemma_fix_adv1(b: Seq<u8>, a: int, e: int, i0: int, i: int, d: u64, p: Seq<LikeTok>, st: SegTab, c: int)
    requires
        lazy_ok(b, a, e), 0 <= i0 <= i < nl(b, a, e), tab_ok(p, st), st.w == 1, 0 <= c < 256,
        b[ls(b, a, e, i)] == c as u8, ls(b, a, e, i) + 1 == e || !is_cont(b[ls(b, a, e, i) + 1]),
        forall|r: int| 0 <= r < 64 ==> #[trigger] bit1(d, r)
            == (r < st.len && i0 <= i - r - 1 && seg_at(lv(b, a, e), p, st.j as int, r + 1, i - r - 1)),
        d == ((d << 1u64) | 1u64) & st.tab@[c],
    ensures
        ls(b, a, e, i + 1) == ls(b, a, e, i) + 1,
        forall|r: int| 0 <= r < 64 ==> #[trigger] bit1(d, r)
            == (r < st.len && i0 <= (i + 1) - r - 1 && seg_at(lv(b, a, e), p, st.j as int, r + 1, (i + 1) - r - 1)),
{
    let tv = lv(b, a, e);
    let sj = st.j as int;
    let len = st.len as int;
    lemma_one_byte(b, a, e, i, seq![c as u8], true);
    lemma_lv_len(b, a, e);
    assert forall|r: int| 0 <= r < 64 implies #[trigger] bit1(d, r)
        == (r < len && i0 <= (i + 1) - r - 1 && seg_at(tv, p, sj, r + 1, (i + 1) - r - 1)) by {
        let m = st.tab@[c];
        assert(wbit(st.tab@, c * 1, r) == (r < len && takes(p[sj + r], seq![c as u8])));
        assert(r / 64 == 0 && r % 64 == r);
        assert(wbit(st.tab@, c * 1, r) == bit1(m, r));
        lemma_bv_shift0(d, m, r as u64);
        if r >= 1 { assert(((r as u64) - 1) as u64 == (r - 1) as u64); }
        assert(bit1(d, r) == ((r == 0 || bit1(d, r - 1)) && bit1(m, r)));
        if i - r >= 0 { lemma_seg_grow(tv, p, sj, r, i - r); }
        if r > 0 {
            assert(bit1(d, r - 1) == (r - 1 < len && i0 <= i - (r - 1) - 1 && seg_at(tv, p, sj, r, i - (r - 1) - 1)));
        } else {
            assert(seg_at(tv, p, sj, 0, i));
        }
        assert(i - r + r == i);
    }
}

// ------------------------------------------------------------------------------------------------ scanning

/// The shift of the state `d` by one character whose mask is the `w` words of `m` from `off`; `true` when the
/// state is the same after it. Only the words below `h` can change (the words from `h - 1` up are zero).
fn step(d: &mut Vec<u64>, m: &Vec<u64>, off: usize, w: usize, h: usize) -> (same: bool)
    requires
        old(d)@.len() == w, 1 <= h <= w, off + w <= m@.len(),
        h < w ==> forall|x: int| h - 1 <= x < w ==> #[trigger] old(d)@[x] == 0u64,
    ensures
        final(d)@.len() == w,
        forall|r: int| 0 <= r < 64 * w ==> #[trigger] wbit(final(d)@, 0, r)
            == ((r == 0 || wbit(old(d)@, 0, r - 1)) && wbit(m@, off as int, r)),
        forall|x: int| h <= x < w ==> #[trigger] final(d)@[x] == old(d)@[x],
        same ==> final(d)@ == old(d)@,
{
    let ghost d0 = d@;
    let ml = m.len();
    let mut ch: u64 = 0;
    proof {
        // the words from `h` stay zero, as the shift of zero words gives
        assert forall|r: int| 64 * h <= r < 64 * w implies #[trigger] wbit(d@, 0, r) == ((r == 0 || wbit(d0, 0, r - 1)) && wbit(m@, off as int, r)) by {
            lemma_idx(r);
            lemma_idx(r - 1);
            assert(r / 64 >= h && (r - 1) / 64 >= h - 1 && r / 64 < w) by (nonlinear_arith)
                requires r >= 64 * h, r < 64 * w, h >= 1, r == 64 * (r / 64) + r % 64, 0 <= r % 64 < 64,
                    r - 1 == 64 * ((r - 1) / 64) + (r - 1) % 64, 0 <= (r - 1) % 64 < 64;
            assert(d0[r / 64] == 0u64);
            assert(d0[(r - 1) / 64] == 0u64);
            lemma_bv_zero((r % 64) as u64);
            lemma_bv_zero(((r - 1) % 64) as u64);
        }
    }
    let mut k = h;
    while k > 1
        invariant
            1 <= k <= h, h <= w, d@.len() == w, d0.len() == w, off + w <= m@.len(), ml == m@.len(),
            forall|x: int| 0 <= x < k ==> #[trigger] d@[x] == d0[x],
            forall|x: int| h <= x < w ==> #[trigger] d@[x] == d0[x],
            forall|r: int| 64 * k <= r < 64 * w ==> #[trigger] wbit(d@, 0, r) == ((r == 0 || wbit(d0, 0, r - 1)) && wbit(m@, off as int, r)),
            ch == 0u64 ==> forall|x: int| k <= x < w ==> #[trigger] d@[x] == d0[x],
        decreases k,
    {
        k = k - 1;
        let x = ((d[k] << 1u64) | (d[k - 1] >> 63u64)) & m[off + k];
        let ghost d1 = d@;
        let ghost ch0 = ch;
        ch = ch | (x ^ d[k]);
        proof { lemma_bv_same(ch0, x, d1[k as int]); }
        d[k] = x;
        proof {
            assert(d1[k as int] == d0[k as int] && d1[k - 1] == d0[k - 1]);
            assert(d@[k as int] == ((d0[k as int] << 1u64) | (d0[k - 1] >> 63u64)) & m@[off + k]);
            assert forall|r: int| 64 * k <= r < 64 * w implies #[trigger] wbit(d@, 0, r) == ((r == 0 || wbit(d0, 0, r - 1)) && wbit(m@, off as int, r)) by {
                lemma_idx(r);
                if r / 64 == k {
                    let bb = (r % 64) as u64;
                    lemma_bv_shift(d0[k as int], d0[k - 1], m@[off + k], bb);
                    assert(wbit(d@, 0, r) == bitv(d@, k as int, r % 64));
                    assert(wbit(m@, off as int, r) == bitv(m@, off + k, r % 64));
                    assert(r != 0);
                    if r % 64 == 0 {
                        assert(wbit(d0, 0, r - 1) == bitv(d0, k - 1, 63));
                        assert(bitv(d0, k - 1, 63) == ((d0[k - 1] >> 63u64) & 1u64 == 1u64));
                    } else {
                        assert(wbit(d0, 0, r - 1) == bitv(d0, k as int, r % 64 - 1));
                        assert((bb - 1) as u64 == (r % 64 - 1) as u64);
                        assert(bitv(d0, k as int, r % 64 - 1) == ((d0[k as int] >> ((bb - 1) as u64)) & 1u64 == 1u64));
                    }
                    assert(bitv(d@, k as int, r % 64) == ((d@[k as int] >> bb) & 1u64 == 1u64));
                    assert(bitv(m@, off + k, r % 64) == ((m@[off + k] >> bb) & 1u64 == 1u64));
                } else {
                    assert(r >= 64 * (k + 1)) by (nonlinear_arith) requires r / 64 != k, r >= 64 * k, r == 64 * (r / 64) + r % 64, 0 <= r % 64 < 64;
                    assert(d@[r / 64] == d1[r / 64]);
                    assert(wbit(d@, 0, r) == wbit(d1, 0, r));
                }
            }
        }
    }
    let x0 = ((d[0] << 1u64) | 1u64) & m[off];
    let ghost d1 = d@;
    let ghost ch0 = ch;
    ch = ch | (x0 ^ d[0]);
    proof { lemma_bv_same(ch0, x0, d1[0]); }
    d[0] = x0;
    proof {
        assert forall|r: int| 0 <= r < 64 * w implies #[trigger] wbit(d@, 0, r) == ((r == 0 || wbit(d0, 0, r - 1)) && wbit(m@, off as int, r)) by {
            lemma_idx(r);
            if r < 64 {
                assert(r / 64 == 0 && r % 64 == r);
                assert(d1[0] == d0[0]);
                assert(d@[0] == ((d0[0] << 1u64) | 1u64) & m@[off as int]);
                lemma_bv_shift0(d0[0], m@[off as int], r as u64);
                assert(wbit(d@, 0, r) == bitv(d@, 0, r));
                assert(wbit(m@, off as int, r) == bitv(m@, off as int, r));
                if r >= 1 {
                    assert((r - 1) / 64 == 0 && (r - 1) % 64 == r - 1);
                    assert(wbit(d0, 0, r - 1) == bitv(d0, 0, r - 1));
                    assert(((r as u64) - 1) as u64 == (r - 1) as u64);
                }
            } else {
                assert(r / 64 >= 1);
                assert(d@[r / 64] == d1[r / 64]);
                assert(wbit(d@, 0, r) == wbit(d1, 0, r));
            }
        }
        if ch == 0u64 {
            assert(d@ =~= d0);
        }
    }
    ch == 0u64
}

/// The mask of the character `b[q..t)` (several bytes): bit `r` when token `r` of the segment takes it.
fn char_mask(b: &[u8], q: usize, t: usize, p: &Vec<ETok>, st: &SegTab, mb: &mut Vec<u64>)
    requires q <= t <= b@.len(), tab_ok(view_toks(p@), *st), old(mb)@.len() == st.w,
    ensures
        final(mb)@.len() == st.w,
        forall|r: int| 0 <= r < 64 * st.w ==> #[trigger] wbit(final(mb)@, 0, r)
            == (r < st.len && takes(view_toks(p@)[st.j + r], b@.subrange(q as int, t as int))),
{
    let ghost pv = view_toks(p@);
    let ghost ch = b@.subrange(q as int, t as int);
    let pl = p.len();
    let w = st.w;
    let mut z: usize = 0;
    while z < w
        invariant z <= w, mb@.len() == w, forall|x: int| 0 <= x < z ==> #[trigger] mb@[x] == 0u64,
        decreases w - z,
    {
        mb[z] = 0u64;
        z = z + 1;
    }
    proof {
        assert forall|r: int| 0 <= r < 64 * w implies !#[trigger] wbit(mb@, 0, r) by {
            lemma_idx(r);
            assert(r / 64 < w) by (nonlinear_arith) requires r < 64 * w, r == 64 * (r / 64) + r % 64, 0 <= r % 64;
            lemma_bv_zero((r % 64) as u64);
        }
    }
    let len = st.len;
    let mut r: usize = 0;
    while r < len
        invariant
            r <= len, len == st.len, w == st.w, len <= 64 * w, mb@.len() == w, tab_ok(pv, *st), pv == view_toks(p@), pl == p@.len(),
            q <= t <= b@.len(), ch == b@.subrange(q as int, t as int),
            forall|r2: int| 0 <= r2 < 64 * w ==> #[trigger] wbit(mb@, 0, r2) == (r2 < r && takes(pv[st.j + r2], ch)),
        decreases len - r,
    {
        proof { assert(pv[st.j + r] == view_tok(p@[st.j + r])); }
        let tk = match &p[st.j + r] {
            ETok::One => true,
            ETok::Lit(v) => bytes_is(b, q, t, v),
            _ => false,
        };
        let ghost m0 = mb@;
        proof { lemma_idx(r as int); assert(r / 64 < w) by (nonlinear_arith) requires r < len, len <= 64 * w, r == 64 * (r / 64) + r % 64, 0 <= r % 64; }
        if tk {
            set_bit(mb, 0, r);
        }
        proof {
            assert forall|r2: int| 0 <= r2 < 64 * w implies #[trigger] wbit(mb@, 0, r2) == (r2 < r + 1 && takes(pv[st.j + r2], ch)) by {
                lemma_idx(r2);
                assert(r2 / 64 < w) by (nonlinear_arith) requires r2 < 64 * w, r2 == 64 * (r2 / 64) + r2 % 64, 0 <= r2 % 64;
                assert(wbit(m0, 0, r2) == (r2 < r && takes(pv[st.j + r2], ch)));
                if tk && !(r2 / 64 == r / 64 && r2 % 64 == r % 64) {
                    assert(bitv(mb@, 0 + r2 / 64, r2 % 64) == bitv(m0, 0 + r2 / 64, r2 % 64));
                }
                if r2 / 64 == r / 64 && r2 % 64 == r % 64 { assert(r2 == r); }
            }
        }
        r = r + 1;
    }
}

/// The scan for the segment `st` from character `i0` (at byte `q0`) of the text `b[a..e)`. `first`: stop at the
/// first place where the whole segment matches: `(true, q, i)` with the match ending at character `i` (byte `q`) and
/// none earlier, or `(false, ..)` when there is none. Not `first`: whether the segment takes the text's last
/// characters, starting at or after `i0`.
fn seg_scan(b: &[u8], a: usize, e: usize, p: &Vec<ETok>, st: &SegTab, d: &mut Vec<u64>, mb: &mut Vec<u64>, q0: usize,
    first: bool, Ghost(i0): Ghost<int>) -> (r: (bool, usize, Ghost<int>))
    requires
        lazy_ok(b@, a as int, e as int), 0 <= i0 <= nl(b@, a as int, e as int), q0 as int == ls(b@, a as int, e as int, i0),
        tab_ok(view_toks(p@), *st), old(d)@.len() == st.w, old(mb)@.len() == st.w,
    ensures
        final(d)@.len() == st.w, final(mb)@.len() == st.w,
        ({
            let (found, q, gi) = r;
            let i = gi@;
            let tv = lv(b@, a as int, e as int);
            let pv = view_toks(p@);
            let len = st.len as int;
            &&& first && found ==> i0 <= i - len && i <= nl(b@, a as int, e as int) && q as int == ls(b@, a as int, e as int, i)
                && seg_at(tv, pv, st.j as int, len, i - len)
                && forall|s: int| i0 <= s < i - len ==> !#[trigger] seg_at(tv, pv, st.j as int, len, s)
            &&& first && !found ==> forall|s: int| i0 <= s ==> !#[trigger] seg_at(tv, pv, st.j as int, len, s)
            &&& !first ==> found == (i0 <= tv.len() - len && seg_at(tv, pv, st.j as int, len, tv.len() - len))
        }),
{
    let ghost tv = lv(b@, a as int, e as int);
    let ghost pv = view_toks(p@);
    let ghost n = nl(b@, a as int, e as int);
    let ghost sj = st.j as int;
    let w = st.w;
    let len = st.len;
    let tl = st.tab.len();
    let mut z: usize = 0;
    while z < w
        invariant z <= w, d@.len() == w, forall|x: int| 0 <= x < z ==> #[trigger] d@[x] == 0u64,
        decreases w - z,
    {
        d[z] = 0u64;
        z = z + 1;
    }
    proof {
        lemma_lv_len(b@, a as int, e as int);
        assert forall|r: int| 0 <= r < 64 * w implies !#[trigger] wbit(d@, 0, r) by {
            lemma_idx(r);
            assert(r / 64 < w) by (nonlinear_arith) requires r < 64 * w, r == 64 * (r / 64) + r % 64, 0 <= r % 64;
            lemma_bv_zero((r % 64) as u64);
        }
    }
    let lb = (len - 1) / 64;
    let lbit = ((len - 1) % 64) as u64;
    let mut q = q0;
    let ghost mut i = i0;
    // `fix < 256`: the one-byte character `fix` leaves the state as it is (a run of it costs no word steps)
    let mut fix: usize = 256;
    // the words above `top` are zero (a step changes only the words up to `top + 1`)
    let mut top: usize = 0;
    while q < e
        invariant
            top < w, forall|x: int| top < x < w ==> #[trigger] d@[x] == 0u64,
            lazy_ok(b@, a as int, e as int), 0 <= i0 <= i <= n, q as int == ls(b@, a as int, e as int, i), tv.len() == n,
            tv == lv(b@, a as int, e as int), pv == view_toks(p@), tab_ok(pv, *st), w == st.w, len == st.len, sj == st.j,
            d@.len() == w, mb@.len() == w, 1 <= len <= 64 * w, lb == (len - 1) / 64, lbit == (len - 1) % 64, tl == st.tab@.len(),
            forall|r: int| 0 <= r < 64 * w ==> #[trigger] wbit(d@, 0, r)
                == (r < len && i0 <= i - r - 1 && seg_at(tv, pv, sj, r + 1, i - r - 1)),
            first ==> forall|s: int| i0 <= s && s + len <= i ==> !#[trigger] seg_at(tv, pv, sj, len as int, s),
            fix <= 256,
            fix < 256 ==> forall|r: int| 0 <= r < 64 * w ==> #[trigger] wbit(d@, 0, r)
                == ((r == 0 || wbit(d@, 0, r - 1)) && wbit(st.tab@, fix * w, r)),
        decreases e - q,
    {
        proof { lemma_ls_end(b@, a as int, e as int, i); lemma_lv_at(b@, a as int, e as int, i); }
        let single = q + 1 == e || !(0x80u8 <= b[q + 1] && b[q + 1] < 0xC0u8);
        let ghost d0 = d@;
        let ghost mut mm: Seq<u64> = Seq::empty();
        let ghost mut moff: int = 0;
        let qn: usize;
        if single {
            let c = b[q] as usize;
            proof {
                lemma_one_byte(b@, a as int, e as int, i, seq![b@[q as int]], true);
                lemma_row(c as int, w as int, 0);
            }
            if c != fix {
                let h = if top + 2 < w { top + 2 } else { w };
                let same = step(d, &st.tab, c * w, w, h);
                fix = if same { c } else { 256 };
                top = h - 1;
            }
            proof { mm = st.tab@; moff = c * w; }
            qn = q + 1;
        } else {
            let t = next_start(b, a, e, q, Ghost(i));
            let h = if top + 2 < w { top + 2 } else { w };
            if st.lit1 {
                // a character of several bytes: only the `_` tokens take it
                proof {
                    lemma_ls_next(b@, a as int, e as int, i);
                    lemma_lv_at(b@, a as int, e as int, i);
                    assert(t >= q + 2);
                    assert forall|r: int| 0 <= r < 64 * w implies #[trigger] wbit(st.one@, 0, r) == (r < len && takes(pv[sj + r], tv[i])) by {
                        if r < len { assert(plain(pv[sj + r])); }
                        if r < len && pv[sj + r] is Lit {
                            assert(pv[sj + r]->Lit_0.len() == 1);
                            assert(tv[i].len() >= 2);
                        }
                    }
                }
                step(d, &st.one, 0, w, h);
                proof { mm = st.one@; moff = 0; }
            } else {
                char_mask(b, q, t, p, st, mb);
                step(d, mb, 0, w, h);
                proof { mm = mb@; moff = 0; }
            }
            top = h - 1;
            fix = 256;
            qn = t;
        }
        while top > 0 && d[top] == 0u64
            invariant top < w, d@.len() == w, forall|x: int| top < x < w ==> #[trigger] d@[x] == 0u64,
            decreases top,
        {
            top = top - 1;
        }
        proof {
            // the mask: bit `r` when token `r` takes character `i`
            assert(qn as int == ls(b@, a as int, e as int, i + 1));
            assert(tv[i] == b@.subrange(q as int, qn as int)) by {
                if single {
                    lemma_one_byte(b@, a as int, e as int, i, seq![b@[q as int]], true);
                }
            }
            assert forall|r: int| 0 <= r < 64 * w implies #[trigger] wbit(mm, moff, r) == (r < len && takes(pv[sj + r], tv[i])) by {
                if single {
                    let c = b@[q as int] as int;
                    assert(wbit(st.tab@, c * w, r) == (r < len && takes(pv[sj + r], seq![c as u8])));
                    assert(seq![c as u8] =~= tv[i]) by {
                        lemma_one_byte(b@, a as int, e as int, i, seq![b@[q as int]], true);
                    }
                }
            }
            assert forall|r: int| 0 <= r < 64 * w implies #[trigger] wbit(d@, 0, r)
                == ((r == 0 || wbit(d0, 0, r - 1)) && wbit(mm, moff, r)) by {
                if single && d@ == d0 {
                    assert(wbit(d0, 0, r) == ((r == 0 || wbit(d0, 0, r - 1)) && wbit(st.tab@, (b@[q as int] as int) * w, r)));
                }
            }
            assert forall|r: int| 0 <= r < 64 * w implies #[trigger] wbit(d@, 0, r)
                == (r < len && i0 <= (i + 1) - r - 1 && seg_at(tv, pv, sj, r + 1, (i + 1) - r - 1)) by {
                assert(wbit(d@, 0, r) == ((r == 0 || wbit(d0, 0, r - 1)) && wbit(mm, moff, r)));
                if i - r >= 0 { lemma_seg_grow(tv, pv, sj, r, i - r); }
                if r > 0 {
                    assert(wbit(d0, 0, r - 1) == (r - 1 < len && i0 <= i - (r - 1) - 1 && seg_at(tv, pv, sj, r, i - (r - 1) - 1)));
                } else {
                    assert(seg_at(tv, pv, sj, 0, i));
                }
                assert(i - r + r == i);
            }
        }
        q = qn;
        proof { i = i + 1; }
        if first {
            proof { lemma_idx(len - 1); }
            if (d[lb] >> lbit) & 1u64 == 1u64 {
                proof {
                    assert(wbit(d@, 0, len - 1));
                    assert(i - (len - 1) - 1 == i - len);
                }
                return (true, q, Ghost(i));
            }
            proof {
                assert(!wbit(d@, 0, len - 1));
                assert forall|s: int| i0 <= s && s + len <= i implies !#[trigger] seg_at(tv, pv, sj, len as int, s) by {
                    if s + len == i { assert(i - (len - 1) - 1 == s); }
                }
            }
        }
        // a run of the byte `fix` (a character of its own while the next byte is the same): the state stays
        if fix < 0x80 || (0xC0 <= fix && fix < 256) {
            let cb = fix as u8;
            proof { lemma_idx(len - 1); lemma_ls_end(b@, a as int, e as int, i); }
            let ghost q1 = q;
            while e - q >= 2 && b[q] == cb && b[q + 1] == cb
                invariant
                    q1 <= q <= e, e <= b@.len(),
                    lazy_ok(b@, a as int, e as int), 0 <= i0 <= i <= n, q as int == ls(b@, a as int, e as int, i), tv.len() == n,
                    tv == lv(b@, a as int, e as int), pv == view_toks(p@), tab_ok(pv, *st), w == st.w, len == st.len, sj == st.j,
                    d@.len() == w, mb@.len() == w, 1 <= len <= 64 * w, lb == (len - 1) / 64, lbit == (len - 1) % 64, tl == st.tab@.len(),
                    top < w, forall|x: int| top < x < w ==> #[trigger] d@[x] == 0u64,
                    forall|r: int| 0 <= r < 64 * w ==> #[trigger] wbit(d@, 0, r)
                        == (r < len && i0 <= i - r - 1 && seg_at(tv, pv, sj, r + 1, i - r - 1)),
                    first ==> forall|s: int| i0 <= s && s + len <= i ==> !#[trigger] seg_at(tv, pv, sj, len as int, s),
                    first ==> !wbit(d@, 0, len - 1),
                    fix < 256, cb as usize == fix, !is_cont(cb),
                    forall|r: int| 0 <= r < 64 * w ==> #[trigger] wbit(d@, 0, r)
                        == ((r == 0 || wbit(d@, 0, r - 1)) && wbit(st.tab@, fix * w, r)),
                decreases e - q,
            {
                proof {
                    lemma_ls_end(b@, a as int, e as int, i);
                    lemma_fix_adv(b@, a as int, e as int, i0, i, d@, pv, *st, fix as int);
                    if first {
                        assert(i + 1 - (len - 1) - 1 == i + 1 - len);
                        assert forall|s: int| i0 <= s && s + len <= i + 1 implies !#[trigger] seg_at(tv, pv, sj, len as int, s) by {
                            if s + len == i + 1 { assert(i + 1 - (len - 1) - 1 == s); }
                        }
                    }
                }
                q = q + 1;
                proof { i = i + 1; }
            }
        }
    }
    proof {
        lemma_ls_end(b@, a as int, e as int, i);
        assert(i == n);
        lemma_idx(len - 1);
    }
    let last = (d[lb] >> lbit) & 1u64 == 1u64;
    proof {
        assert(last == wbit(d@, 0, len - 1));
        assert(n - (len - 1) - 1 == n - len);
        if first {
            assert forall|s: int| i0 <= s implies !#[trigger] seg_at(tv, pv, sj, len as int, s) by {
                if s + len <= n {}
            }
        }
    }
    (last, q, Ghost(i))
}

/// Bit `r` of a word.
pub open spec fn bit1(x: u64, r: int) -> bool {
    (x >> (r as u64)) & 1u64 == 1u64
}

/// `char_mask` for a segment of at most 64 tokens, as one word.
fn char_mask1(b: &[u8], q: usize, t: usize, p: &Vec<ETok>, st: &SegTab) -> (m: u64)
    requires q <= t <= b@.len(), tab_ok(view_toks(p@), *st), st.w == 1,
    ensures forall|r: int| 0 <= r < 64 ==> #[trigger] bit1(m, r) == (r < st.len && takes(view_toks(p@)[st.j + r], b@.subrange(q as int, t as int))),
{
    let ghost pv = view_toks(p@);
    let ghost ch = b@.subrange(q as int, t as int);
    let pl = p.len();
    let len = st.len;
    let mut m: u64 = 0;
    proof { assert forall|r: int| 0 <= r < 64 implies !#[trigger] bit1(m, r) by { lemma_bv_zero(r as u64); } }
    let mut r: usize = 0;
    while r < len
        invariant
            r <= len, len == st.len, len <= 64, st.w == 1, tab_ok(pv, *st), pv == view_toks(p@), pl == p@.len(),
            q <= t <= b@.len(), ch == b@.subrange(q as int, t as int),
            forall|r2: int| 0 <= r2 < 64 ==> #[trigger] bit1(m, r2) == (r2 < r && takes(pv[st.j + r2], ch)),
        decreases len - r,
    {
        proof { assert(pv[st.j + r] == view_tok(p@[st.j + r])); }
        let tk = match &p[st.j + r] {
            ETok::One => true,
            ETok::Lit(v) => bytes_is(b, q, t, v),
            _ => false,
        };
        let m0 = m;
        if tk {
            m = m | (1u64 << (r as u64));
        }
        proof {
            assert forall|r2: int| 0 <= r2 < 64 implies #[trigger] bit1(m, r2) == (r2 < r + 1 && takes(pv[st.j + r2], ch)) by {
                assert(bit1(m0, r2) == (r2 < r && takes(pv[st.j + r2], ch)));
                if tk { lemma_bv_set(m0, r as u64, r2 as u64); }
            }
        }
        r = r + 1;
    }
    m
}

/// `seg_scan` for a segment of at most 64 tokens: the state is one word.
fn seg_scan1(b: &[u8], a: usize, e: usize, p: &Vec<ETok>, st: &SegTab, q0: usize, first: bool, Ghost(i0): Ghost<int>)
    -> (r: (bool, usize, Ghost<int>))
    requires
        lazy_ok(b@, a as int, e as int), 0 <= i0 <= nl(b@, a as int, e as int), q0 as int == ls(b@, a as int, e as int, i0),
        tab_ok(view_toks(p@), *st), st.w == 1,
    ensures
        ({
            let (found, q, gi) = r;
            let i = gi@;
            let tv = lv(b@, a as int, e as int);
            let pv = view_toks(p@);
            let len = st.len as int;
            &&& first && found ==> i0 <= i - len && i <= nl(b@, a as int, e as int) && q as int == ls(b@, a as int, e as int, i)
                && seg_at(tv, pv, st.j as int, len, i - len)
                && forall|s: int| i0 <= s < i - len ==> !#[trigger] seg_at(tv, pv, st.j as int, len, s)
            &&& first && !found ==> forall|s: int| i0 <= s ==> !#[trigger] seg_at(tv, pv, st.j as int, len, s)
            &&& !first ==> found == (i0 <= tv.len() - len && seg_at(tv, pv, st.j as int, len, tv.len() - len))
        }),
{
    let ghost tv = lv(b@, a as int, e as int);
    let ghost pv = view_toks(p@);
    let ghost n = nl(b@, a as int, e as int);
    let ghost sj = st.j as int;
    let len = st.len;
    let tl = st.tab.len();
    let mut d: u64 = 0;
    proof {
        lemma_lv_len(b@, a as int, e as int);
        assert forall|r: int| 0 <= r < 64 implies !#[trigger] bit1(d, r) by { lemma_bv_zero(r as u64); }
    }
    let lbit = (len - 1) as u64;
    let mut q = q0;
    let ghost mut i = i0;
    while q < e
        invariant
            lazy_ok(b@, a as int, e as int), 0 <= i0 <= i <= n, q as int == ls(b@, a as int, e as int, i), tv.len() == n,
            tv == lv(b@, a as int, e as int), pv == view_toks(p@), tab_ok(pv, *st), st.w == 1, len == st.len, sj == st.j,
            1 <= len <= 64, lbit == len - 1, tl == st.tab@.len(),
            forall|r: int| 0 <= r < 64 ==> #[trigger] bit1(d, r)
                == (r < len && i0 <= i - r - 1 && seg_at(tv, pv, sj, r + 1, i - r - 1)),
            first ==> forall|s: int| i0 <= s && s + len <= i ==> !#[trigger] seg_at(tv, pv, sj, len as int, s),
        decreases e - q,
    {
        proof { lemma_ls_end(b@, a as int, e as int, i); lemma_lv_at(b@, a as int, e as int, i); }
        let single = q + 1 == e || !(0x80u8 <= b[q + 1] && b[q + 1] < 0xC0u8);
        let d0 = d;
        let m: u64;
        let qn: usize;
        if single {
            let c = b[q] as usize;
            proof {
                lemma_one_byte(b@, a as int, e as int, i, seq![b@[q as int]], true);
                lemma_row(c as int, 1, 0);
            }
            m = st.tab[c];
            qn = q + 1;
        } else {
            let t = next_start(b, a, e, q, Ghost(i));
            m = char_mask1(b, q, t, p, st);
            qn = t;
        }
        d = ((d0 << 1u64) | 1u64) & m;
        proof {
            assert(qn as int == ls(b@, a as int, e as int, i + 1));
            assert(tv[i] == b@.subrange(q as int, qn as int)) by {
                if single {
                    lemma_one_byte(b@, a as int, e as int, i, seq![b@[q as int]], true);
                }
            }
            assert forall|r: int| 0 <= r < 64 implies #[trigger] bit1(m, r) == (r < len && takes(pv[sj + r], tv[i])) by {
                if single {
                    let c = b@[q as int] as int;
                    assert(wbit(st.tab@, c * 1, r) == (r < len && takes(pv[sj + r], seq![c as u8])));
                    assert(r / 64 == 0 && r % 64 == r);
                    assert(wbit(st.tab@, c * 1, r) == bit1(m, r));
                    assert(seq![c as u8] =~= tv[i]) by {
                        lemma_one_byte(b@, a as int, e as int, i, seq![b@[q as int]], true);
                    }
                }
            }
            assert forall|r: int| 0 <= r < 64 implies #[trigger] bit1(d, r)
                == (r < len && i0 <= (i + 1) - r - 1 && seg_at(tv, pv, sj, r + 1, (i + 1) - r - 1)) by {
                lemma_bv_shift0(d0, m, r as u64);
                if r >= 1 { assert(((r as u64) - 1) as u64 == (r - 1) as u64); }
                assert(bit1(d, r) == ((r == 0 || bit1(d0, r - 1)) && bit1(m, r)));
                if i - r >= 0 { lemma_seg_grow(tv, pv, sj, r, i - r); }
                if r > 0 {
                    assert(bit1(d0, r - 1) == (r - 1 < len && i0 <= i - (r - 1) - 1 && seg_at(tv, pv, sj, r, i - (r - 1) - 1)));
                } else {
                    assert(seg_at(tv, pv, sj, 0, i));
                }
                assert(i - r + r == i);
            }
        }
        q = qn;
        proof { i = i + 1; }
        if first {
            if (d >> lbit) & 1u64 == 1u64 {
                proof {
                    assert(bit1(d, len - 1));
                    assert(i - (len - 1) - 1 == i - len);
                }
                return (true, q, Ghost(i));
            }
            proof {
                assert(!bit1(d, len - 1));
                assert forall|s: int| i0 <= s && s + len <= i implies !#[trigger] seg_at(tv, pv, sj, len as int, s) by {
                    if s + len == i { assert(i - (len - 1) - 1 == s); }
                }
            }
        }
        // the one-byte character left the state as it is: a run of that byte keeps it
        if single && d == d0 && !(0x80u8 <= b[q - 1] && b[q - 1] < 0xC0u8) {
            let cb = b[q - 1];
            let ghost c = cb as int;
            proof { lemma_row(c, 1, 0); lemma_ls_end(b@, a as int, e as int, i); }
            let ghost q1 = q;
            while e - q >= 2 && b[q] == cb && b[q + 1] == cb
                invariant
                    q1 <= q <= e, e <= b@.len(),
                    lazy_ok(b@, a as int, e as int), 0 <= i0 <= i <= n, q as int == ls(b@, a as int, e as int, i), tv.len() == n,
                    tv == lv(b@, a as int, e as int), pv == view_toks(p@), tab_ok(pv, *st), st.w == 1, len == st.len, sj == st.j,
                    1 <= len <= 64, lbit == len - 1, c == cb as int, 0 <= c < 256, !is_cont(cb), tl == st.tab@.len(),
                    forall|r: int| 0 <= r < 64 ==> #[trigger] bit1(d, r)
                        == (r < len && i0 <= i - r - 1 && seg_at(tv, pv, sj, r + 1, i - r - 1)),
                    first ==> forall|s: int| i0 <= s && s + len <= i ==> !#[trigger] seg_at(tv, pv, sj, len as int, s),
                    first ==> !bit1(d, len - 1),
                    d == ((d << 1u64) | 1u64) & st.tab@[c],
                decreases e - q,
            {
                proof {
                    lemma_ls_end(b@, a as int, e as int, i);
                    lemma_fix_adv1(b@, a as int, e as int, i0, i, d, pv, *st, c);
                    if first {
                        assert forall|s: int| i0 <= s && s + len <= i + 1 implies !#[trigger] seg_at(tv, pv, sj, len as int, s) by {
                            if s + len == i + 1 { assert(i + 1 - (len - 1) - 1 == s); }
                        }
                    }
                }
                q = q + 1;
                proof { i = i + 1; }
            }
        }
    }
    proof {
        lemma_ls_end(b@, a as int, e as int, i);
        assert(i == n);
    }
    let last = (d >> lbit) & 1u64 == 1u64;
    proof {
        assert(last == bit1(d, len - 1));
        assert(n - (len - 1) - 1 == n - len);
        if first {
            assert forall|s: int| i0 <= s implies !#[trigger] seg_at(tv, pv, sj, len as int, s) by {
                if s + len <= n {}
            }
        }
    }
    (last, q, Ghost(i))
}

/// Whether token `tk` takes character `i` (at byte `q`) of the text.
fn takes_at(b: &[u8], a: usize, e: usize, q: usize, tk: &ETok, Ghost(i): Ghost<int>) -> (r: (bool, usize))
    requires lazy_ok(b@, a as int, e as int), 0 <= i < nl(b@, a as int, e as int), q as int == ls(b@, a as int, e as int, i),
    ensures r.0 == takes(view_tok(*tk), lv(b@, a as int, e as int)[i]), r.1 as int == ls(b@, a as int, e as int, i + 1),
{
    let t = next_start(b, a, e, q, Ghost(i));
    proof { lemma_lv_at(b@, a as int, e as int, i); lemma_ls_end(b@, a as int, e as int, i); }
    match tk {
        ETok::One => (true, t),
        ETok::Lit(v) => (bytes_is(b, q, t, v), t),
        _ => (false, t),
    }
}

/// `like_std` of the text `b[a..e)` and the pattern `p` (prepared as `sh`).
fn shift_match(b: &[u8], a: usize, e: usize, p: &Vec<ETok>, sh: &Shift) -> (r: bool)
    requires lazy_ok(b@, a as int, e as int), ls(b@, a as int, e as int, 0) == a, shift_ok(view_toks(p@), *sh),
    ensures r == like_std(lv(b@, a as int, e as int), view_toks(p@), 0, 0),
{
    let ghost tv = lv(b@, a as int, e as int);
    let ghost pv = view_toks(p@);
    let ghost n = nl(b@, a as int, e as int);
    proof { lemma_lv_len(b@, a as int, e as int); }
    let np = p.len();
    // the first segment, at the text's start
    let mut j: usize = 0;
    let mut q = a;
    while j < np && !(match &p[j] { ETok::Any => true, _ => false })
        invariant
            lazy_ok(b@, a as int, e as int), tv == lv(b@, a as int, e as int), pv == view_toks(p@), tv.len() == n,
            shift_ok(pv, *sh), np == pv.len(), j <= np, j <= n, q as int == ls(b@, a as int, e as int, j as int),
            forall|r: int| 0 <= r < j ==> plain(#[trigger] pv[r]),
            seg_at(tv, pv, 0, j as int, 0),
        decreases np - j,
    {
        proof {
            assert(pv[j as int] == view_tok(p@[j as int]));
            assert(!(pv[j as int] is Dangling));
            lemma_ls_end(b@, a as int, e as int, j as int);
            lemma_std_run(tv, pv, 0, 0, j as int);
        }
        if q == e {
            proof {
                assert(j == n);
                assert(!like_std(tv, pv, j as int, j as int));
            }
            return false;
        }
        let (ok, t) = takes_at(b, a, e, q, &p[j], Ghost(j as int));
        if !ok {
            proof {
                assert(!like_std(tv, pv, j as int, j as int));
            }
            return false;
        }
        proof {
            lemma_seg_grow(tv, pv, 0, j as int, 0);
            assert forall|r: int| 0 <= r < j + 1 implies plain(#[trigger] pv[r]) by {}
        }
        q = t;
        j = j + 1;
    }
    proof {
        lemma_std_run(tv, pv, 0, 0, j as int);
        lemma_ls_end(b@, a as int, e as int, j as int);
    }
    if j == np {
        proof { assert(like_std(tv, pv, j as int, j as int) == (j == n)); }
        return q == e;
    }
    proof {
        assert(pv[j as int] == view_tok(p@[j as int]));
        lemma_std_any(tv, pv, j as int, j as int);
    }
    // after a `%`: what is left is `std_from(tv, pv, i, j)`
    let ghost mut i: int = j as int;
    j = j + 1;
    loop
        invariant
            lazy_ok(b@, a as int, e as int), tv == lv(b@, a as int, e as int), pv == view_toks(p@), tv.len() == n,
            shift_ok(pv, *sh), np == pv.len(), 1 <= j <= np, pv[j - 1] is Any, 0 <= i <= n,
            q as int == ls(b@, a as int, e as int, i),
            like_std(tv, pv, 0, 0) == std_from(tv, pv, i, j as int),
        decreases np - j,
    {
        if j == np {
            proof { lemma_from_end(tv, pv, i); }
            return true;
        }
        proof { assert(pv[j as int] == view_tok(p@[j as int])); assert(!(pv[j as int] is Dangling)); }
        if match &p[j] { ETok::Any => true, _ => false } {
            proof { lemma_from_any(tv, pv, i, j as int); }
            j = j + 1;
        } else {
            proof { assert(plain(pv[j as int])); }
            let g = sh.seg_of[j];
            let st = &sh.segs[g];
            proof { assert(tab_ok(pv, *st) && st.w <= sh.wmax); }
            let len = st.len;
            let last = j + len == np;
            proof { lemma_ls_end(b@, a as int, e as int, i); }
            if e - q < len {
                // fewer bytes than the segment's characters are left: it occurs nowhere from here
                proof {
                    lemma_chars_le_bytes(b@, a as int, e as int, i, n);
                    assert forall|s: int| i <= s implies !#[trigger] seg_at(tv, pv, j as int, len as int, s) by {}
                    if last {
                        lemma_from_last(tv, pv, i, j as int, len as int);
                    } else {
                        lemma_from_none(tv, pv, i, j as int, len as int);
                    }
                }
                return false;
            }
            let (found, q2, gi2) = if st.w == 1 {
                seg_scan1(b, a, e, p, st, q, !last, Ghost(i))
            } else {
                // the scratch state and mask, `st.w` words
                let mut d = zeros_u64(st.w);
                let mut mb = zeros_u64(st.w);
                seg_scan(b, a, e, p, st, &mut d, &mut mb, q, !last, Ghost(i))
            };
            if last {
                proof { lemma_from_last(tv, pv, i, j as int, len as int); }
                return found;
            }
            if !found {
                proof { lemma_from_none(tv, pv, i, j as int, len as int); }
                return false;
            }
            proof {
                let i2 = gi2@;
                lemma_from_mid(tv, pv, i, j as int, len as int, i2 - len);
                assert(i2 - len + len == i2);
                i = i2;
                assert(pv[j + len] is Any);
            }
            q = q2;
            j = j + len + 1;
        }
    }
}

/// `b[a..e) LIKE pat` (escape backslash) by segments, the tokens `p` of `pat` prepared as `sh` (no dangling escape:
/// it never raises).
pub fn like_shift(b: &[u8], a: usize, e: usize, p: &Vec<ETok>, sh: &Shift, Ghost(pat): Ghost<Seq<u8>>) -> (r: bool)
    requires a <= e <= b@.len(), view_toks(p@) == toks_of(pat), shift_ok(view_toks(p@), *sh),
    ensures like_of(b@.subrange(a as int, e as int), pat) == Ok::<Val, SqlError>(Val::Bool(r)),
{
    let ghost es = seq![0x5Cu8];
    proof {
        assert(es.drop_last() =~= Seq::<u8>::empty());
        assert(chars(es.drop_last()) == Seq::<Seq<u8>>::empty());
        assert(!is_cont(es.last()));
        assert(chars(es) =~= seq![seq![0x5Cu8]]);
        assert(escape_of(chars(es)) == Some(seq![0x5Cu8]));
        lemma_sts(b@, a as int, e as int);
        lemma_like_mt_std(lv(b@, a as int, e as int), view_toks(p@));
    }
    shift_match(b, a, e, p, sh)
}

} // verus!
