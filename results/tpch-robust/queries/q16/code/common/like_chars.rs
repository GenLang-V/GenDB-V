//! `s LIKE '%<a>%<b>%'` on any text, through its characters (`spec::chars`), for non-empty ASCII literals `a`, `b`
//! without `%`, `_` and backslash: the text matches exactly when `a` occurs as one-byte characters at some character
//! `k0` and `b` at some character `k2 >= k0 + |a|` (`lemma_like_two_chars`). The executable test computes the byte
//! bounds of the characters in one pass that follows the definition of `chars` (`char_bounds`), then searches the
//! literals character by character (`two_chars_exec`). The byte test of `like_two` is the special case of ASCII text.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::chars::*;
use crate::spec::fns::like::*;
use crate::agent::common::like_two::*;
use crate::agent::common::byte_scan::has_byte;

verus! {

// ------------------------------------------------------------------------------------------------ bounds

/// `pos` lists the byte offsets of the characters of `s` and its end: character `k` is `s[pos[k] .. pos[k + 1]]`.
pub open spec fn bounds_ok(s: Seq<u8>, pos: Seq<usize>) -> bool {
    &&& pos.len() == chars(s).len() + 1 && pos[0] == 0 && pos[chars(s).len() as int] == s.len()
    &&& forall|k: int| 0 <= k < chars(s).len() ==> #[trigger] pos[k] < pos[k + 1]
    &&& forall|k: int| 0 <= k < chars(s).len() ==> #[trigger] chars(s)[k] == s.subrange(pos[k] as int, pos[k + 1] as int)
}

/// The character bounds of `b[lo..hi]`, into `pos` (cleared first).
pub fn char_bounds(b: &[u8], lo: usize, hi: usize, pos: &mut Vec<usize>)
    requires lo <= hi <= b@.len(),
    ensures bounds_ok(b@.subrange(lo as int, hi as int), final(pos)@),
{
    pos.clear();
    pos.push(0);
    proof {
        assert(b@.subrange(lo as int, lo as int) =~= Seq::<u8>::empty());
        assert(chars(Seq::<u8>::empty()) =~= Seq::<Seq<u8>>::empty());
    }
    let mut i = lo;
    while i < hi
        invariant lo <= i <= hi <= b@.len(), bounds_ok(b@.subrange(lo as int, i as int), pos@),
        decreases hi - i,
    {
        let ghost s0 = b@.subrange(lo as int, i as int);
        let ghost s1 = b@.subrange(lo as int, i + 1);
        let ghost p0 = pos@;
        let ghost t0 = chars(s0);
        proof {
            assert(s1.drop_last() =~= s0);
            assert(s1.last() == b@[i as int]);
        }
        let c = b[i];
        let cont = 0x80u8 <= c && c < 0xC0u8;
        if cont && pos.len() > 1 {
            let last = pos.len() - 1;
            pos.set(last, i + 1 - lo);
            proof {
                let t1 = chars(s1);
                assert(t1 == t0.drop_last().push(t0.last().push(c)));
                assert forall|k: int| 0 <= k < t1.len() implies #[trigger] pos@[k] < pos@[k + 1]
                    && t1[k] == s1.subrange(pos@[k] as int, pos@[k + 1] as int) by {
                    if k < t1.len() - 1 {
                        assert(t1[k] == t0[k]);
                        lemma_bounds_mono(s0, p0, k + 1, t0.len() as int);
                        assert(s0.subrange(p0[k] as int, p0[k + 1] as int) =~= s1.subrange(p0[k] as int, p0[k + 1] as int));
                    } else {
                        assert(t0[k] == s0.subrange(p0[k] as int, p0[k + 1] as int));
                        assert(s1.subrange(p0[k] as int, i + 1 - lo) =~= s0.subrange(p0[k] as int, p0[k + 1] as int).push(c));
                    }
                }
            }
        } else {
            pos.push(i + 1 - lo);
            proof {
                let t1 = chars(s1);
                assert(t1 == t0.push(seq![c]));
                assert forall|k: int| 0 <= k < t1.len() implies #[trigger] pos@[k] < pos@[k + 1]
                    && t1[k] == s1.subrange(pos@[k] as int, pos@[k + 1] as int) by {
                    if k < t0.len() {
                        assert(t1[k] == t0[k]);
                        lemma_bounds_mono(s0, p0, k + 1, t0.len() as int);
                        assert(s0.subrange(p0[k] as int, p0[k + 1] as int) =~= s1.subrange(p0[k] as int, p0[k + 1] as int));
                    } else {
                        assert(s1.subrange(i - lo, i + 1 - lo) =~= seq![c]);
                    }
                }
            }
        }
        proof {
            let t1 = chars(s1);
            assert(pos@.len() == t1.len() + 1);
            assert(pos@[0] == 0);
            assert(pos@[t1.len() as int] == s1.len());
            assert(bounds_ok(s1, pos@));
        }
        i = i + 1;
    }
}

// ------------------------------------------------------------------------------------------------ the search

/// The literal `lit` occurs as one-byte characters from character `k` of `t`.
pub open spec fn char_match(t: Seq<Seq<u8>>, lit: Seq<u8>, k: int) -> bool {
    0 <= k && k + lit.len() <= t.len() && forall|x: int| 0 <= x < lit.len() ==> #[trigger] t[k + x] == seq![lit[x]]
}

/// `a` occurs as characters, and `b` after it.
pub open spec fn two_chars(t: Seq<Seq<u8>>, a: Seq<u8>, b: Seq<u8>) -> bool {
    exists|k0: int, k2: int| #[trigger] char_match(t, a, k0) && k0 + a.len() <= k2 && #[trigger] char_match(t, b, k2)
}

/// Whether `lit` occurs as characters from character `k` of `b[lo..hi]` (bounds `pos`).
fn match_at(b: &[u8], lo: usize, hi: usize, pos: &Vec<usize>, k: usize, lit: &Vec<u8>) -> (r: bool)
    requires lo <= hi <= b@.len(), bounds_ok(b@.subrange(lo as int, hi as int), pos@), k < pos@.len(),
    ensures r == char_match(chars(b@.subrange(lo as int, hi as int)), lit@, k as int),
{
    let ghost s = b@.subrange(lo as int, hi as int);
    let ghost t = chars(s);
    let n = pos.len() - 1;
    let m = lit.len();
    if m > n - k {
        return false;
    }
    let mut x: usize = 0;
    while x < m
        invariant
            lo <= hi <= b@.len(), bounds_ok(s, pos@), s == b@.subrange(lo as int, hi as int), t == chars(s), n == t.len(),
            m == lit@.len(), k + m <= n, x <= m,
            forall|y: int| 0 <= y < x ==> #[trigger] t[k + y] == seq![lit@[y]],
        decreases m - x,
    {
        let p = pos[k + x];
        let q = pos[k + x + 1];
        proof {
            assert(t[k + x] == s.subrange(p as int, q as int));
            lemma_bounds_mono(s, pos@, k + x + 1, n as int);
            assert(p < q && q <= s.len());
        }
        if q != p + 1 || b[lo + p] != lit[x] {
            proof {
                if q != p + 1 { assert(t[k + x].len() != 1); }
                else { assert(t[k + x][0] == b@[lo + p]); }
                assert(t[k + x] != seq![lit@[x as int]]);
            }
            return false;
        }
        proof {
            assert(s.subrange(p as int, q as int) =~= seq![lit@[x as int]]);
        }
        x = x + 1;
    }
    true
}

/// Character bounds increase.
pub proof fn lemma_bounds_mono(s: Seq<u8>, pos: Seq<usize>, i: int, j: int)
    requires bounds_ok(s, pos), 0 <= i <= j < pos.len(),
    ensures pos[i] <= pos[j],
    decreases j - i,
{
    if i < j {
        lemma_bounds_mono(s, pos, i, j - 1);
        assert(chars(s)[j - 1] == s.subrange(pos[j - 1] as int, pos[j] as int));
        assert(pos[j - 1] < pos[j]);
    }
}

/// `two_chars` over `b[lo..hi]` (bounds `pos`): the first occurrence of `a`, then any occurrence of `b` after it.
pub fn two_chars_exec(b: &[u8], lo: usize, hi: usize, pos: &Vec<usize>, a: &Vec<u8>, bb: &Vec<u8>) -> (r: bool)
    requires lo <= hi <= b@.len(), bounds_ok(b@.subrange(lo as int, hi as int), pos@), a@.len() >= 1, bb@.len() >= 1,
    ensures r == two_chars(chars(b@.subrange(lo as int, hi as int)), a@, bb@),
{
    let ghost s = b@.subrange(lo as int, hi as int);
    let ghost t = chars(s);
    let n = pos.len() - 1;
    let m1 = a.len();
    // The first character where `a` occurs.
    let mut k0: usize = 0;
    let mut found = false;
    while k0 < n && !found
        invariant
            bounds_ok(s, pos@), s == b@.subrange(lo as int, hi as int), t == chars(s), n == t.len(), lo <= hi <= b@.len(),
            k0 <= n, found ==> k0 < n && char_match(t, a@, k0 as int),
            forall|k: int| 0 <= k < k0 && !(found && k == k0) ==> !#[trigger] char_match(t, a@, k),
        decreases n - k0 + (if found { 0int } else { 1int }),
    {
        if match_at(b, lo, hi, pos, k0, a) {
            found = true;
        } else {
            k0 = k0 + 1;
        }
    }
    if !found {
        proof {
            assert forall|x: int, y: int| !(#[trigger] char_match(t, a@, x) && x + a@.len() <= y && #[trigger] char_match(t, bb@, y)) by {
                if char_match(t, a@, x) { assert(x < n); }
            }
        }
        return false;
    }
    if m1 > n - k0 {
        return false;
    }
    let mut k2 = k0 + m1;
    while k2 < n
        invariant
            bounds_ok(s, pos@), s == b@.subrange(lo as int, hi as int), t == chars(s), n == t.len(), lo <= hi <= b@.len(),
            k0 < n, char_match(t, a@, k0 as int), forall|k: int| 0 <= k < k0 ==> !#[trigger] char_match(t, a@, k),
            m1 == a@.len(), k0 + m1 <= k2 <= n,
            forall|k: int| k0 + m1 <= k < k2 ==> !#[trigger] char_match(t, bb@, k),
        decreases n - k2,
    {
        if match_at(b, lo, hi, pos, k2, bb) {
            return true;
        }
        k2 = k2 + 1;
    }
    proof {
        assert forall|x: int, y: int| !(#[trigger] char_match(t, a@, x) && x + a@.len() <= y && #[trigger] char_match(t, bb@, y)) by {
            if char_match(t, a@, x) && x + a@.len() <= y && char_match(t, bb@, y) {
                assert(x >= k0);
                assert(y < n);
            }
        }
    }
    false
}

// ------------------------------------------------------------------------------------------------ the theorem

/// Literal tokens at character `k` are the literal's one-byte characters there.
proof fn lemma_toks_chars(t: Seq<Seq<u8>>, pat: Seq<u8>, toks: Seq<LikeTok>, j: int, m: int, k: int)
    requires
        0 <= j, j + m <= pat.len(), m >= 0, toks.len() == pat.len(),
        forall|q: int| j <= q < j + m ==> (#[trigger] toks[q]) == LikeTok::Lit(seq![pat[q]]),
    ensures crate::agent::common::like_two::toks_at(t, toks, j, m, k) == char_match(t, pat.subrange(j, j + m), k),
{
    let lit = pat.subrange(j, j + m);
    if crate::agent::common::like_two::toks_at(t, toks, j, m, k) {
        assert forall|x: int| 0 <= x < lit.len() implies #[trigger] t[k + x] == seq![lit[x]] by {
            let q = j + x;
            assert(t[k - j + q] == toks[q]->Lit_0);
        }
    }
    if char_match(t, lit, k) {
        assert forall|q: int| j <= q < j + m implies #[trigger] t[k - j + q] == toks[q]->Lit_0 by {
            assert(t[k + (q - j)] == seq![lit[q - j]]);
        }
    }
}

/// `s LIKE pat` for a two-segment pattern and any text is the two-occurrence test over its characters.
pub proof fn lemma_like_two_chars(s: Seq<u8>, pat: Seq<u8>, m1: int, m2: int)
    requires two_pattern(pat, m1, m2),
    ensures
        like_value(Val::Text(s), Val::Text(pat), Val::Text(seq![92u8]))
            == Ok::<Val, SqlError>(Val::Bool(two_chars(chars(s), two_lit1(pat, m1), two_lit2(pat, m1, m2)))),
{
    assert(plain_pattern(pat)) by {
        assert forall|i: int| 0 <= i < pat.len() implies #[trigger] pat[i] < 0x80u8 && pat[i] != 0x5Cu8 by {
            if 1 <= i <= m1 { assert(lit_byte(pat[i])); }
            else if m1 + 2 <= i <= m1 + m2 + 1 { assert(lit_byte(pat[i])); }
        }
    }
    lemma_like_plain(s, pat);
    lemma_plain_tokens(pat);
    let toks = like_tokens(chars(pat), Some(backslash_char()), 0);
    let t = chars(s);
    assert forall|q: int| (q == 0 || q == m1 + 1 || q == m1 + m2 + 2) implies (#[trigger] toks[q]) is Any by {
        assert(toks[q] == plain_tok(seq![pat[q]]));
        assert(seq![pat[q]] =~= pct());
    }
    assert forall|q: int| 1 <= q <= m1 implies (#[trigger] toks[q]) == LikeTok::Lit(seq![pat[q]]) by {
        assert(lit_byte(pat[q]));
        assert(toks[q] == plain_tok(seq![pat[q]]));
        if seq![pat[q]] == pct() { assert(seq![pat[q]][0] == 0x25u8); }
        if seq![pat[q]] == underscore() { assert(seq![pat[q]][0] == 0x5Fu8); }
    }
    assert forall|q: int| m1 + 2 <= q <= m1 + m2 + 1 implies (#[trigger] toks[q]) == LikeTok::Lit(seq![pat[q]]) by {
        assert(lit_byte(pat[q]));
        assert(toks[q] == plain_tok(seq![pat[q]]));
        if seq![pat[q]] == pct() { assert(seq![pat[q]][0] == 0x25u8); }
        if seq![pat[q]] == underscore() { assert(seq![pat[q]][0] == 0x5Fu8); }
    }
    crate::agent::common::like_two::lemma_std_two(t, toks, m1, m2);
    let a = two_lit1(pat, m1);
    let b = two_lit2(pat, m1, m2);
    assert(a.len() == m1 && b.len() == m2);
    if like_std(t, toks, 0, 0) {
        let (k0, k2) = choose|k0: int, k2: int| #[trigger] crate::agent::common::like_two::toks_at(t, toks, 1, m1, k0)
            && k0 + m1 <= k2 && #[trigger] crate::agent::common::like_two::toks_at(t, toks, m1 + 2, m2, k2);
        lemma_toks_chars(t, pat, toks, 1, m1, k0);
        lemma_toks_chars(t, pat, toks, m1 + 2, m2, k2);
        assert(char_match(t, a, k0) && char_match(t, b, k2));
    }
    if two_chars(t, a, b) {
        let (k0, k2) = choose|k0: int, k2: int| #[trigger] char_match(t, a, k0) && k0 + a.len() <= k2 && #[trigger] char_match(t, b, k2);
        lemma_toks_chars(t, pat, toks, 1, m1, k0);
        lemma_toks_chars(t, pat, toks, m1 + 2, m2, k2);
        assert(crate::agent::common::like_two::toks_at(t, toks, 1, m1, k0));
        assert(crate::agent::common::like_two::toks_at(t, toks, m1 + 2, m2, k2));
    }
}

/// A byte of a character of `s` is a byte of `s`.
pub proof fn lemma_char_byte(s: Seq<u8>, k: int, x: int)
    requires 0 <= k < chars(s).len(), 0 <= x < chars(s)[k].len(),
    ensures has_byte(s, chars(s)[k][x]),
    decreases s.len(),
{
    let d = s.drop_last();
    let cs = chars(d);
    let c = chars(s)[k][x];
    if is_cont(s.last()) && cs.len() > 0 {
        assert(chars(s) == cs.drop_last().push(cs.last().push(s.last())));
        if k < cs.len() - 1 {
            assert(chars(s)[k] == cs[k]);
            lemma_char_byte(d, k, x);
            let i = choose|i: int| 0 <= i < d.len() && d[i] == c;
            assert(s[i] == c);
        } else if x < cs.last().len() {
            assert(chars(s)[k][x] == cs[k][x]);
            lemma_char_byte(d, k, x);
            let i = choose|i: int| 0 <= i < d.len() && d[i] == c;
            assert(s[i] == c);
        } else {
            assert(c == s.last());
            assert(s[s.len() - 1] == c);
        }
    } else {
        assert(chars(s) == cs.push(seq![s.last()]));
        if k < cs.len() {
            assert(chars(s)[k] == cs[k]);
            lemma_char_byte(d, k, x);
            let i = choose|i: int| 0 <= i < d.len() && d[i] == c;
            assert(s[i] == c);
        } else {
            assert(c == s.last());
            assert(s[s.len() - 1] == c);
        }
    }
}

/// A text without the first byte of `a` has no character occurrence of `a`.
pub proof fn lemma_two_chars_byte(s: Seq<u8>, a: Seq<u8>, b: Seq<u8>)
    requires a.len() >= 1, two_chars(chars(s), a, b),
    ensures has_byte(s, a[0]),
{
    let t = chars(s);
    let (k0, k2) = choose|k0: int, k2: int| #[trigger] char_match(t, a, k0) && k0 + a.len() <= k2 && #[trigger] char_match(t, b, k2);
    assert(t[k0 + 0] == seq![a[0]]);
    lemma_char_byte(s, k0, 0);
}

} // verus!
