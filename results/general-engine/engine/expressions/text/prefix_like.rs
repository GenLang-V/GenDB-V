//! LIKE with a prefix pattern (`lit%`: plain bytes, then one final `%`) over a byte range, without parsing the
//! pattern per row: the kernel leaf records the literal's length once (`prefix_len`), and each row is one ASCII
//! check and one comparison of its first bytes (`like_prefix`, `no_unwind`, usable in worker bodies).
//!
//! Proof: the pattern's tokens are the literal's characters (one segment, `lemma_plain_seg`) followed by `Any`
//! (`lemma_tok_any`, `lemma_toks_end`); the segment matches at 0 exactly when the text starts with the literal, and
//! `Any` matches every suffix (`lemma_any_tail`). On ASCII text this is the LIKE truth (`lemma_like_core`). The
//! token lemmas are `literal_like_matcher`'s, the segment lemmas `like_and_substring`'s.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::chars::*;
use crate::spec::fns::like::*;
use crate::bridge::fns::like::{no_dangling, lemma_like_mt_std};
use crate::agent::expressions::text::like_and_substring::{
    byte_chars, ptoks, ls, seg_ok, LikePattern, like_pattern_wf, like_truth, lemma_ls_step, lemma_seg_split,
    lemma_like_core
};
use crate::agent::expressions::text::literal_like_matcher::{
    pkind, bytes_at, ascii_fast, ascii_words, lemma_tok_any, lemma_toks_end, lemma_plain_seg, lemma_bytes_range,
    pkind_exec
};

verus! {

// ---------------------------------------------------------------------------------------------------------
// Token lemmas.
// ---------------------------------------------------------------------------------------------------------

proof fn lemma_any_tail(t: Seq<Seq<u8>>, i: int)
    requires 0 <= i <= t.len(),
    ensures ls(t, seq![LikeTok::Any], i),
    decreases t.len() - i,
{
    let p = seq![LikeTok::Any];
    lemma_ls_step(t, p, i);
    assert(p.drop_first() =~= Seq::<LikeTok>::empty());
    lemma_ls_step(t, Seq::<LikeTok>::empty(), i);
    if i < t.len() {
        lemma_any_tail(t, i + 1);
    }
}

// ---------------------------------------------------------------------------------------------------------
// Prefix patterns.
// ---------------------------------------------------------------------------------------------------------

pub open spec fn pfx_ok(p: Seq<u8>, e: Option<u8>, m: int) -> bool {
    &&& 1 <= m
    &&& p.len() == m + 1
    &&& pkind(p[m], e) == 1
    &&& forall|j: int| 0 <= j < m ==> pkind(#[trigger] p[j], e) == 0
}

/// The length of the literal of a prefix pattern (`0`: the pattern is not of that form).
pub fn prefix_len(lp: &LikePattern) -> (r: usize)
    ensures r > 0 ==> pfx_ok(lp.pat@, lp.esc, r as int),
{
    let pl = lp.pat.len();
    if pl < 2 {
        return 0;
    }
    let m = pl - 1;
    if pkind_exec(lp.pat[m], lp.esc) != 1 {
        return 0;
    }
    let mut j: usize = 0;
    while j < m
        invariant
            pl == lp.pat@.len(),
            m + 1 == pl,
            j <= m,
            forall|i: int| 0 <= i < j ==> pkind(#[trigger] lp.pat@[i], lp.esc) == 0,
        decreases m - j,
    {
        if pkind_exec(lp.pat[j], lp.esc) != 0 {
            return 0;
        }
        j = j + 1;
    }
    m
}

proof fn lemma_prefix_ls(x: Seq<u8>, p: Seq<u8>, e: Option<u8>, m: int)
    requires pfx_ok(p, e, m),
    ensures ls(byte_chars(x), ptoks(p, e, 0), 0) == (m <= x.len() && bytes_at(x, 0, p, 0, m)),
{
    let t = byte_chars(x);
    let pp = ptoks(p, e, 0);
    lemma_plain_seg(x, p, e, 0, m);
    assert(seg_ok(t, pp, 0) == (m <= x.len() && bytes_at(x, 0, p, 0, m)));
    lemma_seg_split(t, pp, 0);
    lemma_tok_any(p, e, m);
    lemma_toks_end(p, e);
    assert(ptoks(p, e, m) =~= seq![LikeTok::Any]);
    if m <= x.len() {
        lemma_any_tail(t, m);
    }
}

fn prefix_eq(s: &[u8], lo: usize, p: &Vec<u8>, m: usize) -> (r: bool)
    requires
        lo + m <= s@.len(),
        lo + m <= usize::MAX,
        m <= p@.len(),
    ensures r == bytes_at(s@, lo as int, p@, 0, m as int),
    no_unwind
{
    let _pl = p.len();
    let mut j: usize = 0;
    while j < m
        invariant
            j <= m,
            lo + m <= s@.len(),
            lo + m <= usize::MAX,
            m <= p@.len(),
            _pl == p@.len(),
            bytes_at(s@, lo as int, p@, 0, j as int),
        decreases m - j,
    {
        if s[lo + j] != p[j] {
            proof {
                assert(!(s@[lo + j] == p@[0 + j]));
            }
            return false;
        }
        proof {
            assert forall|i: int| 0 <= i < j + 1 implies #[trigger] s@[lo + i] == p@[0 + i] by {
                if i < j {
                    assert(bytes_at(s@, lo as int, p@, 0, j as int));
                }
            }
        }
        j = j + 1;
    }
    true
}

/// PostgreSQL's LIKE truth of `s[lo .. hi]` against a prefix pattern of `m` literal bytes (`None` when the range is
/// not ASCII; `no_unwind`).
pub fn like_prefix(lp: &LikePattern, m: usize, s: &[u8], lo: usize, hi: usize) -> (r: Option<bool>)
    requires
        like_pattern_wf(*lp),
        pfx_ok(lp.pat@, lp.esc, m as int),
        lo <= hi <= s@.len(),
    ensures
        r matches Some(x) ==> x == like_truth(*lp, s@.subrange(lo as int, hi as int)),
    no_unwind
{
    let ghost x = s@.subrange(lo as int, hi as int);
    let ghost p = lp.pat@;
    let asc = if hi - lo < 128 { ascii_words(s, lo, hi) } else { ascii_fast(s, lo, hi) };
    if !asc {
        return None;
    }
    let n = hi - lo;
    let b = if m > n { false } else { prefix_eq(s, lo, &lp.pat, m) };
    proof {
        lemma_prefix_ls(x, p, lp.esc, m as int);
        if m <= n {
            lemma_bytes_range(s@, lo as int, n as int, 0, p, 0, m as int);
            assert(s@.subrange(lo as int, lo + n) == x);
        }
        lemma_like_core(x, p, lp.esc, b);
    }
    Some(b)
}

} // verus!
