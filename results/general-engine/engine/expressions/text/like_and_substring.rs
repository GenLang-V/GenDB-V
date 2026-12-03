//! LIKE and SUBSTRING on borrowed ASCII text without per-call allocation, proved equal to `spec::fns::like` and
//! `spec::fns::substring`.
//!
//! On ASCII bytes every byte is one character (`lemma_ascii_chars`), so the pattern tokens can be read straight
//! from the pattern bytes (`tok_at`) and the text compared bytewise. The matcher splits the pattern at `%` into
//! segments of literals and `_`: the first segment is anchored at the start, the last at the end, and every
//! middle segment is matched at its leftmost occurrence (greedy; correct because what follows a `%` matching
//! from a position also matches from every earlier one). The proof goes through the standard meaning
//! `like_std`, which PostgreSQL's matcher `like_mt` agrees with on patterns without a dangling escape
//! (`bridge::fns::like::lemma_like_mt_std`).
use vstd::prelude::*;
use vstd::slice::slice_subrange;
use crate::spec::value::*;
use crate::spec::ast::ScalarFn;
use crate::spec::chars::*;
use crate::spec::fns::apply_fn;
use crate::spec::fns::like::*;
use crate::spec::fns::substring::*;
use crate::bridge::fns::like::{no_dangling, lemma_like_mt_std};
use crate::agent::values::sql_values::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::exec::ast::*;

verus! {

// ---------------------------------------------------------------------------------------------------------
// ASCII text: one byte per character.
// ---------------------------------------------------------------------------------------------------------

pub open spec fn is_ascii(b: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < b.len() ==> #[trigger] b[i] < 0x80u8
}

pub open spec fn byte_chars(b: Seq<u8>) -> Seq<Seq<u8>> {
    Seq::new(b.len(), |i: int| seq![b[i]])
}

pub proof fn lemma_ascii_chars(b: Seq<u8>)
    requires is_ascii(b),
    ensures chars(b) == byte_chars(b),
    decreases b.len(),
{
    if b.len() > 0 {
        let d = b.drop_last();
        assert(is_ascii(d)) by {
            assert forall|i: int| 0 <= i < d.len() implies #[trigger] d[i] < 0x80u8 by {
                assert(d[i] == b[i]);
            }
        }
        lemma_ascii_chars(d);
        assert(b[b.len() - 1] < 0x80u8);
        assert(!is_cont(b.last()));
        assert(byte_chars(b) =~= byte_chars(d).push(seq![b.last()]));
    } else {
        assert(chars(b) =~= byte_chars(b));
    }
}

pub proof fn lemma_chars_one(x: u8)
    ensures chars(seq![x]) == seq![seq![x]],
{
    let b = seq![x];
    assert(b.drop_last() =~= Seq::<u8>::empty());
    assert(chars(b.drop_last()) =~= Seq::<Seq<u8>>::empty());
    assert(chars(b) =~= seq![seq![x]]);
}

pub proof fn lemma_concat_byte_chars(x: Seq<u8>)
    ensures concat(byte_chars(x)) == x,
    decreases x.len(),
{
    if x.len() > 0 {
        lemma_concat_byte_chars(x.drop_last());
        assert(byte_chars(x).drop_last() =~= byte_chars(x.drop_last()));
        assert(byte_chars(x).last() == seq![x.last()]);
        assert(x.drop_last() + seq![x.last()] =~= x);
    } else {
        assert(x =~= Seq::<u8>::empty());
    }
}

pub proof fn lemma_seq1_eq(a: u8, b: u8)
    ensures (seq![a] == seq![b]) == (a == b),
{
    if seq![a] == seq![b] {
        assert(seq![a][0] == seq![b][0]);
    }
}

pub fn is_ascii_exec(b: &[u8]) -> (r: bool)
    ensures r == is_ascii(b@),
{
    let n = b.len();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            n == b@.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] b@[j] < 0x80u8,
        decreases n - i,
    {
        if b[i] >= 0x80u8 {
            return false;
        }
        i = i + 1;
    }
    true
}

// ---------------------------------------------------------------------------------------------------------
// Pattern tokens read from ASCII pattern bytes.
// ---------------------------------------------------------------------------------------------------------

/// A pattern token over one-byte characters (`spec::fns::like::LikeTok`).
#[derive(Clone, Copy)]
pub enum BTok {
    Lit(u8),
    One,
    Any,
    Dangling,
}

pub open spec fn btok_view(t: BTok) -> LikeTok {
    match t {
        BTok::Lit(c) => LikeTok::Lit(seq![c]),
        BTok::One => LikeTok::One,
        BTok::Any => LikeTok::Any,
        BTok::Dangling => LikeTok::Dangling,
    }
}

/// The escape character of a one-byte escape (`None`: no escaping).
pub open spec fn esc_view(e: Option<u8>) -> Option<Seq<u8>> {
    match e {
        Some(x) => Some(seq![x]),
        None => None,
    }
}

pub open spec fn ptoks(p: Seq<u8>, e: Option<u8>, q: int) -> Seq<LikeTok> {
    like_tokens(byte_chars(p), esc_view(e), q)
}

/// The token starting at byte `q` and the byte position after it.
fn tok_at(p: &[u8], e: Option<u8>, q: usize) -> (r: (BTok, usize))
    requires q < p@.len(),
    ensures
        q < r.1 <= p@.len(),
        r.0 is Any ==> r.1 == q + 1,
        ptoks(p@, e, q as int) == seq![btok_view(r.0)] + ptoks(p@, e, r.1 as int),
{
    let ghost pc = byte_chars(p@);
    let ghost ev = esc_view(e);
    let x = p[q];
    assert(pc[q as int] == seq![x]);
    let is_esc = match e {
        Some(c) => c == x,
        None => false,
    };
    proof {
        match e {
            Some(c) => lemma_seq1_eq(c, x),
            None => {},
        }
    }
    assert(is_esc == (ev == Some(pc[q as int])));
    if is_esc {
        if q + 1 >= p.len() {
            proof {
                assert(ptoks(p@, e, p@.len() as int) =~= Seq::<LikeTok>::empty());
                assert(ptoks(p@, e, q as int) =~= seq![LikeTok::Dangling] + ptoks(p@, e, p@.len() as int));
            }
            (BTok::Dangling, p.len())
        } else {
            let y = p[q + 1];
            assert(pc[q + 1] == seq![y]);
            (BTok::Lit(y), q + 2)
        }
    } else {
        proof {
            lemma_seq1_eq(x, 0x25u8);
            lemma_seq1_eq(x, 0x5Fu8);
        }
        if x == 0x25u8 {
            (BTok::Any, q + 1)
        } else if x == 0x5Fu8 {
            (BTok::One, q + 1)
        } else {
            (BTok::Lit(x), q + 1)
        }
    }
}

/// `true` only if the pattern has no dangling escape (then the matcher never raises).
fn no_dangling_exec(p: &[u8], e: Option<u8>) -> (r: bool)
    ensures r ==> no_dangling(ptoks(p@, e, 0)),
{
    let pl = p.len();
    let mut q: usize = 0;
    while q < pl
        invariant
            q <= pl,
            pl == p@.len(),
            no_dangling(ptoks(p@, e, q as int)) ==> no_dangling(ptoks(p@, e, 0)),
        decreases pl - q,
    {
        let (tk, nx) = tok_at(p, e, q);
        let dangling = match tk {
            BTok::Dangling => true,
            _ => false,
        };
        if dangling {
            return false;
        }
        proof {
            let cur = ptoks(p@, e, q as int);
            let nxt = ptoks(p@, e, nx as int);
            if no_dangling(nxt) {
                assert forall|m: int| 0 <= m < cur.len() implies !(#[trigger] cur[m] is Dangling) by {
                    if m > 0 {
                        assert(cur[m] == nxt[m - 1]);
                    }
                }
            }
        }
        q = nx;
    }
    assert(ptoks(p@, e, q as int) =~= Seq::<LikeTok>::empty());
    true
}

// ---------------------------------------------------------------------------------------------------------
// The standard meaning on token suffixes, and the segment decomposition.
// ---------------------------------------------------------------------------------------------------------

/// `t[i..]` matches the tokens `p` (standard meaning, `like_std` from the first token).
pub open spec fn ls(t: Seq<Seq<u8>>, p: Seq<LikeTok>, i: int) -> bool {
    like_std(t, p, i, 0)
}

/// Some suffix `t[k..]`, `k >= i`, matches `p`.
pub open spec fn lsf(t: Seq<Seq<u8>>, p: Seq<LikeTok>, i: int) -> bool {
    exists|k: int| i <= k <= t.len() && #[trigger] ls(t, p, k)
}

/// The tokens before the first `%`: their number.
pub open spec fn seg_len(p: Seq<LikeTok>) -> nat
    decreases p.len(),
{
    if p.len() == 0 {
        0
    } else if p[0] is Any {
        0
    } else {
        1 + seg_len(p.drop_first())
    }
}

/// The tokens from the first `%` on (empty when there is none).
pub open spec fn seg_rest(p: Seq<LikeTok>) -> Seq<LikeTok>
    decreases p.len(),
{
    if p.len() == 0 {
        p
    } else if p[0] is Any {
        p
    } else {
        seg_rest(p.drop_first())
    }
}

/// The tokens before the first `%` match the text at `k` (one character each).
pub open spec fn seg_ok(t: Seq<Seq<u8>>, p: Seq<LikeTok>, k: int) -> bool
    decreases p.len(),
{
    if p.len() == 0 {
        true
    } else {
        match p[0] {
            LikeTok::Any => true,
            LikeTok::Lit(c) => 0 <= k < t.len() && t[k] == c && seg_ok(t, p.drop_first(), k + 1),
            LikeTok::One => 0 <= k < t.len() && seg_ok(t, p.drop_first(), k + 1),
            LikeTok::Dangling => false,
        }
    }
}

pub proof fn lemma_std_shift(t: Seq<Seq<u8>>, p: Seq<LikeTok>, i: int, j: int)
    requires
        1 <= j,
        p.len() >= 1,
    ensures
        like_std(t, p, i, j) == like_std(t, p.drop_first(), i, j - 1),
    decreases (t.len() - i) + (p.len() - j),
{
    if i < 0 || i > t.len() {
    } else if j >= p.len() {
    } else {
        assert(p[j] == p.drop_first()[j - 1]);
        match p[j] {
            LikeTok::Lit(c) => {
                if i < t.len() {
                    lemma_std_shift(t, p, i + 1, j + 1);
                }
            },
            LikeTok::One => {
                if i < t.len() {
                    lemma_std_shift(t, p, i + 1, j + 1);
                }
            },
            LikeTok::Any => {
                lemma_std_shift(t, p, i, j + 1);
                if i < t.len() {
                    lemma_std_shift(t, p, i + 1, j);
                }
            },
            LikeTok::Dangling => {},
        }
    }
}

pub proof fn lemma_ls_step(t: Seq<Seq<u8>>, p: Seq<LikeTok>, i: int)
    requires 0 <= i <= t.len(),
    ensures
        p.len() == 0 ==> ls(t, p, i) == (i == t.len()),
        p.len() > 0 ==> ls(t, p, i) == match p[0] {
            LikeTok::Lit(c) => i < t.len() && t[i] == c && ls(t, p.drop_first(), i + 1),
            LikeTok::One => i < t.len() && ls(t, p.drop_first(), i + 1),
            LikeTok::Any => ls(t, p.drop_first(), i) || (i < t.len() && ls(t, p, i + 1)),
            LikeTok::Dangling => false,
        },
{
    if p.len() > 0 {
        lemma_std_shift(t, p, i, 1);
        lemma_std_shift(t, p, i + 1, 1);
    }
}

pub proof fn lemma_seg_rest_shape(p: Seq<LikeTok>)
    ensures seg_rest(p).len() == 0 || seg_rest(p)[0] is Any,
    decreases p.len(),
{
    if p.len() > 0 && !(p[0] is Any) {
        lemma_seg_rest_shape(p.drop_first());
    }
}

pub proof fn lemma_seg_split(t: Seq<Seq<u8>>, p: Seq<LikeTok>, k: int)
    requires 0 <= k <= t.len(),
    ensures
        ls(t, p, k) == (seg_ok(t, p, k) && ls(t, seg_rest(p), k + seg_len(p))),
        seg_ok(t, p, k) ==> k + seg_len(p) <= t.len(),
    decreases p.len(),
{
    lemma_ls_step(t, p, k);
    if p.len() > 0 && !(p[0] is Any) && k < t.len() {
        lemma_seg_split(t, p.drop_first(), k + 1);
    }
}

pub proof fn lemma_any_from(t: Seq<Seq<u8>>, p: Seq<LikeTok>, i: int)
    requires
        0 <= i <= t.len(),
        p.len() > 0,
        p[0] is Any,
    ensures
        ls(t, p, i) == lsf(t, p.drop_first(), i),
    decreases t.len() - i,
{
    lemma_ls_step(t, p, i);
    let r = p.drop_first();
    if i < t.len() {
        lemma_any_from(t, p, i + 1);
        if lsf(t, r, i) {
            let k = choose|k: int| i <= k <= t.len() && #[trigger] ls(t, r, k);
            if k > i {
                assert(lsf(t, r, i + 1));
            }
        }
        if lsf(t, r, i + 1) {
            let k = choose|k: int| i + 1 <= k <= t.len() && #[trigger] ls(t, r, k);
            assert(lsf(t, r, i));
        }
        if ls(t, r, i) {
            assert(lsf(t, r, i));
        }
    } else {
        if lsf(t, r, i) {
            let k = choose|k: int| i <= k <= t.len() && #[trigger] ls(t, r, k);
            assert(k == i);
        }
        if ls(t, r, i) {
            assert(lsf(t, r, i));
        }
    }
}

pub proof fn lemma_lsf_empty(t: Seq<Seq<u8>>, p: Seq<LikeTok>, i: int)
    requires
        p.len() == 0,
        0 <= i <= t.len(),
    ensures lsf(t, p, i),
{
    lemma_ls_step(t, p, t.len() as int);
    assert(ls(t, p, t.len() as int));
}

pub proof fn lemma_lsf_any(t: Seq<Seq<u8>>, p: Seq<LikeTok>, i: int)
    requires
        0 <= i <= t.len(),
        p.len() > 0,
        p[0] is Any,
    ensures lsf(t, p, i) == lsf(t, p.drop_first(), i),
{
    let r = p.drop_first();
    if lsf(t, p, i) {
        let k = choose|k: int| i <= k <= t.len() && #[trigger] ls(t, p, k);
        lemma_any_from(t, p, k);
        let b = choose|b: int| k <= b <= t.len() && #[trigger] ls(t, r, b);
        assert(lsf(t, r, i));
    }
    if lsf(t, r, i) {
        let b = choose|b: int| i <= b <= t.len() && #[trigger] ls(t, r, b);
        lemma_any_from(t, p, b);
        assert(lsf(t, r, b));
        assert(ls(t, p, b));
        assert(lsf(t, p, i));
    }
}

pub proof fn lemma_lsf_last(t: Seq<Seq<u8>>, p: Seq<LikeTok>, i: int)
    requires
        0 <= i <= t.len(),
        seg_rest(p).len() == 0,
    ensures
        lsf(t, p, i) == (i + seg_len(p) <= t.len() && seg_ok(t, p, t.len() - seg_len(p))),
{
    let m = seg_len(p) as int;
    let n = t.len() as int;
    if lsf(t, p, i) {
        let k = choose|k: int| i <= k <= n && #[trigger] ls(t, p, k);
        lemma_seg_split(t, p, k);
        lemma_ls_step(t, seg_rest(p), k + m);
        assert(k + m == n);
    }
    if i + m <= n && seg_ok(t, p, n - m) {
        lemma_seg_split(t, p, n - m);
        lemma_ls_step(t, seg_rest(p), n);
        assert(ls(t, p, n - m));
        assert(lsf(t, p, i));
    }
}

pub proof fn lemma_lsf_leftmost(t: Seq<Seq<u8>>, p: Seq<LikeTok>, i: int, k0: int)
    requires
        0 <= i <= k0,
        k0 + seg_len(p) <= t.len(),
        seg_rest(p).len() > 0,
        seg_ok(t, p, k0),
        forall|k: int| i <= k < k0 ==> !#[trigger] seg_ok(t, p, k),
    ensures
        lsf(t, p, i) == lsf(t, seg_rest(p).drop_first(), k0 + seg_len(p)),
{
    let m = seg_len(p) as int;
    let n = t.len() as int;
    let r0 = seg_rest(p);
    let r = r0.drop_first();
    lemma_seg_rest_shape(p);
    lemma_seg_split(t, p, k0);
    lemma_any_from(t, r0, k0 + m);
    if lsf(t, p, i) {
        let k = choose|k: int| i <= k <= n && #[trigger] ls(t, p, k);
        lemma_seg_split(t, p, k);
        assert(k >= k0);
        lemma_any_from(t, r0, k + m);
        let b = choose|b: int| k + m <= b <= n && #[trigger] ls(t, r, b);
        assert(lsf(t, r, k0 + m));
    }
    if lsf(t, r, k0 + m) {
        assert(ls(t, p, k0));
        assert(lsf(t, p, i));
    }
}

pub proof fn lemma_lsf_none(t: Seq<Seq<u8>>, p: Seq<LikeTok>, i: int)
    requires
        0 <= i <= t.len(),
        forall|k: int| i <= k && k + seg_len(p) <= t.len() ==> !#[trigger] seg_ok(t, p, k),
    ensures !lsf(t, p, i),
{
    if lsf(t, p, i) {
        let k = choose|k: int| i <= k <= t.len() && #[trigger] ls(t, p, k);
        lemma_seg_split(t, p, k);
    }
}

// ---------------------------------------------------------------------------------------------------------
// The executable matcher.
// ---------------------------------------------------------------------------------------------------------

fn seg_match_at(s: &[u8], p: &[u8], e: Option<u8>, q: usize, k: usize) -> (r: bool)
    requires
        q <= p@.len(),
        k <= s@.len(),
    ensures r == seg_ok(byte_chars(s@), ptoks(p@, e, q as int), k as int),
{
    let ghost t = byte_chars(s@);
    let n = s.len();
    let pl = p.len();
    let mut qq = q;
    let mut kk = k;
    loop
        invariant
            q <= qq <= pl,
            pl == p@.len(),
            n == s@.len(),
            k <= kk <= n,
            t == byte_chars(s@),
            seg_ok(t, ptoks(p@, e, qq as int), kk as int) == seg_ok(t, ptoks(p@, e, q as int), k as int),
        decreases pl - qq,
    {
        if qq >= pl {
            return true;
        }
        let (tk, nx) = tok_at(p, e, qq);
        let ghost cur = ptoks(p@, e, qq as int);
        proof {
            assert(cur[0] == btok_view(tk));
            assert(cur.drop_first() =~= ptoks(p@, e, nx as int));
        }
        match tk {
            BTok::Any => {
                return true;
            },
            BTok::Dangling => {
                return false;
            },
            BTok::Lit(c) => {
                if kk < n && s[kk] == c {
                    proof {
                        lemma_seq1_eq(s@[kk as int], c);
                    }
                    kk = kk + 1;
                    qq = nx;
                } else {
                    proof {
                        if kk < n {
                            lemma_seq1_eq(s@[kk as int], c);
                        }
                    }
                    return false;
                }
            },
            BTok::One => {
                if kk < n {
                    kk = kk + 1;
                    qq = nx;
                } else {
                    return false;
                }
            },
        }
    }
}

/// The segment at byte `q`: its number of tokens and the byte position after it (the end, or a `%`).
fn seg_info(p: &[u8], e: Option<u8>, q: usize) -> (r: (usize, usize))
    requires q <= p@.len(),
    ensures
        q <= r.1 <= p@.len(),
        r.0 <= r.1 - q,
        r.0 as int == seg_len(ptoks(p@, e, q as int)),
        seg_rest(ptoks(p@, e, q as int)) == ptoks(p@, e, r.1 as int),
        r.1 < p@.len() ==> ptoks(p@, e, r.1 as int) == seq![LikeTok::Any] + ptoks(p@, e, r.1 + 1),
{
    let pl = p.len();
    let mut qq = q;
    let mut m: usize = 0;
    loop
        invariant
            q <= qq <= pl,
            pl == p@.len(),
            m <= qq - q,
            m + seg_len(ptoks(p@, e, qq as int)) == seg_len(ptoks(p@, e, q as int)),
            seg_rest(ptoks(p@, e, qq as int)) == seg_rest(ptoks(p@, e, q as int)),
        decreases pl - qq,
    {
        if qq >= pl {
            return (m, qq);
        }
        let (tk, nx) = tok_at(p, e, qq);
        let ghost cur = ptoks(p@, e, qq as int);
        proof {
            assert(cur[0] == btok_view(tk));
            assert(cur.drop_first() =~= ptoks(p@, e, nx as int));
        }
        match tk {
            BTok::Any => {
                return (m, qq);
            },
            _ => {
                m = m + 1;
                qq = nx;
            },
        }
    }
}

fn find_seg(s: &[u8], p: &[u8], e: Option<u8>, q: usize, m: usize, i: usize) -> (r: Option<usize>)
    requires
        q <= p@.len(),
        i <= s@.len(),
        m as int == seg_len(ptoks(p@, e, q as int)),
    ensures
        match r {
            Some(k) => i <= k && k + m <= s@.len() && seg_ok(byte_chars(s@), ptoks(p@, e, q as int), k as int)
                && forall|kk: int| i <= kk < k ==> !#[trigger] seg_ok(byte_chars(s@), ptoks(p@, e, q as int), kk),
            None => forall|kk: int| i <= kk && kk + m <= s@.len()
                ==> !#[trigger] seg_ok(byte_chars(s@), ptoks(p@, e, q as int), kk),
        },
{
    let ghost t = byte_chars(s@);
    let ghost pq = ptoks(p@, e, q as int);
    let n = s.len();
    if m > n {
        return None;
    }
    let last = n - m;
    let mut k = i;
    while k <= last
        invariant
            i <= k,
            last + m == n,
            n == s@.len(),
            q <= p@.len(),
            t == byte_chars(s@),
            pq == ptoks(p@, e, q as int),
            forall|kk: int| i <= kk < k ==> !#[trigger] seg_ok(t, pq, kk),
        decreases last + 1 - k,
    {
        if seg_match_at(s, p, e, q, k) {
            return Some(k);
        }
        if k == last {
            return None;
        }
        k = k + 1;
    }
    None
}

fn like_core(s: &[u8], p: &[u8], e: Option<u8>) -> (r: bool)
    ensures r == ls(byte_chars(s@), ptoks(p@, e, 0), 0),
{
    let ghost t = byte_chars(s@);
    let n = s.len();
    let pl = p.len();
    // The first segment, anchored at the start.
    let (m0, q0) = seg_info(p, e, 0);
    proof {
        lemma_seg_split(t, ptoks(p@, e, 0), 0);
    }
    if !seg_match_at(s, p, e, 0, 0) {
        return false;
    }
    if q0 >= pl {
        proof {
            lemma_ls_step(t, ptoks(p@, e, q0 as int), m0 as int);
        }
        return m0 == n;
    }
    proof {
        let r0 = ptoks(p@, e, q0 as int);
        lemma_any_from(t, r0, m0 as int);
        assert(r0.drop_first() =~= ptoks(p@, e, q0 + 1));
    }
    let mut i = m0;
    let mut q = q0 + 1;
    loop
        invariant
            i <= n,
            q <= pl,
            n == s@.len(),
            pl == p@.len(),
            t == byte_chars(s@),
            lsf(t, ptoks(p@, e, q as int), i as int) == ls(t, ptoks(p@, e, 0), 0),
        decreases pl - q,
    {
        let ghost cur = ptoks(p@, e, q as int);
        if q >= pl {
            proof {
                lemma_lsf_empty(t, cur, i as int);
            }
            return true;
        }
        let (tk, nx) = tok_at(p, e, q);
        let is_any = match tk {
            BTok::Any => true,
            _ => false,
        };
        if is_any {
            proof {
                lemma_lsf_any(t, cur, i as int);
                assert(cur.drop_first() =~= ptoks(p@, e, nx as int));
            }
            q = nx;
        } else {
            let (m, qe) = seg_info(p, e, q);
            if qe >= pl {
                // The last segment, anchored at the end.
                proof {
                    lemma_lsf_last(t, cur, i as int);
                }
                if m > n - i {
                    return false;
                }
                return seg_match_at(s, p, e, q, n - m);
            }
            // A middle segment: its leftmost occurrence.
            match find_seg(s, p, e, q, m, i) {
                None => {
                    proof {
                        lemma_lsf_none(t, cur, i as int);
                    }
                    return false;
                },
                Some(k) => {
                    proof {
                        lemma_lsf_leftmost(t, cur, i as int, k as int);
                        assert(seg_rest(cur).drop_first() =~= ptoks(p@, e, qe + 1));
                    }
                    i = k + m;
                    q = qe + 1;
                },
            }
        }
    }
}

/// `like_core` is PostgreSQL's LIKE on ASCII text and an ASCII pattern without a dangling escape.
pub proof fn lemma_like_core(s: Seq<u8>, p: Seq<u8>, e: Option<u8>, b: bool)
    requires
        is_ascii(s),
        is_ascii(p),
        no_dangling(ptoks(p, e, 0)),
        b == ls(byte_chars(s), ptoks(p, e, 0), 0),
    ensures
        like_mt(chars(s), like_tokens(chars(p), esc_view(e), 0), 0, 0) is Ok,
        (like_mt(chars(s), like_tokens(chars(p), esc_view(e), 0), 0, 0) == Ok::<LikeRes, SqlError>(LikeRes::Match)) == b,
{
    lemma_ascii_chars(s);
    lemma_ascii_chars(p);
    lemma_like_mt_std(byte_chars(s), ptoks(p, e, 0));
}

/// The escape byte of an escape string of at most one byte (`None` for a longer one).
fn escape_byte(eb: &[u8]) -> (r: Option<Option<u8>>)
    ensures
        r matches Some(esc) ==> chars(eb@).len() <= 1 && escape_of(chars(eb@)) == esc_view(esc),
{
    if eb.len() == 0 {
        proof {
            assert(eb@ =~= Seq::<u8>::empty());
        }
        Some(None)
    } else if eb.len() == 1 {
        proof {
            assert(eb@ =~= seq![eb@[0]]);
            lemma_chars_one(eb@[0]);
        }
        Some(Some(eb[0]))
    } else {
        None
    }
}

fn like_svals<'a>(s: SVal<'a>, p: SVal<'a>, e: SVal<'a>) -> (r: Option<SVal<'a>>)
    ensures
        r matches Some(v) ==> like_value(s@, p@, e@) == Ok::<Val, SqlError>(v@) && sval_ok(v),
{
    match (p, e) {
        (SVal::Null, _) => Some(SVal::Null),
        (_, SVal::Null) => Some(SVal::Null),
        (SVal::Text(pb), SVal::Text(eb)) => {
            let esc = match escape_byte(eb) {
                Some(x) => x,
                None => {
                    return None;
                },
            };
            match s {
                SVal::Null => Some(SVal::Null),
                SVal::Text(sb) => {
                    if !is_ascii_exec(sb) || !is_ascii_exec(pb) || !no_dangling_exec(pb, esc) {
                        return None;
                    }
                    let b = like_core(sb, pb, esc);
                    proof {
                        lemma_like_core(sb@, pb@, esc, b);
                    }
                    Some(SVal::Bool(b))
                },
                _ => None,
            }
        },
        _ => None,
    }
}

// ---------------------------------------------------------------------------------------------------------
// SUBSTRING.
// ---------------------------------------------------------------------------------------------------------

fn sub_range<'a>(b: &'a [u8], start: i64, end: Option<i128>) -> (r: &'a [u8])
    requires
        is_ascii(b@),
        end matches Some(x) ==> -0x1_0000_0000_0000_0000i128 <= x,
    ensures
        r@ == char_range(chars(b@), start as int, match end { Some(x) => Some(x as int), None => None::<int> }),
{
    let n = b.len();
    let lo: usize = if start < 1 {
        0
    } else if start as i128 - 1 > n as i128 {
        n
    } else {
        (start - 1) as usize
    };
    let hi: usize = match end {
        None => n,
        Some(x) => if x - 1 < lo as i128 {
            lo
        } else if x - 1 > n as i128 {
            n
        } else {
            (x - 1) as usize
        },
    };
    let r = slice_subrange(b, lo, hi);
    proof {
        lemma_ascii_chars(b@);
        assert(byte_chars(b@).subrange(lo as int, hi as int) =~= byte_chars(b@.subrange(lo as int, hi as int)));
        lemma_concat_byte_chars(b@.subrange(lo as int, hi as int));
    }
    r
}

fn substring_svals<'a>(f: ScalarFn, vs: &Vec<SVal<'a>>) -> (r: Option<SVal<'a>>)
    requires f is Substring2 || f is Substring3,
    ensures
        r matches Some(v) ==> apply_fn(f, svals_view(vs@)) == Ok::<Val, SqlError>(v@) && sval_ok(v),
{
    let ghost args = svals_view(vs@);
    let three = match f {
        ScalarFn::Substring3 => true,
        _ => false,
    };
    let arity: usize = if three { 3 } else { 2 };
    if vs.len() != arity {
        return None;
    }
    assert(arity as nat == substring_arity(f));
    assert(args.len() == vs@.len());
    let mut k: usize = 0;
    while k < arity
        invariant
            k <= arity,
            arity == vs@.len(),
            arity as nat == substring_arity(f),
            f is Substring2 || f is Substring3,
            args == svals_view(vs@),
            args.len() == vs@.len(),
            forall|m: int| 0 <= m < k ==> !(#[trigger] args[m] is Null),
        decreases arity - k,
    {
        let null = match vs[k] {
            SVal::Null => true,
            _ => false,
        };
        assert(args[k as int] == vs@[k as int]@);
        if null {
            assert(exists|m: int| 0 <= m < args.len() && #[trigger] args[m] is Null);
            return Some(SVal::Null);
        }
        k = k + 1;
    }
    assert(!(exists|m: int| 0 <= m < args.len() && #[trigger] args[m] is Null));
    assert(apply_fn(f, args) == substring_value(f, args));
    assert(args[0] == vs@[0]@ && args[1] == vs@[1]@);
    let (b, start) = match (vs[0], vs[1]) {
        (SVal::Text(b), SVal::Int(start)) => (b, start),
        _ => {
            return None;
        },
    };
    if !is_ascii_exec(b) {
        return None;
    }
    if three {
        assert(args[2] == vs@[2]@);
        let len = match vs[2] {
            SVal::Int(x) => x,
            _ => {
                return None;
            },
        };
        if len < 0 {
            return None;
        }
        let sum: i128 = start as i128 + len as i128;
        let end: Option<i128> = if sum > 0x7fff_ffffi128 { None } else { Some(sum) };
        assert(substring_end(start as int, len as int) == match end { Some(x) => Some(x as int), None => None::<int> });
        Some(SVal::Text(sub_range(b, start, end)))
    } else {
        Some(SVal::Text(sub_range(b, start, None)))
    }
}

// ---------------------------------------------------------------------------------------------------------
// The entry point and the precompiled LIKE pattern.
// ---------------------------------------------------------------------------------------------------------

/// `spec::fns::apply_fn(f, args)` for f = Like, Substring2 or Substring3 when it is a value and the fast path
/// applies (ASCII text, a LIKE escape of at most one byte and no dangling escape); `None` otherwise (the
/// caller falls back to the general evaluation).
pub fn text_call<'a>(f: ScalarFn, vs: &Vec<SVal<'a>>) -> (r: Option<SVal<'a>>)
    requires svals_ok(vs@),
    ensures r matches Some(v) ==> apply_fn(f, svals_view(vs@)) == Ok::<Val, SqlError>(v@) && sval_ok(v),
{
    match f {
        ScalarFn::Like => {
            if vs.len() != 3 {
                return None;
            }
            proof {
                let args = svals_view(vs@);
                assert(args[0] == vs@[0]@ && args[1] == vs@[1]@ && args[2] == vs@[2]@);
            }
            like_svals(vs[0], vs[1], vs[2])
        },
        ScalarFn::Substring2 | ScalarFn::Substring3 => substring_svals(f, vs),
        _ => None,
    }
}

/// A LIKE pattern checked once (ASCII, escape of at most one byte, no dangling escape), matched per row
/// without allocation.
pub struct LikePattern {
    pub pat: Vec<u8>,
    pub esc: Option<u8>,
}

pub open spec fn like_pattern_wf(lp: LikePattern) -> bool {
    is_ascii(lp.pat@) && no_dangling(ptoks(lp.pat@, lp.esc, 0))
}

/// PostgreSQL's LIKE truth of the text `s` against the pattern.
pub open spec fn like_truth(lp: LikePattern, s: Seq<u8>) -> bool {
    like_mt(chars(s), like_tokens(chars(lp.pat@), esc_view(lp.esc), 0), 0, 0) == Ok::<LikeRes, SqlError>(LikeRes::Match)
}

/// Checks and copies `pattern` with escape string `escape` (`None`: outside the fast path).
pub fn like_compile(pattern: &[u8], escape: &[u8]) -> (r: Option<LikePattern>)
    ensures
        r matches Some(lp) ==> like_pattern_wf(lp) && forall|s: Seq<u8>|
            #[trigger] like_value(Val::Text(s), Val::Text(pattern@), Val::Text(escape@))
                == Ok::<Val, SqlError>(Val::Bool(like_truth(lp, s))),
{
    let esc = match escape_byte(escape) {
        Some(x) => x,
        None => {
            return None;
        },
    };
    if !is_ascii_exec(pattern) || !no_dangling_exec(pattern, esc) {
        return None;
    }
    let mut pat: Vec<u8> = Vec::with_capacity(pattern.len());
    let n = pattern.len();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            n == pattern@.len(),
            pat@ == pattern@.subrange(0, i as int),
        decreases n - i,
    {
        pat.push(pattern[i]);
        i = i + 1;
    }
    assert(pat@ =~= pattern@);
    let lp = LikePattern { pat, esc };
    proof {
        lemma_ascii_chars(pattern@);
        assert forall|s: Seq<u8>|
            #[trigger] like_value(Val::Text(s), Val::Text(pattern@), Val::Text(escape@))
                == Ok::<Val, SqlError>(Val::Bool(like_truth(lp, s))) by {
            lemma_like_mt_std(chars(s), ptoks(pattern@, esc, 0));
        }
    }
    Some(lp)
}

pub open spec fn oend(e: Option<i128>) -> Option<int> {
    match e {
        Some(x) => Some(x as int),
        None => None,
    }
}

/// A substring position small enough for exact `i128` arithmetic.
pub open spec fn pos_ok(x: i128) -> bool {
    -0x1_0000_0000_0000_0000i128 <= x <= 0x1_0000_0000_0000_0000i128
}

/// `SUBSTRING` of the text `row` from character `start` to before character `end` (to the end for `None`).
pub open spec fn sub_text(row: Seq<u8>, start: i128, end: Option<i128>) -> Seq<u8> {
    char_range(chars(row), start as int, oend(end))
}

/// The first character position (0-based, clamped) of `SUBSTRING` from `start` on a text of `n` characters.
pub open spec fn sub_lo(n: int, start: int) -> int {
    if start < 1 { 0 } else if start - 1 > n { n } else { start - 1 }
}

/// The end character position (0-based, exclusive, clamped) of `SUBSTRING` ending before `end`.
pub open spec fn sub_hi(n: int, lo: int, end: Option<int>) -> int {
    match end {
        None => n,
        Some(e) => if e - 1 < lo { lo } else if e - 1 > n { n } else { e - 1 },
    }
}

/// On ASCII text `SUBSTRING` is the bytes between the clamped positions.
pub proof fn lemma_sub_ascii(row: Seq<u8>, start: int, end: Option<int>)
    requires is_ascii(row),
    ensures
        0 <= sub_lo(row.len() as int, start) <= sub_hi(row.len() as int, sub_lo(row.len() as int, start), end) <= row.len(),
        char_range(chars(row), start, end)
            == row.subrange(sub_lo(row.len() as int, start), sub_hi(row.len() as int, sub_lo(row.len() as int, start), end)),
{
    lemma_ascii_chars(row);
    let n = row.len() as int;
    let lo = sub_lo(n, start);
    let hi = sub_hi(n, lo, end);
    assert(byte_chars(row).subrange(lo, hi) =~= byte_chars(row.subrange(lo, hi)));
    lemma_concat_byte_chars(row.subrange(lo, hi));
}

pub fn sub_bounds(nr: usize, start: i128, end: Option<i128>) -> (r: (usize, usize))
    requires pos_ok(start), end matches Some(x) ==> pos_ok(x),
    ensures
        r.0 as int == sub_lo(nr as int, start as int),
        r.1 as int == sub_hi(nr as int, r.0 as int, oend(end)),
        r.0 <= r.1 <= nr,
    no_unwind
{
    let n = nr as i128;
    let p: i128 = if start < 1 { 0 } else if start - 1 > n { n } else { start - 1 };
    let q: i128 = match end {
        None => n,
        Some(x) => if x - 1 < p { p } else if x - 1 > n { n } else { x - 1 },
    };
    (p as usize, q as usize)
}

pub proof fn lemma_eval_exprs2(db: Database, row: Row, es: Seq<Expr>, v0: Val, v1: Val)
    requires
        es.len() == 2,
        eval_expr(db, row, es[0]) == Ok::<Val, SqlError>(v0),
        eval_expr(db, row, es[1]) == Ok::<Val, SqlError>(v1),
    ensures
        eval_exprs(db, row, es) == Ok::<Row, SqlError>(seq![v0, v1]),
{
    let e1 = es.drop_last();
    let e0 = e1.drop_last();
    assert(e0 =~= Seq::<Expr>::empty());
    lemma_eval_exprs_empty(db, row);
    lemma_eval_exprs_step(db, row, e1);
    lemma_eval_exprs_step(db, row, es);
    assert(Seq::<Val>::empty().push(v0).push(v1) =~= seq![v0, v1]);
}

/// The end position of `SUBSTRING` with (`three`) or without a length.
pub open spec fn sub_end(three: bool, start: int, len: int) -> Option<int> {
    if three { substring_end(start, len) } else { None }
}

#[verifier::spinoff_prover]
pub proof fn lemma_sub_eval(db: Database, row: Row, f: ScalarFn, three: bool, args: Seq<EExpr>, x: Seq<u8>, start: int, len: int)
    requires
        three ==> f is Substring3,
        !three ==> f is Substring2,
        args.len() == if three { 3int } else { 2int },
        eval_expr(db, row, view_expr(args[0])) == Ok::<Val, SqlError>(Val::Text(x)),
        eval_expr(db, row, view_expr(args[1])) == Ok::<Val, SqlError>(Val::Int(start)),
        three ==> eval_expr(db, row, view_expr(args[2])) == Ok::<Val, SqlError>(Val::Int(len)) && len >= 0,
    ensures
        eval_expr(db, row, Expr::Call { f, args: view_exprs(args) })
            == Ok::<Val, SqlError>(Val::Text(char_range(chars(x), start, sub_end(three, start, len)))),
{
    let es = view_exprs(args);
    crate::exec::ast::lemma_view_exprs_index(args);
    if three {
        let vs = seq![Val::Text(x), Val::Int(start), Val::Int(len)];
        lemma_eval_exprs3(db, row, es, Val::Text(x), Val::Int(start), Val::Int(len));
        assert(vs[0] == Val::Text(x) && vs[1] == Val::Int(start) && vs[2] == Val::Int(len));
        assert(!(exists|q: int| 0 <= q < vs.len() && #[trigger] vs[q] is Null));
        assert(crate::spec::fns::apply_fn(f, vs) == substring_value(f, vs));
    } else {
        let vs = seq![Val::Text(x), Val::Int(start)];
        lemma_eval_exprs2(db, row, es, Val::Text(x), Val::Int(start));
        assert(vs[0] == Val::Text(x) && vs[1] == Val::Int(start));
        assert(!(exists|q: int| 0 <= q < vs.len() && #[trigger] vs[q] is Null));
        assert(crate::spec::fns::apply_fn(f, vs) == substring_value(f, vs));
    }
}

/// The substring parameters are small enough for exact arithmetic.
pub open spec fn sub_par_ok(start: i128, end: Option<i128>) -> bool {
    pos_ok(start) && (end matches Some(x) ==> pos_ok(x))
}

pub proof fn lemma_eval_exprs3(db: Database, row: Row, es: Seq<Expr>, v0: Val, v1: Val, v2: Val)
    requires
        es.len() == 3,
        eval_expr(db, row, es[0]) == Ok::<Val, SqlError>(v0),
        eval_expr(db, row, es[1]) == Ok::<Val, SqlError>(v1),
        eval_expr(db, row, es[2]) == Ok::<Val, SqlError>(v2),
    ensures
        eval_exprs(db, row, es) == Ok::<Row, SqlError>(seq![v0, v1, v2]),
{
    let e2 = es.drop_last();
    let e1 = e2.drop_last();
    let e0 = e1.drop_last();
    assert(e0 =~= Seq::<Expr>::empty());
    lemma_eval_exprs_empty(db, row);
    lemma_eval_exprs_step(db, row, e1);
    lemma_eval_exprs_step(db, row, e2);
    lemma_eval_exprs_step(db, row, es);
    assert(Seq::<Val>::empty().push(v0).push(v1).push(v2) =~= seq![v0, v1, v2]);
}

} // verus!
