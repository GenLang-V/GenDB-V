//! `t LIKE p` on a text held as a byte range `b[a..e)` of a column, with tokens prepared once per pattern: PostgreSQL's
//! `MatchText` (`spec::fns::like::like_mt`) over the text's characters, without an allocation per text.
//!
//! Characters: the `spec::chars` segmentation (a byte that is not a UTF-8 continuation byte starts a character, and
//! so does the first byte). The matcher never materialises them: it walks byte positions `q`, each the start of a
//! ghost character index `i` (`q == ls(b, a, e, i)`, the starts `sts(b, a, e)` are a spec image of that rule,
//! `lemma_sts`). The next character starts at the next byte that is not a continuation byte (`next_start`), so an
//! ASCII text costs one byte test per character.
//!
//! The matcher functions mirror the spec ones (`like_mt_l`, `like_any_l`, `like_scan_l`). The scan after a `%` for
//! a literal whose first byte `c0` is not a continuation byte runs over bytes: a byte equal to `c0` is a character
//! start, and every character start passed with another byte gives `NoMatch`.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::chars::*;
use crate::spec::fns::like::*;
use crate::exec::fns::like::{ETok, view_toks, view_tok, like_end_exec};
use crate::agent::common::segments::like_of;
use crate::agent::common::find::{Prefix, prefix_ok, pre4, window_first};
use crate::agent::common::like_kmp::*;
use crate::agent::common::like_shift::like_shift;

verus! {

/// Start of character `k` of the text `b[a..e)` (`e` past the last character).
pub open spec fn cstart(a: int, e: int, asc: bool, bd: Seq<usize>, k: int) -> int {
    if asc { a + k } else if 0 <= k < bd.len() { bd[k] as int } else { e }
}

/// Number of characters of the text.
pub open spec fn nchars(a: int, e: int, asc: bool, bd: Seq<usize>) -> int {
    if asc { e - a } else { bd.len() as int }
}

/// The characters of the text as described by `asc` and `bd`.
pub open spec fn cview(b: Seq<u8>, a: int, e: int, asc: bool, bd: Seq<usize>) -> Seq<Seq<u8>> {
    Seq::new(nchars(a, e, asc, bd) as nat, |k: int| b.subrange(cstart(a, e, asc, bd, k), cstart(a, e, asc, bd, k + 1)))
}

/// The description is well formed: every character is non-empty and inside `b[a..e)`, in order.
pub open spec fn view_wf(blen: int, a: int, e: int, asc: bool, bd: Seq<usize>) -> bool {
    &&& 0 <= a <= e <= blen
    &&& nchars(a, e, asc, bd) >= 0
    &&& forall|k: int| 0 <= k < nchars(a, e, asc, bd) ==>
            a <= #[trigger] cstart(a, e, asc, bd, k) < cstart(a, e, asc, bd, k + 1) <= e
}

/// The description is the text's characters.
pub open spec fn view_ok(b: Seq<u8>, a: int, e: int, asc: bool, bd: Seq<usize>) -> bool {
    view_wf(b.len() as int, a, e, asc, bd) && cview(b, a, e, asc, bd) == chars(b.subrange(a, e))
}

/// The tokens of the pattern `pat` with the escape backslash (how `LIKE` without ESCAPE reads `pat`).
pub open spec fn toks_of(pat: Seq<u8>) -> Seq<LikeTok> {
    like_tokens(chars(pat), Some(seq![0x5Cu8]), 0)
}

/// An ASCII text: every byte is a character.
/// A continuation byte `b[q]` after at least one character: the last character grows by it.
proof fn lemma_cs_extend(b: Seq<u8>, a: int, q: int, bd: Seq<usize>)
    requires 0 <= a <= q < b.len(), view_ok(b, a, q, false, bd), bd.len() > 0, is_cont(b[q]),
    ensures view_ok(b, a, q + 1, false, bd),
{
    let pre = b.subrange(a, q);
    let cur = b.subrange(a, q + 1);
    let cs = chars(pre);
    let n = bd.len() as int;
    assert(cur.drop_last() =~= pre);
    assert(cur.last() == b[q]);
    assert(cs.len() == n);
    assert(chars(cur) == cs.drop_last().push(cs.last().push(b[q])));
    let v = cview(b, a, q + 1, false, bd);
    let old_v = cview(b, a, q, false, bd);
    assert forall|k: int| 0 <= k < n implies #[trigger] v[k] == cs.drop_last().push(cs.last().push(b[q]))[k] by {
        if k < n - 1 {
            assert(v[k] == old_v[k]);
        } else {
            assert(cs.last() == old_v[n - 1]);
            assert(old_v[n - 1] == b.subrange(bd[n - 1] as int, q));
            assert(v[k] == b.subrange(bd[n - 1] as int, q + 1));
            assert(b.subrange(bd[n - 1] as int, q + 1) =~= b.subrange(bd[n - 1] as int, q).push(b[q]));
        }
    }
    assert(v =~= chars(cur));
    assert forall|k: int| 0 <= k < nchars(a, q + 1, false, bd) implies
        a <= #[trigger] cstart(a, q + 1, false, bd, k) < cstart(a, q + 1, false, bd, k + 1) <= q + 1 by {
        assert(a <= cstart(a, q, false, bd, k) < cstart(a, q, false, bd, k + 1) <= q);
    }
}

/// Any other byte `b[q]` starts a new character.
proof fn lemma_cs_push(b: Seq<u8>, a: int, q: int, bd: Seq<usize>)
    requires 0 <= a <= q < b.len(), q <= usize::MAX, view_ok(b, a, q, false, bd), !(is_cont(b[q]) && bd.len() > 0),
    ensures view_ok(b, a, q + 1, false, bd.push(q as usize)),
{
    let pre = b.subrange(a, q);
    let cur = b.subrange(a, q + 1);
    let cs = chars(pre);
    let n = bd.len() as int;
    let bd2 = bd.push(q as usize);
    assert(cur.drop_last() =~= pre);
    assert(cur.last() == b[q]);
    assert(cs.len() == n);
    assert(chars(cur) == cs.push(seq![b[q]]));
    let v = cview(b, a, q + 1, false, bd2);
    let old_v = cview(b, a, q, false, bd);
    assert(bd2[n] as int == q);
    assert(forall|k: int| 0 <= k < n ==> bd2[k] == bd[k]);
    assert(v.len() == n + 1);
    assert forall|k: int| 0 <= k < n + 1 implies #[trigger] v[k] == cs.push(seq![b[q]])[k] by {
        if k < n - 1 {
            assert(v[k] == old_v[k]);
        } else if k == n - 1 {
            assert(v[k] == b.subrange(bd[k] as int, q));
            assert(old_v[k] == b.subrange(bd[k] as int, q));
        } else {
            assert(v[k] == b.subrange(q, q + 1));
            assert(b.subrange(q, q + 1) =~= seq![b[q]]);
        }
    }
    assert(v =~= chars(cur));
    assert forall|k: int| 0 <= k < nchars(a, q + 1, false, bd2) implies
        a <= #[trigger] cstart(a, q + 1, false, bd2, k) < cstart(a, q + 1, false, bd2, k + 1) <= q + 1 by {
        if k < n {
            assert(a <= cstart(a, q, false, bd, k) < cstart(a, q, false, bd, k + 1) <= q);
        }
    }
}

// ------------------------------------------------------------------------------------------------ the lazy view

/// The starts of the characters of `b[a..q)`: the first byte and every later byte that is not a continuation byte.
pub open spec fn sts(b: Seq<u8>, a: int, q: int) -> Seq<usize>
    decreases q - a,
{
    if q <= a {
        Seq::empty()
    } else {
        let s = sts(b, a, q - 1);
        if is_cont(b[q - 1]) && s.len() > 0 { s } else { s.push((q - 1) as usize) }
    }
}

/// The characters of `b[a..e)`, their number and the start of character `i` (`e` for `i` past the last).
pub open spec fn lv(b: Seq<u8>, a: int, e: int) -> Seq<Seq<u8>> { cview(b, a, e, false, sts(b, a, e)) }
pub open spec fn nl(b: Seq<u8>, a: int, e: int) -> int { sts(b, a, e).len() as int }
pub open spec fn ls(b: Seq<u8>, a: int, e: int, i: int) -> int { cstart(a, e, false, sts(b, a, e), i) }

/// Every byte of `b[s..t)` is a continuation byte.
pub open spec fn conts(b: Seq<u8>, s: int, t: int) -> bool {
    forall|x: int| s <= x < t ==> #[trigger] is_cont(b[x])
}

/// The rule of the starts `bd` of `b[a..q)`: the first character starts at `a`, every later one at a byte that is not
/// a continuation byte, in order, and the other bytes of a character are continuation bytes.
pub open spec fn starts_ok(b: Seq<u8>, a: int, q: int, bd: Seq<usize>) -> bool {
    &&& (bd.len() == 0) == (q == a)
    &&& bd.len() > 0 ==> bd[0] as int == a
    &&& forall|k: int| 0 <= k < bd.len() ==> a <= #[trigger] bd[k] < cstart(a, q, false, bd, k + 1) <= q
    &&& forall|k: int| 1 <= k < bd.len() ==> !is_cont(b[#[trigger] bd[k] as int])
    &&& forall|k: int| 0 <= k < bd.len() ==> conts(b, #[trigger] bd[k] + 1, cstart(a, q, false, bd, k + 1))
}

/// The lazy view of `b[a..e)` is its characters, with the starts' rule (opaque: its facts come from the lemmas below).
#[verifier::opaque]
pub open spec fn lazy_ok(b: Seq<u8>, a: int, e: int) -> bool {
    view_ok(b, a, e, false, sts(b, a, e)) && starts_ok(b, a, e, sts(b, a, e))
}

proof fn lemma_sts_view(b: Seq<u8>, a: int, q: int)
    requires 0 <= a <= q <= b.len(), q <= usize::MAX,
    ensures view_ok(b, a, q, false, sts(b, a, q)),
    decreases q - a,
{
    let bd = sts(b, a, q);
    if q == a {
        assert(bd =~= Seq::<usize>::empty());
        assert(b.subrange(a, a) =~= Seq::<u8>::empty());
        assert(cview(b, a, a, false, bd) =~= Seq::<Seq<u8>>::empty());
    } else {
        lemma_sts_view(b, a, q - 1);
        let s = sts(b, a, q - 1);
        if is_cont(b[q - 1]) && s.len() > 0 {
            lemma_cs_extend(b, a, q - 1, s);
        } else {
            lemma_cs_push(b, a, q - 1, s);
        }
    }
}

#[verifier::rlimit(200)]
proof fn lemma_sts_rule(b: Seq<u8>, a: int, q: int)
    requires 0 <= a <= q <= b.len(), q <= usize::MAX,
    ensures starts_ok(b, a, q, sts(b, a, q)),
    decreases q - a,
{
    let bd = sts(b, a, q);
    if q == a {
        assert(bd =~= Seq::<usize>::empty());
    } else {
        lemma_sts_rule(b, a, q - 1);
        let s = sts(b, a, q - 1);
        let n = s.len() as int;
        if is_cont(b[q - 1]) && s.len() > 0 {
            assert(bd == s);
            assert forall|k: int| 0 <= k < bd.len() implies a <= #[trigger] bd[k] < cstart(a, q, false, bd, k + 1) <= q by {
                assert(a <= s[k] < cstart(a, q - 1, false, s, k + 1) <= q - 1);
            }
            assert forall|k: int| 0 <= k < bd.len() implies conts(b, #[trigger] bd[k] + 1, cstart(a, q, false, bd, k + 1)) by {
                assert(conts(b, s[k] + 1, cstart(a, q - 1, false, s, k + 1)));
                if k == n - 1 {
                    assert forall|x: int| bd[k] + 1 <= x < q implies #[trigger] is_cont(b[x]) by {
                        if x < q - 1 { assert(is_cont(b[x])); }
                    }
                }
            }
        } else {
            assert(bd == s.push((q - 1) as usize));
            assert forall|k: int| 0 <= k < bd.len() implies a <= #[trigger] bd[k] < cstart(a, q, false, bd, k + 1) <= q by {
                if k < n {
                    assert(bd[k] == s[k]);
                    assert(a <= s[k] < cstart(a, q - 1, false, s, k + 1) <= q - 1);
                }
            }
            assert forall|k: int| 1 <= k < bd.len() implies !is_cont(b[#[trigger] bd[k] as int]) by {
                if k < n { assert(bd[k] == s[k]); }
            }
            assert forall|k: int| 0 <= k < bd.len() implies conts(b, #[trigger] bd[k] + 1, cstart(a, q, false, bd, k + 1)) by {
                if k < n {
                    assert(bd[k] == s[k]);
                    assert(conts(b, s[k] + 1, cstart(a, q - 1, false, s, k + 1)));
                    if k == n - 1 {
                        assert(cstart(a, q, false, bd, k + 1) == q - 1);
                    } else {
                        assert(cstart(a, q, false, bd, k + 1) == cstart(a, q - 1, false, s, k + 1));
                    }
                }
            }
            if n == 0 {
                assert(q - 1 == a);
            } else {
                assert(bd[0] == s[0]);
            }
        }
    }
}

/// Every text has its lazy view; it starts at `a` and is the text's characters.
pub proof fn lemma_sts(b: Seq<u8>, a: int, e: int)
    requires 0 <= a <= e <= b.len(), e <= usize::MAX,
    ensures lazy_ok(b, a, e), ls(b, a, e, 0) == a, lv(b, a, e) == chars(b.subrange(a, e)),
{
    lemma_sts_view(b, a, e);
    lemma_sts_rule(b, a, e);
    reveal(lazy_ok);
}

/// A start is the end exactly past the last character; starts increase.
pub proof fn lemma_ls_end(b: Seq<u8>, a: int, e: int, i: int)
    requires lazy_ok(b, a, e), 0 <= i <= nl(b, a, e),
    ensures
        (ls(b, a, e, i) < e) == (i < nl(b, a, e)), ls(b, a, e, i) <= e, a <= ls(b, a, e, i), e <= b.len(),
        i < nl(b, a, e) ==> ls(b, a, e, i) < ls(b, a, e, i + 1),
{
    reveal(lazy_ok);
    let bd = sts(b, a, e);
    if i < nl(b, a, e) {
        assert(a <= bd[i] < cstart(a, e, false, bd, i + 1) <= e);
    }
}

/// Starts increase.
proof fn lemma_ls_mono(b: Seq<u8>, a: int, e: int, i: int, i2: int)
    requires lazy_ok(b, a, e), 0 <= i <= i2 <= nl(b, a, e),
    ensures ls(b, a, e, i) <= ls(b, a, e, i2), i < i2 ==> ls(b, a, e, i) < ls(b, a, e, i2),
    decreases i2 - i,
{
    if i < i2 {
        lemma_ls_end(b, a, e, i2 - 1);
        lemma_ls_mono(b, a, e, i, i2 - 1);
    }
}

/// Inside character `i` only continuation bytes follow its first; the next start (before the end) is not one.
pub proof fn lemma_ls_next(b: Seq<u8>, a: int, e: int, i: int)
    requires lazy_ok(b, a, e), 0 <= i < nl(b, a, e),
    ensures
        conts(b, ls(b, a, e, i) + 1, ls(b, a, e, i + 1)),
        ls(b, a, e, i + 1) < e ==> !is_cont(b[ls(b, a, e, i + 1)]),
{
    reveal(lazy_ok);
    let bd = sts(b, a, e);
    assert(conts(b, bd[i] + 1, cstart(a, e, false, bd, i + 1)));
    assert(a <= bd[i] < cstart(a, e, false, bd, i + 1) <= e);
    if i + 1 < bd.len() {
        assert(!is_cont(b[bd[i + 1] as int]));
    }
}

/// The start of the character after the one at `q` (character `i`): the next byte that is not a continuation byte.
pub fn next_start(b: &[u8], a: usize, e: usize, q: usize, Ghost(i): Ghost<int>) -> (t: usize)
    requires lazy_ok(b@, a as int, e as int), 0 <= i < nl(b@, a as int, e as int), q as int == ls(b@, a as int, e as int, i),
    ensures t as int == ls(b@, a as int, e as int, i + 1), q < t <= e,
{
    let ghost t1 = ls(b@, a as int, e as int, i + 1);
    proof {
        lemma_ls_end(b@, a as int, e as int, i);
        lemma_ls_end(b@, a as int, e as int, i + 1);
        lemma_ls_next(b@, a as int, e as int, i);
    }
    let mut t = q + 1;
    while t < e && 0x80u8 <= b[t] && b[t] < 0xC0u8
        invariant q < t <= t1, t1 <= e, e <= b@.len(), conts(b@, q + 1, t1), t1 < e ==> !is_cont(b@[t1]),
        decreases e - t,
    {
        t = t + 1;
    }
    proof {
        if t < t1 {
            assert(is_cont(b@[t as int]));
        }
    }
    t
}

/// Whether `b[s..t)` is the character `c`.
pub fn bytes_is(b: &[u8], s: usize, t: usize, c: &Vec<u8>) -> (r: bool)
    requires s <= t <= b@.len(),
    ensures r == (b@.subrange(s as int, t as int) == c@),
{
    if t - s != c.len() {
        return false;
    }
    let mut k: usize = 0;
    while k < c.len()
        invariant t - s == c@.len(), s <= t <= b@.len(), k <= c@.len(),
            forall|q: int| 0 <= q < k ==> b@[s + q] == c@[q],
        decreases c@.len() - k,
    {
        if b[s + k] != c[k] {
            proof { assert(b@.subrange(s as int, t as int)[k as int] != c@[k as int]); }
            return false;
        }
        k = k + 1;
    }
    proof { assert(b@.subrange(s as int, t as int) =~= c@); }
    true
}

/// Character `i` of the lazy view is the bytes between its start and the next.
pub proof fn lemma_lv_at(b: Seq<u8>, a: int, e: int, i: int)
    requires lazy_ok(b, a, e), 0 <= i < nl(b, a, e),
    ensures
        lv(b, a, e)[i] == b.subrange(ls(b, a, e, i), ls(b, a, e, i + 1)), lv(b, a, e).len() == nl(b, a, e),
        lv(b, a, e)[i][0] == b[ls(b, a, e, i)],
{
    lemma_ls_end(b, a, e, i);
    lemma_ls_end(b, a, e, i + 1);
}

/// A one-byte literal `c` against character `i` (at `q`): the byte matches and no continuation byte follows.
pub proof fn lemma_one_byte(b: Seq<u8>, a: int, e: int, i: int, c: Seq<u8>, ok: bool)
    requires
        lazy_ok(b, a, e), 0 <= i < nl(b, a, e), c.len() == 1,
        ok == (b[ls(b, a, e, i)] == c[0] && (ls(b, a, e, i) + 1 == e || !is_cont(b[ls(b, a, e, i) + 1]))),
    ensures
        ok == (lv(b, a, e)[i] == c),
        ok ==> ls(b, a, e, i + 1) == ls(b, a, e, i) + 1,
{
    let q = ls(b, a, e, i);
    let t = ls(b, a, e, i + 1);
    lemma_lv_at(b, a, e, i);
    lemma_ls_next(b, a, e, i);
    lemma_ls_end(b, a, e, i);
    lemma_ls_end(b, a, e, i + 1);
    let v = lv(b, a, e)[i];
    if q + 1 < t {
        assert(is_cont(b[q + 1]));
        assert(v.len() >= 2);
    }
    if ok {
        assert(t == q + 1);
        assert(v =~= c);
    } else if b[q] != c[0] {
        assert(v[0] != c[0]);
    } else {
        assert(q + 1 < e && is_cont(b[q + 1]));
        if t == q + 1 { assert(!is_cont(b[t])); }
        assert(v.len() != c.len());
    }
}

/// Bytes `[q, q2)` hold no `c0` (the first byte of the literal `p[j]`, not a continuation byte): every character
/// starting there gives `NoMatch`, and the scan moves to the first character starting at or after `q2`.
proof fn lemma_skip(b: Seq<u8>, a: int, e: int, pv: Seq<LikeTok>, j: int, c0: u8, q: int, q2: int, k: int) -> (k2: int)
    requires
        lazy_ok(b, a, e), 0 <= k <= nl(b, a, e), q <= ls(b, a, e, k), conts(b, q, ls(b, a, e, k)), q <= q2 <= e,
        forall|x: int| q <= x < q2 ==> #[trigger] b[x] != c0,
        0 <= j < pv.len(), pv[j] is Lit, pv[j]->Lit_0.len() > 0, pv[j]->Lit_0[0] == c0,
    ensures
        k <= k2 <= nl(b, a, e), q2 <= ls(b, a, e, k2), ls(b, a, e, k2) <= e, conts(b, q2, ls(b, a, e, k2)),
        like_scan(lv(b, a, e), pv, k2, j) == like_scan(lv(b, a, e), pv, k, j),
    decreases q2 - q,
{
    if q == q2 {
        lemma_ls_end(b, a, e, k);
        k
    } else {
        lemma_ls_end(b, a, e, k);
        let tv = lv(b, a, e);
        if q == ls(b, a, e, k) {
            lemma_lv_at(b, a, e, k);
            assert(tv[k][0] == b[q]);
            assert(tv[k] != pv[j]->Lit_0);
            assert(like_mt(tv, pv, k, j) == Ok::<LikeRes, SqlError>(LikeRes::NoMatch));
            lemma_ls_next(b, a, e, k);
            lemma_ls_end(b, a, e, k + 1);
            lemma_skip(b, a, e, pv, j, c0, q + 1, q2, k + 1)
        } else {
            lemma_skip(b, a, e, pv, j, c0, q + 1, q2, k)
        }
    }
}

/// `like_mt(t, p, i0, j0)` over the lazy view, character `i0` starting at byte `q0`.
pub fn like_mt_l(b: &[u8], a: usize, e: usize, p: &Vec<ETok>, kp: &Kmp, q0: usize, j0: usize, Ghost(i0): Ghost<int>)
    -> (r: Result<LikeRes, SqlError>)
    requires
        lazy_ok(b@, a as int, e as int), 0 <= i0 <= nl(b@, a as int, e as int), q0 as int == ls(b@, a as int, e as int, i0),
        j0 <= p@.len(), kmp_ok(view_toks(p@), *kp),
    ensures r == like_mt(lv(b@, a as int, e as int), view_toks(p@), i0, j0 as int),
    decreases p@.len() - j0, 0int, nl(b@, a as int, e as int) - i0,
{
    let ghost tv = lv(b@, a as int, e as int);
    let ghost pv = view_toks(p@);
    let mut q = q0;
    let mut j = j0;
    let ghost mut i = i0;
    loop
        invariant
            lazy_ok(b@, a as int, e as int), 0 <= i0 <= i <= nl(b@, a as int, e as int), q as int == ls(b@, a as int, e as int, i),
            j0 <= j <= p@.len(), tv == lv(b@, a as int, e as int), pv == view_toks(p@), tv.len() == nl(b@, a as int, e as int),
            like_mt(tv, pv, i, j as int) == like_mt(tv, pv, i0, j0 as int),
            kmp_ok(pv, *kp),
        decreases p@.len() - j,
    {
        proof { lemma_ls_end(b@, a as int, e as int, i); }
        if q < e && j < p.len() {
            assert(pv[j as int] == view_tok(p@[j as int]));
            match &p[j] {
                ETok::Dangling => {
                    return Err(SqlError::InvalidEscapeSequence);
                },
                ETok::Lit(c) => {
                    if c.len() == 1 {
                        // a one-byte character: the byte, and no continuation byte after it
                        let ok = b[q] == c[0] && (q + 1 == e || !(0x80u8 <= b[q + 1] && b[q + 1] < 0xC0u8));
                        proof { lemma_one_byte(b@, a as int, e as int, i, c@, ok); }
                        if ok {
                            q = q + 1;
                            j = j + 1;
                            proof { i = i + 1; }
                        } else {
                            return Ok(LikeRes::NoMatch);
                        }
                    } else {
                        let t = next_start(b, a, e, q, Ghost(i));
                        proof { lemma_lv_at(b@, a as int, e as int, i); }
                        if bytes_is(b, q, t, c) {
                            q = t;
                            j = j + 1;
                            proof { i = i + 1; }
                        } else {
                            return Ok(LikeRes::NoMatch);
                        }
                    }
                },
                ETok::One => {
                    q = next_start(b, a, e, q, Ghost(i));
                    j = j + 1;
                    proof { i = i + 1; }
                },
                ETok::Any => {
                    return like_any_l(b, a, e, p, kp, q, j + 1, Ghost(i));
                },
            }
        } else if q < e {
            return Ok(LikeRes::NoMatch);
        } else {
            return like_end_exec(p, j);
        }
    }
}

/// `like_any(t, p, i0, j0)` over the lazy view.
pub fn like_any_l(b: &[u8], a: usize, e: usize, p: &Vec<ETok>, kp: &Kmp, q0: usize, j0: usize, Ghost(i0): Ghost<int>)
    -> (r: Result<LikeRes, SqlError>)
    requires
        lazy_ok(b@, a as int, e as int), 0 <= i0 <= nl(b@, a as int, e as int), q0 as int == ls(b@, a as int, e as int, i0),
        j0 <= p@.len(), kmp_ok(view_toks(p@), *kp),
    ensures r == like_any(lv(b@, a as int, e as int), view_toks(p@), i0, j0 as int),
    decreases p@.len() - j0, 3int, nl(b@, a as int, e as int) - i0,
{
    let ghost tv = lv(b@, a as int, e as int);
    let ghost pv = view_toks(p@);
    let mut q = q0;
    let mut j = j0;
    let ghost mut i = i0;
    loop
        invariant
            lazy_ok(b@, a as int, e as int), 0 <= i0 <= i <= nl(b@, a as int, e as int), q as int == ls(b@, a as int, e as int, i),
            j0 <= j <= p@.len(), tv == lv(b@, a as int, e as int), pv == view_toks(p@), tv.len() == nl(b@, a as int, e as int),
            like_any(tv, pv, i, j as int) == like_any(tv, pv, i0, j0 as int),
            kmp_ok(pv, *kp),
        decreases p@.len() - j,
    {
        proof { lemma_ls_end(b@, a as int, e as int, i); }
        if j < p.len() {
            assert(pv[j as int] == view_tok(p@[j as int]));
            match &p[j] {
                ETok::Any => {
                    j = j + 1;
                },
                ETok::One => {
                    if q < e {
                        q = next_start(b, a, e, q, Ghost(i));
                        j = j + 1;
                        proof { i = i + 1; }
                    } else {
                        return Ok(LikeRes::Abort);
                    }
                },
                ETok::Dangling => {
                    return Err(SqlError::InvalidEscapeSequence);
                },
                ETok::Lit(_) => {
                    return like_scan_l(b, a, e, p, kp, q, j, Ghost(i));
                },
            }
        } else {
            return Ok(LikeRes::Match);
        }
    }
}

/// `like_scan(t, p, k0, j)` over the lazy view: characters whose first byte is not the first byte of the literal
/// `p[j]` give `NoMatch` and are skipped (byte by byte when that byte is not a continuation byte).
pub fn like_scan_l(b: &[u8], a: usize, e: usize, p: &Vec<ETok>, kp: &Kmp, q0: usize, j: usize, Ghost(k0): Ghost<int>)
    -> (r: Result<LikeRes, SqlError>)
    requires
        lazy_ok(b@, a as int, e as int), 0 <= k0 <= nl(b@, a as int, e as int), q0 as int == ls(b@, a as int, e as int, k0),
        j <= p@.len(), kmp_ok(view_toks(p@), *kp),
    ensures r == like_scan(lv(b@, a as int, e as int), view_toks(p@), k0, j as int),
    decreases p@.len() - j, 2int, nl(b@, a as int, e as int) - k0,
{
    let ghost tv = lv(b@, a as int, e as int);
    let ghost pv = view_toks(p@);
    let ghost n = nl(b@, a as int, e as int);
    // the first byte of the literal at `j`, when there is one
    let mut has0 = false;
    let mut c0: u8 = 0;
    if j < p.len() {
        assert(pv[j as int] == view_tok(p@[j as int]));
        match &p[j] {
            ETok::Lit(c) => {
                if c.len() > 0 {
                    has0 = true;
                    c0 = c[0];
                }
            },
            _ => {},
        }
    }
    let mut q = q0;
    let ghost mut k = k0;
    proof { lemma_ls_end(b@, a as int, e as int, k0); assert(e <= b@.len()); }
    if has0 && !(0x80u8 <= c0 && c0 < 0xC0u8) {
        // by windows of 64 bytes (`find::window_first`), then byte by byte: `q` lies in the continuation bytes
        // before the start of character `k`, or at it
        let pf = Prefix { c0, c1: 0u8, c2: 0u8, c3: 0u8, k1: 0u8, k2: 0u8, k3: 0u8 };
        let ghost l1 = seq![c0];
        let blen = b.len();
        // a literal run of two or more characters with its whole shift table: KMP from each hit (`like_run_l`)
        let use_kmp = kp.runs[j] >= 2 && kp.shs[j].len() > 0 && kp.shs[j].len() - 1 == kp.runs[j];
        while q < e
            invariant
                lazy_ok(b@, a as int, e as int), 0 <= k0 <= k <= n, n == nl(b@, a as int, e as int),
                kmp_ok(pv, *kp), use_kmp ==> kp.runs@[j as int] >= 1 && kp.shs@[j as int]@.len() == kp.runs@[j as int] + 1,
                q0 <= q <= ls(b@, a as int, e as int, k), ls(b@, a as int, e as int, k) <= e, e <= b@.len(), blen == b@.len(),
                conts(b@, q as int, ls(b@, a as int, e as int, k)),
                j < p@.len(), tv == lv(b@, a as int, e as int), pv == view_toks(p@), tv.len() == n,
                pv[j as int] is Lit && pv[j as int]->Lit_0.len() > 0 && pv[j as int]->Lit_0[0] == c0, !is_cont(c0),
                prefix_ok(pf, l1), l1 == seq![c0],
                like_scan(tv, pv, k, j as int) == like_scan(tv, pv, k0, j as int),
            decreases e - q,
        {
            if blen - q >= 67 {
                let w = window_first(b, q, &pf, Ghost(l1));
                let q2 = if w < e - q { q + w } else { e };
                proof {
                    assert forall|x: int| q <= x < q2 implies #[trigger] b@[x] != c0 by {
                        assert(!pre4(b@, x, l1));
                        if b@[x] == c0 { assert(pre4(b@, x, l1)); }
                    }
                    k = lemma_skip(b@, a as int, e as int, pv, j as int, c0, q as int, q2 as int, k);
                }
                q = q2;
            }
            if q < e {
                proof { lemma_ls_end(b@, a as int, e as int, k); }
                if b[q] == c0 {
                    proof {
                        if (q as int) < ls(b@, a as int, e as int, k) { assert(is_cont(b@[q as int])); }
                    }
                    if use_kmp {
                        let ghost k1 = k;
                        let (done, r, q2, gk) = like_run_l(b, a, e, p, kp, q, j, Ghost(k));
                        if done {
                            return r;
                        }
                        q = q2;
                        proof {
                            k = gk@;
                            lemma_ls_end(b@, a as int, e as int, k);
                            lemma_ls_mono(b@, a as int, e as int, k1, k);
                        }
                    } else {
                        let r = like_mt_l(b, a, e, p, kp, q, j, Ghost(k));
                        match r {
                            Ok(LikeRes::NoMatch) => {
                                q = next_start(b, a, e, q, Ghost(k));
                                proof {
                                    k = k + 1;
                                    lemma_ls_end(b@, a as int, e as int, k);
                                }
                            },
                            _ => {
                                return r;
                            },
                        }
                    }
                } else {
                    proof {
                        assert forall|x: int| q <= x < q + 1 implies #[trigger] b@[x] != c0 by {}
                        k = lemma_skip(b@, a as int, e as int, pv, j as int, c0, q as int, q + 1, k);
                    }
                    q = q + 1;
                }
            }
        }
        proof {
            if k < n { lemma_ls_end(b@, a as int, e as int, k); }
        }
    } else {
        while q < e
            invariant
                lazy_ok(b@, a as int, e as int), 0 <= k0 <= k <= n, n == nl(b@, a as int, e as int),
                q as int == ls(b@, a as int, e as int, k), e <= b@.len(), kmp_ok(pv, *kp),
                j <= p@.len(), tv == lv(b@, a as int, e as int), pv == view_toks(p@), tv.len() == n,
                has0 ==> j < p@.len() && pv[j as int] is Lit && pv[j as int]->Lit_0.len() > 0 && pv[j as int]->Lit_0[0] == c0,
                like_scan(tv, pv, k, j as int) == like_scan(tv, pv, k0, j as int),
            decreases e - q,
        {
            proof { lemma_ls_end(b@, a as int, e as int, k); lemma_lv_at(b@, a as int, e as int, k); }
            let t = next_start(b, a, e, q, Ghost(k));
            if has0 && b[q] != c0 {
                proof {
                    assert(tv[k][0] == b@[q as int]);
                    assert(tv[k] != pv[j as int]->Lit_0);
                    assert(like_mt(tv, pv, k, j as int) == Ok::<LikeRes, SqlError>(LikeRes::NoMatch));
                }
            } else {
                let r = like_mt_l(b, a, e, p, kp, q, j, Ghost(k));
                match r {
                    Ok(LikeRes::NoMatch) => {},
                    _ => {
                        return r;
                    },
                }
            }
            q = t;
            proof { k = k + 1; }
        }
        proof { lemma_ls_end(b@, a as int, e as int, k); }
    }
    Ok(LikeRes::Abort)
}

/// The scan for the literal run of `r >= 1` tokens at `j` (its shift table complete) from character `k0` (at `q0`,
/// before the end), by KMP over characters: `h` characters from `k` agree with the run; a mismatch (or a whole run
/// whose rest gives `NoMatch`) moves `k` by the table's shift and keeps `h - shift` characters, so each character
/// is compared a bounded number of times. `(true, res, ..)`: `res` is the scan's result; `(false, _, q, k)`: the
/// agreeing characters fell to none at character `k > k0` (at `q`), and the scan from there is the scan from `k0`.
fn like_run_l(b: &[u8], a: usize, e: usize, p: &Vec<ETok>, kp: &Kmp, q0: usize, j: usize, Ghost(k0): Ghost<int>)
    -> (res: (bool, Result<LikeRes, SqlError>, usize, Ghost<int>))
    requires
        lazy_ok(b@, a as int, e as int), 0 <= k0 < nl(b@, a as int, e as int), q0 as int == ls(b@, a as int, e as int, k0),
        j < p@.len(), kmp_ok(view_toks(p@), *kp), kp.runs@[j as int] >= 1,
        kp.shs@[j as int]@.len() == kp.runs@[j as int] + 1,
    ensures
        res.0 ==> res.1 == like_scan(lv(b@, a as int, e as int), view_toks(p@), k0, j as int),
        !res.0 ==> k0 < res.3@ <= nl(b@, a as int, e as int) && res.2 as int == ls(b@, a as int, e as int, res.3@)
            && like_scan(lv(b@, a as int, e as int), view_toks(p@), res.3@, j as int)
                == like_scan(lv(b@, a as int, e as int), view_toks(p@), k0, j as int),
    decreases p@.len() - j, 1int, 0int,
{
    let ghost tv = lv(b@, a as int, e as int);
    let ghost pv = view_toks(p@);
    let ghost n = nl(b@, a as int, e as int);
    let r = kp.runs[j];
    let sh = &kp.shs[j];
    // every character of the run one byte: compare bytes
    let rb = &kp.rbs[j];
    let one = rb.len() == r;
    proof {
        assert(lit_run(pv, j as int, kp.runs@[j as int] as int));
        assert(cshifts_ok(run_view(pv, j as int, r as int), sh@));
        assert(run_bytes_ok(pv, j as int, r as int, rb@));
        lemma_lv_at(b@, a as int, e as int, k0);
    }
    let ghost rv = run_view(pv, j as int, r as int);
    assert(pv.len() == p@.len());
    let pn = p.len();
    let mut q = q0;
    let mut h: usize = 0;
    let ghost mut k = k0;
    loop
        invariant
            lazy_ok(b@, a as int, e as int), 0 <= k0 <= k, k + h <= n, n == nl(b@, a as int, e as int), h < r,
            q as int == ls(b@, a as int, e as int, k + h),
            tv == lv(b@, a as int, e as int), pv == view_toks(p@), tv.len() == n, rv == run_view(pv, j as int, r as int),
            lit_run(pv, j as int, r as int), cshifts_ok(rv, sh@), sh@.len() == r + 1, j < p@.len(), pv.len() == p@.len(), pn == p@.len(),
            kmp_ok(pv, *kp), r == kp.runs@[j as int],
            one ==> rb@.len() == r && forall|m: int| 0 <= m < r ==> #[trigger] rv[m] == seq![rb@[m]],
            run_at(tv, rv, k, h as int),
            h == 0 ==> k == k0,
            like_scan(tv, pv, k, j as int) == like_scan(tv, pv, k0, j as int),
        decreases 2 * n - 2 * k - h,
    {
        proof { lemma_ls_end(b@, a as int, e as int, k + h); }
        if q >= e {
            proof {
                lemma_run_short(tv, pv, k, j as int, r as int, h as int);
            }
            return (true, Ok(LikeRes::Abort), q, Ghost(k));
        }
        let ghost i = k + h;
        assert(pv[j + h] is Lit);
        assert(pv[j + h] == view_tok(p@[j + h]));
        assert(rv[h as int] == pv[j + h]->Lit_0);
        let (ok, t) = if one {
            let c = rb[h];
            let ok = b[q] == c && (q + 1 == e || !(0x80u8 <= b[q + 1] && b[q + 1] < 0xC0u8));
            proof {
                let cs = seq![c];
                assert(rv[h as int] == cs);
                lemma_one_byte(b@, a as int, e as int, i, cs, ok);
            }
            (ok, q + 1)
        } else {
          match &p[j + h] {
            ETok::Lit(c) => {
                if c.len() == 1 {
                    let ok = b[q] == c[0] && (q + 1 == e || !(0x80u8 <= b[q + 1] && b[q + 1] < 0xC0u8));
                    proof { lemma_one_byte(b@, a as int, e as int, i, c@, ok); }
                    (ok, q + 1)
                } else {
                    let t = next_start(b, a, e, q, Ghost(i));
                    proof { lemma_lv_at(b@, a as int, e as int, i); }
                    (bytes_is(b, q, t, c), t)
                }
            },
            _ => {
                proof { assert(false); }
                (false, q)
            },
          }
        };
        if ok {
            proof {
                assert(tv[k + h] == rv[h as int]);
                assert forall|m: int| 0 <= m < h + 1 implies tv[k + m] == #[trigger] rv[m] by {
                    if m < h { assert(tv[k + m] == rv[m]); }
                }
            }
            q = t;
            h = h + 1;
            if h == r {
                proof { lemma_run_rest(tv, pv, k, j as int, r as int); }
                let res = like_mt_l(b, a, e, p, kp, q, j + r, Ghost(k + r));
                match res {
                    Ok(LikeRes::NoMatch) => {},
                    _ => {
                        return (true, res, q, Ghost(k));
                    },
                }
                let s = sh[r];
                assert(sh@[r as int] == s);
                proof {
                    lemma_kmp_shift(tv, pv, k, j as int, r as int, r as int, s as int);
                    lemma_scan_skip(tv, pv, k, k + s, j as int);
                    k = k + s;
                }
                h = r - s;
                if h == 0 {
                    return (false, Ok(LikeRes::NoMatch), q, Ghost(k));
                }
            }
        } else {
            proof { lemma_run_miss(tv, pv, k, j as int, r as int, h as int); }
            if h == 0 {
                let t2 = next_start(b, a, e, q, Ghost(k));
                proof { lemma_scan_skip(tv, pv, k, k + 1, j as int); }
                return (false, Ok(LikeRes::NoMatch), t2, Ghost(k + 1));
            }
            let s = sh[h];
            assert(sh@[h as int] == s);
            proof {
                lemma_kmp_shift(tv, pv, k, j as int, r as int, h as int, s as int);
                lemma_scan_skip(tv, pv, k, k + s, j as int);
                k = k + s;
            }
            h = h - s;
            if h == 0 {
                return (false, Ok(LikeRes::NoMatch), q, Ghost(k));
            }
        }
    }
}

/// `b[a..e) LIKE pat` (escape backslash), the tokens `p` of `pat` prepared: `Ok(true/false)`, or the `LIKE`'s error.
pub fn like_text(b: &[u8], a: usize, e: usize, p: &Vec<ETok>, kp: &Kmp, Ghost(pat): Ghost<Seq<u8>>) -> (r: Result<bool, SqlError>)
    requires a <= e <= b@.len(), view_toks(p@) == toks_of(pat), kmp_ok(view_toks(p@), *kp),
    ensures
        like_of(b@.subrange(a as int, e as int), pat) == match r {
            Ok(m) => Ok::<Val, SqlError>(Val::Bool(m)),
            Err(x) => Err::<Val, SqlError>(x),
        },
{
    let ghost es = seq![0x5Cu8];
    proof {
        assert(es.drop_last() =~= Seq::<u8>::empty());
        assert(chars(es.drop_last()) == Seq::<Seq<u8>>::empty());
        assert(!is_cont(es.last()));
        assert(chars(es) =~= seq![seq![0x5Cu8]]);
        assert(escape_of(chars(es)) == Some(seq![0x5Cu8]));
        lemma_sts(b@, a as int, e as int);
    }
    match &kp.sa {
        Some(sh) => { return Ok(like_shift(b, a, e, p, sh, Ghost(pat))); },
        None => {},
    }
    let r = like_mt_l(b, a, e, p, kp, a, 0, Ghost(0int));
    match r {
        Ok(LikeRes::Match) => Ok(true),
        Ok(_) => Ok(false),
        Err(x) => Err(x),
    }
}

} // verus!
