//! Standard matching of byte texts against token codes (`like_dp`'s codes: a byte literal, `CODE_ONE`, `CODE_ANY`)
//! by greedy segment search, for patterns too long for the bit-parallel matcher. The pattern is
//! `S0 % S1 % ... % Sk` with segments `Si` of literals and `_`: `S0` must match at the start, `Sk` (when the pattern
//! does not end in `%`) at the end, and each middle segment at its leftmost place after the previous one. Leftmost
//! is enough because what follows a segment starts with `%`, and a `%`-led rest that matches from a text position
//! also matches from every earlier one (`lemma_any_mono`). Cost: the text length times the segment length at worst,
//! about the text length on ordinary texts, against the text length times the pattern length of the DP.
use vstd::prelude::*;
use crate::spec::fns::like::*;
use crate::agent::common::like_dp::{tok_of, toks_of, achars, accepts, CODE_ANY, CODE_ONE};
use crate::agent::common::swar::{lacks8, lacks_pair8, lacks32, lacks_pair32, rep_byte, rep8};

verus! {

/// Token `codes[j + x]` accepts byte `b[i + x]`.
pub open spec fn acc_at(b: Seq<u8>, codes: Seq<u16>, i: int, j: int, x: int) -> bool {
    accepts(codes[j + x], b[i + x])
}

/// Tokens `codes[j..q)` accept bytes `b[i..i + q - j)` one by one.
pub open spec fn seg_ok(b: Seq<u8>, codes: Seq<u16>, i: int, j: int, q: int) -> bool {
    forall|x: int| 0 <= x < q - j ==> #[trigger] acc_at(b, codes, i, j, x)
}

/// Some text position in `[i, n]` matches tokens `p[j..]`.
pub open spec fn ex(t: Seq<Seq<u8>>, p: Seq<LikeTok>, i: int, j: int) -> bool {
    exists|k: int| i <= k <= t.len() && #[trigger] like_std(t, p, k, j)
}

/// A token code with its one-byte literal (as `like_dp::lemma_seq1`).
proof fn lemma_lit(a: u8, c: u16)
    requires c < 256,
    ensures (seq![a] == seq![c as u8]) == (a == c as u8),
{
    if seq![a] == seq![c as u8] {
        assert(seq![a][0] == a);
        assert(seq![c as u8][0] == c as u8);
    }
}

/// Tokens without `%` match exactly their own number of characters, one by one.
pub proof fn lemma_seg(b: Seq<u8>, codes: Seq<u16>, i: int, j: int, q: int)
    requires
        0 <= i <= b.len(), 0 <= j <= q <= codes.len(),
        forall|y: int| j <= y < q ==> #[trigger] codes[y] != CODE_ANY,
        forall|y: int| 0 <= y < codes.len() ==> #[trigger] codes[y] <= CODE_ANY,
    ensures
        like_std(achars(b), toks_of(codes), i, j)
            == (i + (q - j) <= b.len() && seg_ok(b, codes, i, j, q) && like_std(achars(b), toks_of(codes), i + (q - j), q)),
    decreases q - j,
{
    let t = achars(b);
    let p = toks_of(codes);
    if j < q {
        let c = codes[j];
        assert(c != CODE_ANY);
        assert(p[j] == tok_of(c));
        if i < b.len() {
            lemma_seg(b, codes, i + 1, j + 1, q);
            assert(t[i] == seq![b[i]]);
            if c < 256 {
                lemma_lit(b[i], c);
            }
            assert(acc_at(b, codes, i, j, 0) == accepts(c, b[i]));
            assert(like_std(t, p, i, j) == (accepts(c, b[i]) && like_std(t, p, i + 1, j + 1)));
            assert(seg_ok(b, codes, i, j, q) == (acc_at(b, codes, i, j, 0) && seg_ok(b, codes, i + 1, j + 1, q))) by {
                if seg_ok(b, codes, i, j, q) {
                    assert forall|x: int| 0 <= x < q - (j + 1) implies #[trigger] acc_at(b, codes, i + 1, j + 1, x) by {
                        assert(acc_at(b, codes, i, j, x + 1));
                    }
                }
                if acc_at(b, codes, i, j, 0) && seg_ok(b, codes, i + 1, j + 1, q) {
                    assert forall|x: int| 0 <= x < q - j implies #[trigger] acc_at(b, codes, i, j, x) by {
                        if x > 0 {
                            assert(acc_at(b, codes, i + 1, j + 1, x - 1));
                        }
                    }
                }
            }
        } else {
            assert(!like_std(t, p, i, j));
        }
    } else {
        assert(seg_ok(b, codes, i, j, q));
    }
}

/// A `%` token: a match from `i` is a match of the rest from some position at or after `i`.
pub proof fn lemma_any(t: Seq<Seq<u8>>, p: Seq<LikeTok>, i: int, j: int)
    requires 0 <= i <= t.len(), 0 <= j < p.len(), p[j] == LikeTok::Any,
    ensures like_std(t, p, i, j) == ex(t, p, i, j + 1),
    decreases t.len() - i,
{
    if i < t.len() {
        lemma_any(t, p, i + 1, j);
        assert(like_std(t, p, i, j) == (like_std(t, p, i, j + 1) || like_std(t, p, i + 1, j)));
        if like_std(t, p, i, j) {
            if like_std(t, p, i, j + 1) {
                assert(ex(t, p, i, j + 1));
            } else {
                let k = choose|k: int| i + 1 <= k <= t.len() && #[trigger] like_std(t, p, k, j + 1);
                assert(ex(t, p, i, j + 1));
            }
        }
        if ex(t, p, i, j + 1) {
            let k = choose|k: int| i <= k <= t.len() && #[trigger] like_std(t, p, k, j + 1);
            if k > i {
                assert(ex(t, p, i + 1, j + 1));
            }
        }
    } else {
        assert(like_std(t, p, i, j) == like_std(t, p, i, j + 1));
        if ex(t, p, i, j + 1) {
            let k = choose|k: int| i <= k <= t.len() && #[trigger] like_std(t, p, k, j + 1);
            assert(k == i);
        }
        if like_std(t, p, i, j + 1) {
            assert(ex(t, p, i, j + 1));
        }
    }
}

/// A `%`-led rest that matches from `k` matches from every earlier position.
pub proof fn lemma_any_mono(t: Seq<Seq<u8>>, p: Seq<LikeTok>, i: int, k: int, j: int)
    requires 0 <= i <= k <= t.len(), 0 <= j < p.len(), p[j] == LikeTok::Any, like_std(t, p, k, j),
    ensures like_std(t, p, i, j),
{
    lemma_any(t, p, k, j);
    lemma_any(t, p, i, j);
    let x = choose|x: int| k <= x <= t.len() && #[trigger] like_std(t, p, x, j + 1);
    assert(ex(t, p, i, j + 1));
}

/// A `%` token adds nothing to "some position from `i` on matches".
proof fn lemma_ex_skip(t: Seq<Seq<u8>>, p: Seq<LikeTok>, i: int, j: int)
    requires 0 <= i <= t.len(), 0 <= j < p.len(), p[j] == LikeTok::Any,
    ensures ex(t, p, i, j) == ex(t, p, i, j + 1),
{
    if ex(t, p, i, j) {
        let k = choose|k: int| i <= k <= t.len() && #[trigger] like_std(t, p, k, j);
        lemma_any(t, p, k, j);
        let x = choose|x: int| k <= x <= t.len() && #[trigger] like_std(t, p, x, j + 1);
        assert(ex(t, p, i, j + 1));
    }
    if ex(t, p, i, j + 1) {
        let k = choose|k: int| i <= k <= t.len() && #[trigger] like_std(t, p, k, j + 1);
        lemma_any(t, p, k, j);
        assert(ex(t, p, k, j + 1));
        assert(ex(t, p, i, j));
    }
}

/// A match from `(k, j)` with `j` at or before the last segment `codes[jl..]` (no `%`) places that segment at the
/// end of the text.
pub proof fn lemma_tail(b: Seq<u8>, codes: Seq<u16>, k: int, j: int, jl: int)
    requires
        0 <= k <= b.len(), 0 <= j <= jl <= codes.len(),
        forall|y: int| jl <= y < codes.len() ==> #[trigger] codes[y] != CODE_ANY,
        forall|y: int| 0 <= y < codes.len() ==> #[trigger] codes[y] <= CODE_ANY,
        like_std(achars(b), toks_of(codes), k, j),
    ensures
        k + (codes.len() - jl) <= b.len(),
        seg_ok(b, codes, b.len() - (codes.len() - jl), jl, codes.len() as int),
    decreases (codes.len() - j) + (b.len() - k),
{
    let t = achars(b);
    let p = toks_of(codes);
    let m = codes.len() as int;
    if j == jl {
        lemma_seg(b, codes, k, jl, m);
    } else {
        assert(p[j] == tok_of(codes[j]));
        if codes[j] == CODE_ANY {
            if like_std(t, p, k, j + 1) {
                lemma_tail(b, codes, k, j + 1, jl);
            } else {
                lemma_tail(b, codes, k + 1, j, jl);
            }
        } else {
            lemma_tail(b, codes, k + 1, j + 1, jl);
        }
    }
}

/// Whether tokens `codes[j..q)` accept the bytes `tb[s + i..]` one by one (`seg_ok` of the text `tb[s..e]`).
fn seg_match(tb: &[u8], s: usize, e: usize, i: usize, codes: &Vec<u16>, j: usize, q: usize) -> (r: bool)
    requires s <= e <= tb@.len(), j <= q <= codes@.len(), i + (q - j) <= e - s,
    ensures r == seg_ok(tb@.subrange(s as int, e as int), codes@, i as int, j as int, q as int),
    no_unwind
{
    let ghost b = tb@.subrange(s as int, e as int);
    let len = q - j;
    let mut x: usize = 0;
    while x < len
        invariant
            b == tb@.subrange(s as int, e as int), s <= e <= tb@.len(), j <= q <= codes@.len(), i + (q - j) <= e - s,
            len == q - j, x <= len,
            forall|y: int| 0 <= y < x ==> #[trigger] acc_at(b, codes@, i as int, j as int, y),
        decreases len - x,
    {
        let c = codes[j + x];
        let ch = tb[s + i + x];
        if c != CODE_ONE && c != ch as u16 {
            proof {
                assert(b[i + x] == ch);
                assert(!acc_at(b, codes@, i as int, j as int, x as int));
            }
            return false;
        }
        proof {
            assert(b[i + x] == ch);
            assert(acc_at(b, codes@, i as int, j as int, x as int));
        }
        x = x + 1;
    }
    true
}

/// The first place `k2` at or after `k` (at most `last + 1`, `last = (e - s) - (q - j)`) where segment
/// `codes[j..q)` may match the text `tb[s..e]`: places whose bytes the segment's first literal (or first two literals,
/// `pair`) rejects are skipped eight at a time, then one at a time.
fn skip_places(tb: &[u8], s: usize, e: usize, codes: &Vec<u16>, j: usize, q: usize, k: usize, pair: bool, cb: u8, db: u8,
    rep: u64, repd: u64) -> (k2: usize)
    requires
        s <= e <= tb@.len(), j < q <= codes@.len(), q - j <= e - s, k <= (e - s) - (q - j),
        forall|y: int| j <= y < q ==> #[trigger] codes@[y] != CODE_ANY,
        forall|y: int| 0 <= y < codes@.len() ==> #[trigger] codes@[y] <= CODE_ANY,
        cb == (if codes@[j as int] < 256 { codes@[j as int] as u8 } else { 0u8 }), rep == rep8(cb as u64),
        pair ==> q - j >= 2 && codes@[j + 1] < 256 && db == codes@[j + 1] as u8 && repd == rep8(db as u64),
        pair ==> codes@[j as int] < 256,
    ensures
        k <= k2 <= (e - s) - (q - j) + 1,
        forall|x: int| k <= x < k2 ==> !#[trigger] seg_ok(tb@.subrange(s as int, e as int), codes@, x, j as int, q as int),
    no_unwind
{
    let ghost b = tb@.subrange(s as int, e as int);
    let last = (e - s) - (q - j);
    let c0 = codes[j];
    let mut k = k;
    let ghost k0 = k;
    if pair {
        let c1 = codes[j + 1];
        while k <= last && last - k >= 31 && lacks_pair32(tb, s + k, cb, db, rep, repd)
            invariant
                b == tb@.subrange(s as int, e as int), s <= e <= tb@.len(), j < q <= codes@.len(), last == (e - s) - (q - j),
                q - j >= 2, c0 == codes@[j as int], c1 == codes@[j + 1], c0 < 256, c1 < 256, cb == c0 as u8, db == c1 as u8,
                rep == rep8(cb as u64), repd == rep8(db as u64),
                k0 <= k <= last + 1,
                forall|x: int| k0 <= x < k ==> !#[trigger] seg_ok(b, codes@, x, j as int, q as int),
            decreases last + 1 - k,
        {
            proof {
                assert forall|x: int| k <= x < k + 32 implies !#[trigger] seg_ok(b, codes@, x, j as int, q as int) by {
                    assert(b[x] == tb@[s + x]);
                    assert(b[x + 1] == tb@[s + x + 1]);
                    assert((c0 as u8) as u16 == c0);
                    assert((c1 as u8) as u16 == c1);
                    assert(!(tb@[s + x] == cb && tb@[s + x + 1] == db));
                    assert(!acc_at(b, codes@, x, j as int, 0) || !acc_at(b, codes@, x, j as int, 1));
                }
            }
            k = k + 32;
        }
        while k <= last && last - k >= 7 && lacks_pair8(tb, s + k, s + k + 1, cb, db, rep, repd)
            invariant
                b == tb@.subrange(s as int, e as int), s <= e <= tb@.len(), j < q <= codes@.len(), last == (e - s) - (q - j),
                q - j >= 2, c0 == codes@[j as int], c1 == codes@[j + 1], c0 < 256, c1 < 256, cb == c0 as u8, db == c1 as u8,
                rep == rep8(cb as u64), repd == rep8(db as u64),
                k0 <= k <= last + 1,
                forall|x: int| k0 <= x < k ==> !#[trigger] seg_ok(b, codes@, x, j as int, q as int),
            decreases last + 1 - k,
        {
            proof {
                assert forall|x: int| k <= x < k + 8 implies !#[trigger] seg_ok(b, codes@, x, j as int, q as int) by {
                    assert(b[x] == tb@[s + x]);
                    assert(b[x + 1] == tb@[s + x + 1]);
                    assert((c0 as u8) as u16 == c0);
                    assert((c1 as u8) as u16 == c1);
                    assert(!(tb@[s + x] == cb && tb@[s + x + 1] == db));
                    assert(!acc_at(b, codes@, x, j as int, 0) || !acc_at(b, codes@, x, j as int, 1));
                }
            }
            k = k + 8;
        }
    }
    if c0 != CODE_ONE {
        while k <= last && last - k >= 31 && lacks32(tb, s + k, cb, rep)
            invariant
                b == tb@.subrange(s as int, e as int), s <= e <= tb@.len(), j < q <= codes@.len(), last == (e - s) - (q - j),
                c0 == codes@[j as int], c0 != CODE_ONE, c0 != CODE_ANY, c0 <= CODE_ANY, cb == c0 as u8, rep == rep8(cb as u64),
                k0 <= k <= last + 1,
                forall|x: int| k0 <= x < k ==> !#[trigger] seg_ok(b, codes@, x, j as int, q as int),
            decreases last + 1 - k,
        {
            proof {
                assert forall|x: int| k <= x < k + 32 implies !#[trigger] seg_ok(b, codes@, x, j as int, q as int) by {
                    assert(b[x] == tb@[s + x]);
                    assert(tb@[s + x] != cb);
                    assert((c0 as u8) as u16 == c0);
                    assert(!acc_at(b, codes@, x, j as int, 0));
                }
            }
            k = k + 32;
        }
        while k <= last && last - k >= 7 && lacks8(tb, s + k, cb, rep)
            invariant
                b == tb@.subrange(s as int, e as int), s <= e <= tb@.len(), j < q <= codes@.len(), last == (e - s) - (q - j),
                c0 == codes@[j as int], c0 != CODE_ONE, c0 != CODE_ANY, c0 <= CODE_ANY, cb == c0 as u8, rep == rep8(cb as u64),
                k0 <= k <= last + 1,
                forall|x: int| k0 <= x < k ==> !#[trigger] seg_ok(b, codes@, x, j as int, q as int),
            decreases last + 1 - k,
        {
            proof {
                assert forall|x: int| k <= x < k + 8 implies !#[trigger] seg_ok(b, codes@, x, j as int, q as int) by {
                    assert(b[x] == tb@[s + x]);
                    assert(tb@[s + x] != cb);
                    assert((c0 as u8) as u16 == c0);
                    assert(!acc_at(b, codes@, x, j as int, 0));
                }
            }
            k = k + 8;
        }
        while k <= last && tb[s + k] as u16 != c0
            invariant
                b == tb@.subrange(s as int, e as int), s <= e <= tb@.len(), j < q <= codes@.len(), last == (e - s) - (q - j),
                c0 == codes@[j as int], c0 != CODE_ONE, c0 != CODE_ANY, c0 <= CODE_ANY,
                k0 <= k <= last + 1,
                forall|x: int| k0 <= x < k ==> !#[trigger] seg_ok(b, codes@, x, j as int, q as int),
            decreases last + 1 - k,
        {
            proof {
                assert(b[k as int] == tb@[s + k]);
                assert((c0 as u8) as u16 == c0);
                assert(!acc_at(b, codes@, k as int, j as int, 0));
            }
            k = k + 1;
        }
    }
    k
}

/// Whether text bytes `tb[s..e]` match the tokens of `codes` (standard matching), by greedy segment search; `None`
/// when the segment tests of the searches would take more than `budget` token steps.
pub fn greedy_match(tb: &[u8], s: usize, e: usize, codes: &Vec<u16>, budget: usize) -> (r: Option<bool>)
    requires
        s <= e <= tb@.len(),
        forall|j: int| 0 <= j < codes@.len() ==> #[trigger] codes@[j] <= CODE_ANY,
    ensures
        r matches Some(x) ==> x == like_std(achars(tb@.subrange(s as int, e as int)), toks_of(codes@), 0, 0),
    no_unwind
{
    let ghost b = tb@.subrange(s as int, e as int);
    let ghost t = achars(b);
    let ghost p = toks_of(codes@);
    let n = e - s;
    let m = codes.len();
    assert(t.len() == n && p.len() == m);
    // The leading segment, at the start.
    let mut q: usize = 0;
    while q < m && codes[q] != CODE_ANY
        invariant q <= m, m == codes@.len(), forall|y: int| 0 <= y < q ==> #[trigger] codes@[y] != CODE_ANY,
        decreases m - q,
    {
        q = q + 1;
    }
    proof { lemma_seg(b, codes@, 0, 0, q as int); }
    if q > n {
        return Some(false);
    }
    if !seg_match(tb, s, e, 0, codes, 0, q) {
        return Some(false);
    }
    if q == m {
        return Some(n == q);
    }
    proof {
        assert(p[q as int] == tok_of(codes@[q as int]));
        if ex(t, p, q as int, q as int) {
            let k = choose|k: int| q <= k <= t.len() && #[trigger] like_std(t, p, k, q as int);
            lemma_any_mono(t, p, q as int, k, q as int);
        }
        assert(like_std(t, p, 0, 0) == ex(t, p, q as int, q as int));
    }
    // The trailing segment (after the last `%`) must sit at the end: tested before the searches.
    let mut jl = m;
    while jl > 0 && codes[jl - 1] != CODE_ANY
        invariant
            q < jl <= m, m == codes@.len(), codes@[q as int] == CODE_ANY,
            forall|y: int| jl <= y < m ==> #[trigger] codes@[y] != CODE_ANY,
        decreases jl,
    {
        jl = jl - 1;
    }
    if jl < m {
        let tl = m - jl;
        let mut ok = tl <= n - q;
        if ok {
            ok = seg_match(tb, s, e, n - tl, codes, jl, m);
        }
        if !ok {
            proof {
                if ex(t, p, q as int, q as int) {
                    let k = choose|k: int| q <= k <= t.len() && #[trigger] like_std(t, p, k, q as int);
                    lemma_tail(b, codes@, k, q as int, jl as int);
                }
            }
            return Some(false);
        }
    }
    let mut work: usize = 0;
    let mut i: usize = q;
    let mut j: usize = q;
    loop
        invariant
            b == tb@.subrange(s as int, e as int), t == achars(b), p == toks_of(codes@),
            s <= e <= tb@.len(), n == e - s, m == codes@.len(), t.len() == n, p.len() == m,
            forall|y: int| 0 <= y < m ==> #[trigger] codes@[y] <= CODE_ANY,
            i <= n, j <= m, work <= budget,
            like_std(t, p, 0, 0) == ex(t, p, i as int, j as int),
        decreases m - j,
    {
        let ghost j0 = j;
        // `%` tokens.
        while j < m && codes[j] == CODE_ANY
            invariant
                b == tb@.subrange(s as int, e as int), t == achars(b), p == toks_of(codes@),
                s <= e <= tb@.len(), n == e - s, m == codes@.len(), t.len() == n, p.len() == m,
                forall|y: int| 0 <= y < m ==> #[trigger] codes@[y] <= CODE_ANY,
                i <= n, j0 <= j <= m, work <= budget,
                like_std(t, p, 0, 0) == ex(t, p, i as int, j as int),
            decreases m - j,
        {
            proof {
                assert(p[j as int] == tok_of(codes@[j as int]));
                lemma_ex_skip(t, p, i as int, j as int);
            }
            j = j + 1;
        }
        if j == m {
            proof { assert(like_std(t, p, n as int, m as int)); }
            return Some(true);
        }
        // The next segment `codes[j..q)`.
        let mut q = j + 1;
        while q < m && codes[q] != CODE_ANY
            invariant
                b == tb@.subrange(s as int, e as int), t == achars(b), p == toks_of(codes@),
                s <= e <= tb@.len(), n == e - s, m == codes@.len(), t.len() == n, p.len() == m,
                forall|y: int| 0 <= y < m ==> #[trigger] codes@[y] <= CODE_ANY,
                i <= n, j0 <= j < q <= m, codes@[j as int] != CODE_ANY, work <= budget,
                like_std(t, p, 0, 0) == ex(t, p, i as int, j as int),
                forall|y: int| j < y < q ==> #[trigger] codes@[y] != CODE_ANY,
            decreases m - q,
        {
            q = q + 1;
        }
        let len = q - j;
        assert forall|y: int| j <= y < q implies #[trigger] codes@[y] != CODE_ANY by {}
        if len > n - i {
            proof {
                if ex(t, p, i as int, j as int) {
                    let k = choose|k: int| i <= k <= t.len() && #[trigger] like_std(t, p, k, j as int);
                    lemma_seg(b, codes@, k, j as int, q as int);
                }
            }
            return Some(false);
        }
        if q == m {
            let r = seg_match(tb, s, e, n - len, codes, j, q);
            proof {
                lemma_seg(b, codes@, (n - len) as int, j as int, q as int);
                if ex(t, p, i as int, j as int) {
                    let k = choose|k: int| i <= k <= t.len() && #[trigger] like_std(t, p, k, j as int);
                    lemma_seg(b, codes@, k, j as int, q as int);
                }
                if r {
                    assert(like_std(t, p, (n - len) as int, j as int));
                }
            }
            return Some(r);
        }
        // The leftmost place of the segment at or after `i`: positions whose byte the segment's first literal
        // rejects are skipped in a tight loop; each segment test counts its length against the budget.
        let last = n - len;
        let c0 = codes[j];
        let cb: u8 = if c0 < 256 { c0 as u8 } else { 0 };
        let rep = rep_byte(cb);
        // A segment led by two literals: eight places at a time by the byte pair.
        let c1 = codes[j + 1 - (if len >= 2 { 0usize } else { 1usize })];
        let pair = len >= 2 && c0 < 256 && c1 < 256;
        let db: u8 = if c1 < 256 { c1 as u8 } else { 0 };
        let repd = rep_byte(db);
        let mut k = i;
        let mut found = false;
        while !found && k <= last
            invariant
                b == tb@.subrange(s as int, e as int), t == achars(b), p == toks_of(codes@),
                s <= e <= tb@.len(), n == e - s, m == codes@.len(), t.len() == n, p.len() == m,
                forall|y: int| 0 <= y < m ==> #[trigger] codes@[y] <= CODE_ANY,
                like_std(t, p, 0, 0) == ex(t, p, i as int, j as int),
                forall|y: int| j <= y < q ==> #[trigger] codes@[y] != CODE_ANY,
                j0 <= j < q < m, len == q - j, last == n - len, i <= k, i <= last, c0 == codes@[j as int],
                work <= budget,
                forall|x: int| i <= x < k && x <= last ==> !#[trigger] seg_ok(b, codes@, x, j as int, q as int),
                found ==> k <= last && seg_ok(b, codes@, k as int, j as int, q as int),
                cb == (if c0 < 256 { c0 as u8 } else { 0u8 }), rep == rep8(cb as u64),
                db == (if c1 < 256 { c1 as u8 } else { 0u8 }), repd == rep8(db as u64),
                pair == (len >= 2 && c0 < 256 && c1 < 256), len >= 2 ==> c1 == codes@[j + 1],
            decreases 2 * (last + 1 - k) + (if found { 0int } else { 1int }),
        {
            let k2 = skip_places(tb, s, e, codes, j, q, k, pair, cb, db, rep, repd);
            proof {
                assert forall|x: int| i <= x < k2 && x <= last implies !#[trigger] seg_ok(b, codes@, x, j as int, q as int) by {
                    if x >= k {
                        assert(!seg_ok(tb@.subrange(s as int, e as int), codes@, x, j as int, q as int));
                    }
                }
            }
            k = k2;
            if k <= last {
                if len > budget - work {
                    return None;
                }
                work = work + len;
                if seg_match(tb, s, e, k, codes, j, q) {
                    found = true;
                } else {
                    k = k + 1;
                }
            }
        }
        if !found {
            proof {
                if ex(t, p, i as int, j as int) {
                    let x = choose|x: int| i <= x <= t.len() && #[trigger] like_std(t, p, x, j as int);
                    lemma_seg(b, codes@, x, j as int, q as int);
                    assert(!seg_ok(b, codes@, x, j as int, q as int));
                }
            }
            return Some(false);
        }
        proof {
            assert(p[q as int] == tok_of(codes@[q as int]));
            lemma_seg(b, codes@, k as int, j as int, q as int);
            if ex(t, p, i as int, j as int) {
                let x = choose|x: int| i <= x <= t.len() && #[trigger] like_std(t, p, x, j as int);
                lemma_seg(b, codes@, x, j as int, q as int);
                if x < k {
                    assert(!seg_ok(b, codes@, x, j as int, q as int));
                }
                assert(like_std(t, p, x + len, q as int));
                assert(ex(t, p, (k + len) as int, q as int));
            }
            if ex(t, p, (k + len) as int, q as int) {
                let x = choose|x: int| k + len <= x <= t.len() && #[trigger] like_std(t, p, x, q as int);
                lemma_any_mono(t, p, (k + len) as int, x, q as int);
                assert(like_std(t, p, k as int, j as int));
                assert(ex(t, p, i as int, j as int));
            }
        }
        i = k + len;
        j = q;
    }
}

} // verus!
