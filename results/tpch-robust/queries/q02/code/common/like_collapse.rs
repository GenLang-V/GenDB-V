//! Runs of `%` in token codes collapse to one `%` (`collapse_any`): `%%` matches exactly what `%` matches
//! (`lemma_any_any`), so standard matching is unchanged (`same_std`), and a pattern's matcher cost no longer grows
//! with repeated `%`.
use vstd::prelude::*;
use crate::spec::fns::like::*;
use crate::bridge::fns::like::{std_from, lemma_std_any};
use crate::agent::common::like_dp::{CODE_ANY, toks_of, tok_of};

verus! {

/// `c1` and `c2` match the same texts.
pub open spec fn same_std(c1: Seq<u16>, c2: Seq<u16>) -> bool {
    forall|t: Seq<Seq<u8>>| #[trigger] like_std(t, toks_of(c2), 0, 0) == like_std(t, toks_of(c1), 0, 0)
}

/// Standard matching depends only on the tokens from `j` on.
proof fn lemma_std_suffix(t: Seq<Seq<u8>>, p: Seq<LikeTok>, p2: Seq<LikeTok>, i: int, j: int, j2: int)
    requires
        0 <= j <= p.len(), 0 <= j2 <= p2.len(), p.len() - j == p2.len() - j2,
        forall|k: int| 0 <= k < p.len() - j ==> #[trigger] p[j + k] == p2[j2 + k],
    ensures like_std(t, p, i, j) == like_std(t, p2, i, j2),
    decreases (t.len() - i) + (p.len() - j),
{
    if i < 0 || i > t.len() || j >= p.len() {
    } else {
        assert(p[j + 0] == p2[j2 + 0]);
        assert forall|k: int| 0 <= k < p.len() - (j + 1) implies #[trigger] p[(j + 1) + k] == p2[(j2 + 1) + k] by {
            assert(p[j + (k + 1)] == p2[j2 + (k + 1)]);
        }
        match p[j] {
            LikeTok::Any => {
                lemma_std_suffix(t, p, p2, i, j + 1, j2 + 1);
                if i < t.len() {
                    lemma_std_suffix(t, p, p2, i + 1, j, j2);
                }
            },
            LikeTok::Dangling => {},
            _ => {
                if i < t.len() {
                    lemma_std_suffix(t, p, p2, i + 1, j + 1, j2 + 1);
                }
            },
        }
    }
}

/// `%%` matches as `%`: with `%` at `q` and `q + 1`, matching from `q` is matching from `q + 1`.
proof fn lemma_any_any(t: Seq<Seq<u8>>, p: Seq<LikeTok>, i: int, q: int)
    requires 0 <= i <= t.len(), 0 <= q, q + 1 < p.len(), p[q] is Any, p[q + 1] is Any,
    ensures like_std(t, p, i, q) == like_std(t, p, i, q + 1),
{
    lemma_std_any(t, p, i, q);
    lemma_std_any(t, p, i, q + 1);
    if like_std(t, p, i, q) {
        let k = choose|k: int| i <= k <= t.len() && #[trigger] like_std(t, p, k, q + 1);
        lemma_std_any(t, p, k, q + 1);
        let k2 = choose|k2: int| k <= k2 <= t.len() && #[trigger] like_std(t, p, k2, q + 2);
        assert(std_from(t, p, i, q + 2));
    }
    if like_std(t, p, i, q + 1) {
        assert(std_from(t, p, i, q + 1));
    }
}

/// Dropping the second of two adjacent `%` (at `q + 1`) keeps matching from any `j <= q`.
proof fn lemma_drop_any_from(t: Seq<Seq<u8>>, p: Seq<LikeTok>, q: int, i: int, j: int)
    requires 0 <= j <= q, q + 1 < p.len(), p[q] is Any, p[q + 1] is Any,
    ensures like_std(t, p, i, j) == like_std(t, p.remove(q + 1), i, j),
    decreases (t.len() - i) + (q - j),
{
    let p2 = p.remove(q + 1);
    if i < 0 || i > t.len() {
    } else if j == q {
        lemma_any_any(t, p, i, q);
        assert(p[q] == LikeTok::Any && p[q + 1] == LikeTok::Any);
        assert forall|k: int| 0 <= k < p.len() - (q + 1) implies #[trigger] p[(q + 1) + k] == p2[q + k] by {
            if k > 0 { assert(p2[q + k] == p[q + k + 1]); }
        }
        lemma_std_suffix(t, p, p2, i, q + 1, q);
    } else {
        assert(p2[j] == p[j]);
        match p[j] {
            LikeTok::Any => {
                lemma_drop_any_from(t, p, q, i, j + 1);
                if i < t.len() {
                    lemma_drop_any_from(t, p, q, i + 1, j);
                }
            },
            LikeTok::Dangling => {},
            _ => {
                if i < t.len() {
                    lemma_drop_any_from(t, p, q, i + 1, j + 1);
                }
            },
        }
    }
}

/// Dropping the second of two adjacent `%` codes keeps the matched texts.
proof fn lemma_drop_codes(cs: Seq<u16>, q: int)
    requires 0 <= q, q + 1 < cs.len(), cs[q] == CODE_ANY, cs[q + 1] == CODE_ANY,
    ensures same_std(cs, cs.remove(q + 1)),
{
    let p = toks_of(cs);
    assert(toks_of(cs.remove(q + 1)) =~= p.remove(q + 1));
    assert(p[q] == tok_of(cs[q]));
    assert(p[q + 1] == tok_of(cs[q + 1]));
    assert forall|t: Seq<Seq<u8>>| #[trigger] like_std(t, toks_of(cs.remove(q + 1)), 0, 0) == like_std(t, toks_of(cs), 0, 0) by {
        lemma_drop_any_from(t, p, q, 0, 0);
    }
}

/// `codes` with every run of `%` reduced to one `%`.
pub fn collapse_any(codes: &Vec<u16>) -> (r: Vec<u16>)
    requires forall|j: int| 0 <= j < codes@.len() ==> #[trigger] codes@[j] <= CODE_ANY,
    ensures
        r@.len() <= codes@.len(),
        forall|j: int| 0 <= j < r@.len() ==> #[trigger] r@[j] <= CODE_ANY,
        same_std(codes@, r@),
{
    let n = codes.len();
    let mut r: Vec<u16> = Vec::new();
    let mut j: usize = 0;
    proof {
        assert(r@ + codes@.subrange(0, n as int) =~= codes@);
    }
    while j < n
        invariant
            n == codes@.len(), j <= n, r@.len() <= j,
            forall|x: int| 0 <= x < codes@.len() ==> #[trigger] codes@[x] <= CODE_ANY,
            forall|x: int| 0 <= x < r@.len() ==> #[trigger] r@[x] <= CODE_ANY,
            same_std(codes@, r@ + codes@.subrange(j as int, n as int)),
        decreases n - j,
    {
        let c = codes[j];
        let ghost cur = r@ + codes@.subrange(j as int, n as int);
        let rl = r.len();
        if c == CODE_ANY && rl > 0 && r[rl - 1] == CODE_ANY {
            proof {
                let nxt = r@ + codes@.subrange(j + 1, n as int);
                assert(cur[rl - 1] == CODE_ANY);
                assert(cur[rl as int] == c);
                assert(nxt =~= cur.remove(rl as int));
                lemma_drop_codes(cur, rl - 1);
                assert forall|t: Seq<Seq<u8>>| #[trigger] like_std(t, toks_of(nxt), 0, 0) == like_std(t, toks_of(codes@), 0, 0) by {
                    assert(like_std(t, toks_of(cur), 0, 0) == like_std(t, toks_of(codes@), 0, 0));
                    assert(like_std(t, toks_of(cur.remove(rl as int)), 0, 0) == like_std(t, toks_of(cur), 0, 0));
                }
            }
        } else {
            let ghost r0 = r@;
            r.push(c);
            proof {
                assert(r@ + codes@.subrange(j + 1, n as int) =~= r0 + codes@.subrange(j as int, n as int));
            }
        }
        j = j + 1;
    }
    proof {
        assert(r@ + codes@.subrange(n as int, n as int) =~= r@);
    }
    r
}

} // verus!
