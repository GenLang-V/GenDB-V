//! `s LIKE p ESCAPE '\'` for every text `s` (any bytes; characters as `spec::chars`) and every ASCII pattern `p`
//! without a dangling escape and with at most 63 tokens: a backward bit-parallel run (`like_run`, `no_unwind`).
//!
//! Bit `j` of the state after the characters of the suffix `Y` of `s` is `like_std(Y, toks, 0, j)` (`st_ok`):
//! whether `Y` matches the tokens from `j`. One more character `c` in front gives, per the recursion of
//! `like_std`, bit `j` = (`toks[j]` matches `c`, or is `_`) and bit `j + 1` before, or (`toks[j]` is `%`) and
//! (bit `j` before, or bit `j + 1` after) — the last term is a closure over runs of `%` (`close`). The pattern
//! compiles to per-byte literal masks for one-byte characters, a mask per distinct multi-byte literal character
//! (`wide`, `wmask`), a `_` mask and a `%` mask (`LikeProg`, `compile`).
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::chars::*;
use crate::spec::fns::like::*;
use crate::bridge::fns::like::{no_dangling, lemma_like_mt_std};
use crate::agent::common::bits::*;
use crate::agent::common::like_contains::{ascii, lemma_chars_ascii};
use crate::exec::chars::{chars_exec, view_chars, bytes_eq};

verus! {

/// The escape character (backslash).
pub open spec fn bslash() -> Seq<u8> { seq![0x5Cu8] }

/// Token `j` of a compiled pattern: kind 0 the literal character `lit`, 1 `_`, 2 `%`.
pub open spec fn tok_of(kind: u8, lit: Seq<u8>) -> LikeTok {
    if kind == 0 { LikeTok::Lit(lit) } else if kind == 1 { LikeTok::One } else { LikeTok::Any }
}

/// The compiled pattern: `lit[b]` has bit `j` when token `j` is the one-byte character `b`; `wmask[q]` has bit `j`
/// when token `j` is the multi-byte character `wide[q]`; `one`, `any` the `_` and `%` tokens; `m` tokens.
pub struct LikeProg {
    pub m: u64,
    pub lit: Vec<u64>,
    pub one: u64,
    pub any: u64,
    pub wide: Vec<Vec<u8>>,
    pub wmask: Vec<u64>,
}

pub open spec fn prog_ok(pr: LikeProg, toks: Seq<LikeTok>) -> bool {
    &&& toks.len() == pr.m && pr.m <= 63 && pr.lit@.len() == 256 && no_dangling(toks)
    &&& forall|j: int| 0 <= j < pr.m ==> (#[trigger] toks[j] is Lit ==> toks[j]->Lit_0.len() >= 1
        && (toks[j]->Lit_0.len() >= 2 ==> exists|q: int| 0 <= q < pr.wide@.len() && #[trigger] pr.wide@[q]@ == toks[j]->Lit_0))
    &&& forall|b: int, j: u64| 0 <= b < 256 && j < 64 ==> #[trigger] bit(pr.lit@[b], j)
            == (j < pr.m && toks[j as int] == LikeTok::Lit(seq![b as u8]))
    &&& pr.wmask@.len() == pr.wide@.len()
    &&& forall|q: int| 0 <= q < pr.wide@.len() ==> (#[trigger] pr.wide@[q]@).len() >= 2
    &&& forall|q: int, j: u64| 0 <= q < pr.wide@.len() && j < 64 ==> #[trigger] bit(pr.wmask@[q], j)
            == (j < pr.m && toks[j as int] == LikeTok::Lit(pr.wide@[q]@))
    &&& forall|j: u64| j < 64 ==> #[trigger] bit(pr.one, j) == (j < pr.m && toks[j as int] is One)
    &&& forall|j: u64| j < 64 ==> #[trigger] bit(pr.any, j) == (j < pr.m && toks[j as int] is Any)
}

/// Bit `j` of `st` is whether `y` matches the tokens from `j`.
pub open spec fn st_ok(st: u64, y: Seq<Seq<u8>>, toks: Seq<LikeTok>) -> bool {
    forall|j: u64| j < 64 ==> #[trigger] bit(st, j) == (j <= toks.len() && like_std(y, toks, 0, j as int))
}

// ------------------------------------------------------------------------------------------------ like_std facts

/// `like_std` on `c` followed by `y`, from position `i + 1`, is `like_std` on `y` from `i`.
pub proof fn lemma_std_shift(c: Seq<u8>, y: Seq<Seq<u8>>, p: Seq<LikeTok>, i: int, j: int)
    requires 0 <= i,
    ensures like_std(seq![c] + y, p, i + 1, j) == like_std(y, p, i, j),
    decreases (y.len() - i) + (p.len() - j),
{
    let t = seq![c] + y;
    if i > y.len() || j < 0 {
    } else if j >= p.len() {
    } else {
        match p[j] {
            LikeTok::Lit(d) => {
                if i < y.len() { assert(t[i + 1] == y[i]); lemma_std_shift(c, y, p, i + 1, j + 1); }
            },
            LikeTok::One => {
                if i < y.len() { lemma_std_shift(c, y, p, i + 1, j + 1); }
            },
            LikeTok::Any => {
                lemma_std_shift(c, y, p, i, j + 1);
                if i < y.len() { lemma_std_shift(c, y, p, i + 1, j); }
            },
            LikeTok::Dangling => {},
        }
    }
}

/// One character in front, at token `j < m`: the non-closure part and the closure term.
pub proof fn lemma_std_front(c: Seq<u8>, y: Seq<Seq<u8>>, p: Seq<LikeTok>, j: int)
    requires 0 <= j < p.len(), !(p[j] is Dangling),
    ensures like_std(seq![c] + y, p, 0, j) == (
        ((p[j] == LikeTok::Lit(c) || p[j] is One) && like_std(y, p, 0, j + 1))
        || (p[j] is Any && (like_std(y, p, 0, j) || like_std(seq![c] + y, p, 0, j + 1)))),
{
    let t = seq![c] + y;
    assert(t[0] == c);
    lemma_std_shift(c, y, p, 0, j + 1);
    lemma_std_shift(c, y, p, 0, j);
    match p[j] {
        LikeTok::Lit(d) => {},
        LikeTok::One => {},
        LikeTok::Any => {},
        LikeTok::Dangling => {},
    }
}

// ------------------------------------------------------------------------------------------------ closure

/// The closure of `x` over runs of `%`: repeat `x |= (x >> 1) & any` until nothing changes (`None` when it does not
/// settle within 64 rounds, which a closure never needs).
fn close(x: u64, any: u64, Ghost(s): Ghost<spec_fn(int) -> bool>, Ghost(m): Ghost<int>) -> (r: Option<u64>)
    requires
        0 <= m <= 63,
        forall|j: u64| j < 64 ==> #[trigger] bit(any, j) ==> j < m,
        forall|j: u64| j < 64 && #[trigger] bit(x, j) ==> j <= m && s(j as int),
        forall|j: int| 0 <= j < m && bit(any, j as u64) && s(j + 1) ==> #[trigger] s(j),
    ensures
        r matches Some(z) ==> (forall|j: u64| j < 64 && #[trigger] bit(z, j) ==> j <= m && s(j as int))
            && (forall|j: u64| j < 64 && #[trigger] bit(x, j) ==> bit(z, j))
            && (forall|j: u64| j < 63 && bit(any, j) && bit(z, (j + 1) as u64) ==> #[trigger] bit(z, j)),
    no_unwind
{
    let mut z = x;
    let mut fuel: u64 = 0;
    while fuel < 65
        invariant
            0 <= m <= 63, forall|j: u64| j < 64 ==> #[trigger] bit(any, j) ==> j < m,
            forall|j: u64| j < 64 && #[trigger] bit(z, j) ==> j <= m && s(j as int),
            forall|j: u64| j < 64 && #[trigger] bit(x, j) ==> bit(z, j),
            forall|j: int| 0 <= j < m && bit(any, j as u64) && s(j + 1) ==> #[trigger] s(j),
        decreases 65 - fuel,
    {
        let z2 = z | ((z >> 1u64) & any);
        proof {
            assert forall|j: u64| j < 64 implies #[trigger] bit(z2, j) == (bit(z, j) || (j < 63 && bit(any, j) && bit(z, (j + 1) as u64))) by {
                assert(((z | ((z >> 1u64) & any)) >> j) & 1u64 == 1u64 <==> (((z >> j) & 1u64 == 1u64)
                    || (j < 63 && ((any >> j) & 1u64 == 1u64) && ((z >> ((j + 1) as u64)) & 1u64 == 1u64)))) by (bit_vector)
                    requires j < 64;
            }
        }
        if z2 == z {
            proof {
                assert forall|j: u64| j < 63 && bit(any, j) && bit(z, (j + 1) as u64) implies #[trigger] bit(z, j) by {
                    assert(bit(z2, j));
                }
            }
            return Some(z);
        }
        proof {
            assert forall|j: u64| j < 64 && #[trigger] bit(z2, j) implies j <= m && s(j as int) by {
                if !bit(z, j) {
                    assert(bit(any, j) && bit(z, (j + 1) as u64));
                    assert(s((j + 1) as int));
                }
            }
        }
        z = z2;
        fuel = fuel + 1;
    }
    None
}

/// A closed state that is exactly the least fixpoint of `s(j) = base(j) || (%_j && s(j + 1))` is `s` itself.
proof fn lemma_closed(z: u64, x: u64, any: u64, s: spec_fn(int) -> bool, m: int, j: int)
    requires
        0 <= m <= 63, 0 <= j <= m,
        forall|q: u64| q < 64 ==> #[trigger] bit(any, q) ==> q < m,
        forall|q: u64| q < 64 && #[trigger] bit(z, q) ==> q <= m && s(q as int),
        forall|q: u64| q < 64 && #[trigger] bit(x, q) ==> bit(z, q),
        forall|q: u64| q < 63 && bit(any, q) && bit(z, (q + 1) as u64) ==> #[trigger] bit(z, q),
        forall|q: int| 0 <= q <= m ==> #[trigger] s(q) == (bit(x, q as u64) || (q < m && bit(any, q as u64) && s(q + 1))),
    ensures bit(z, j as u64) == s(j),
    decreases m - j,
{
    if j < m {
        lemma_closed(z, x, any, s, m, j + 1);
    }
    if s(j) {
        if !bit(x, j as u64) {
            assert(j < m && bit(any, j as u64) && s(j + 1));
            assert(bit(z, (j + 1) as u64));
            assert(bit(z, j as u64));
        }
    }
}

// ------------------------------------------------------------------------------------------------ characters

/// One step of `chars`.
pub proof fn lemma_chars_unfold(b: Seq<u8>)
    requires b.len() > 0,
    ensures chars(b) == (if is_cont(b.last()) && chars(b.drop_last()).len() > 0 {
            chars(b.drop_last()).drop_last().push(chars(b.drop_last()).last().push(b.last()))
        } else {
            chars(b.drop_last()).push(seq![b.last()])
        }),
{
}

pub proof fn lemma_chars_empty()
    ensures chars(Seq::<u8>::empty()) == Seq::<Seq<u8>>::empty(),
{
}

/// Characters of a concatenation split at a character start.
pub proof fn lemma_chars_append(b: Seq<u8>, d: Seq<u8>)
    requires d.len() == 0 || !is_cont(d[0]),
    ensures chars(b + d) == chars(b) + chars(d),
    decreases d.len(),
{
    if d.len() == 0 {
        assert(b + d =~= b);
        assert(chars(d) =~= Seq::<Seq<u8>>::empty());
        assert(chars(b) + chars(d) =~= chars(b));
    } else if d.len() == 1 {
        let bd = b + d;
        assert(bd.drop_last() =~= b);
        assert(bd.last() == d[0]);
        assert(d.drop_last() =~= Seq::<u8>::empty());
        lemma_chars_empty();
        lemma_chars_unfold(d);
        assert(chars(d) =~= seq![seq![d[0]]]);
        lemma_chars_unfold(bd);
        assert(chars(bd) =~= chars(b).push(seq![d[0]]));
        assert(chars(b) + chars(d) =~= chars(b).push(seq![d[0]]));
    } else {
        let d2 = d.drop_last();
        assert(d2[0] == d[0]);
        lemma_chars_append(b, d2);
        let bd = b + d;
        lemma_chars_unfold(bd);
        lemma_chars_unfold(d);
        assert(bd.drop_last() =~= b + d2);
        assert(bd.last() == d.last());
        lemma_chars_nonempty_len(d2);
        let cs = chars(b + d2);
        let cd2 = chars(d2);
        assert(cs == chars(b) + cd2);
        if is_cont(d.last()) {
            assert(cs.len() > 0);
            assert(chars(bd) == cs.drop_last().push(cs.last().push(d.last())));
            assert(chars(d) == cd2.drop_last().push(cd2.last().push(d.last())));
            assert(cs.drop_last() =~= chars(b) + cd2.drop_last());
            assert(cs.last() == cd2.last());
            assert(chars(bd) =~= chars(b) + chars(d));
        } else {
            assert(chars(bd) == cs.push(seq![d.last()]));
            assert(chars(d) == cd2.push(seq![d.last()]));
            assert(chars(bd) =~= chars(b) + chars(d));
        }
    }
}

/// A non-empty text has a character.
pub proof fn lemma_chars_nonempty_len(b: Seq<u8>)
    ensures b.len() > 0 ==> chars(b).len() > 0,
    decreases b.len(),
{
    if b.len() > 0 {
        lemma_chars_nonempty_len(b.drop_last());
    }
}

/// A non-empty text whose bytes after the first are continuation bytes is one character.
pub proof fn lemma_one_char(c: Seq<u8>)
    requires c.len() > 0, forall|i: int| 1 <= i < c.len() ==> #[trigger] is_cont(c[i]),
    ensures chars(c) == seq![c],
    decreases c.len(),
{
    lemma_chars_unfold(c);
    if c.len() == 1 {
        assert(c.drop_last() =~= Seq::<u8>::empty());
        lemma_chars_empty();
        assert(seq![c.last()] =~= c);
        assert(chars(c) =~= seq![c]);
    } else {
        let c2 = c.drop_last();
        assert forall|i: int| 1 <= i < c2.len() implies #[trigger] is_cont(c2[i]) by { assert(c2[i] == c[i]); }
        lemma_one_char(c2);
        assert(is_cont(c[c.len() - 1]));
        assert(c2.push(c.last()) =~= c);
        assert(chars(c) =~= seq![c]);
    }
}

// ------------------------------------------------------------------------------------------------ the run

/// The token mask of the multi-byte character `bytes[s..e]`: its entry among the wide characters, else none.
fn wide_mask(pr: &LikeProg, bytes: &[u8], s: usize, e: usize, Ghost(toks): Ghost<Seq<LikeTok>>) -> (lm: u64)
    requires s + 2 <= e <= bytes@.len(), prog_ok(*pr, toks),
    ensures forall|j: u64| j < 64 ==> #[trigger] bit(lm, j) == (j < pr.m && toks[j as int] == LikeTok::Lit(bytes@.subrange(s as int, e as int))),
    no_unwind
{
    let ghost c = bytes@.subrange(s as int, e as int);
    let mut q: usize = 0;
    while q < pr.wide.len()
        invariant
            q <= pr.wide@.len(), prog_ok(*pr, toks), s + 2 <= e <= bytes@.len(), c == bytes@.subrange(s as int, e as int),
            forall|x: int| 0 <= x < q ==> (#[trigger] pr.wide@[x])@ != c,
        decreases pr.wide@.len() - q,
    {
        let wq: &Vec<u8> = &pr.wide[q];
        if wq.len() == e - s {
            let mut i: usize = 0;
            while i < wq.len() && wq[i] == bytes[s + i]
                invariant i <= wq@.len(), wq@.len() == e - s, e <= bytes@.len(), forall|x: int| 0 <= x < i ==> #[trigger] wq@[x] == bytes@[s + x],
                decreases wq@.len() - i,
            {
                i = i + 1;
            }
            if i == wq.len() {
                proof {
                    assert forall|x: int| 0 <= x < c.len() implies #[trigger] wq@[x] == c[x] by { assert(c[x] == bytes@[s + x]); }
                    assert(wq@ =~= c);
                }
                return pr.wmask[q];
            }
            proof { assert(wq@[i as int] != c[i as int]); }
        }
        q = q + 1;
    }
    proof {
        assert forall|j: u64| j < 64 implies #[trigger] bit(0u64, j) == (j < pr.m && toks[j as int] == LikeTok::Lit(c)) by {
            lemma_bit_zero(j);
            if j < pr.m && toks[j as int] == LikeTok::Lit(c) {
                assert(toks[j as int] is Lit);
                assert(toks[j as int]->Lit_0.len() >= 2);
                let x = choose|x: int| 0 <= x < pr.wide@.len() && #[trigger] pr.wide@[x]@ == toks[j as int]->Lit_0;
                assert(pr.wide@[x]@ == c);
            }
        }
    }
    0
}

/// Whether the characters of `bytes[lo..hi]` match the tokens (`like_std`); `None` when a closure did not settle.
pub fn like_run(bytes: &[u8], lo: usize, hi: usize, pr: &LikeProg, Ghost(toks): Ghost<Seq<LikeTok>>) -> (r: Option<bool>)
    requires lo <= hi <= bytes@.len(), prog_ok(*pr, toks),
    ensures r matches Some(b) ==> b == like_std(chars(bytes@.subrange(lo as int, hi as int)), toks, 0, 0),
    no_unwind
{
    let m = pr.m;
    let any = pr.any;
    let one = pr.one;
    // the empty suffix: position m, closed over trailing `%`s
    let ghost s0 = |j: int| like_std(Seq::<Seq<u8>>::empty(), toks, 0, j);
    let x0: u64 = 1u64 << m;
    proof {
        assert forall|j: u64| j < 64 implies #[trigger] bit(x0, j) == (j == m) by {
            assert(((1u64 << m) >> j) & 1u64 == 1u64 <==> j == m) by (bit_vector) requires m <= 63, j < 64;
        }
        assert forall|j: int| 0 <= j <= m implies #[trigger] s0(j) == (bit(x0, j as u64) || (j < m && bit(any, j as u64) && s0(j + 1))) by {
            if j < m { assert(!(toks[j] is Dangling)); }
        }
        assert forall|j: int| 0 <= j < m && bit(any, j as u64) && s0(j + 1) implies #[trigger] s0(j) by {}
    }
    let mut st = match close(x0, any, Ghost(s0), Ghost(m as int)) { Some(z) => z, None => { return None; } };
    proof {
        assert forall|j: u64| j < 64 implies #[trigger] bit(st, j) == (j <= toks.len() && like_std(Seq::<Seq<u8>>::empty(), toks, 0, j as int)) by {
            if j <= m { lemma_closed(st, x0, any, s0, m as int, j as int); }
        }
        assert(bytes@.subrange(hi as int, hi as int) =~= Seq::<u8>::empty());
        assert(chars(Seq::<u8>::empty()) =~= Seq::<Seq<u8>>::empty());
    }
    let mut e = hi;
    while e > lo
        invariant
            lo <= e <= hi <= bytes@.len(), prog_ok(*pr, toks), m == pr.m, any == pr.any, one == pr.one,
            st_ok(st, chars(bytes@.subrange(e as int, hi as int)), toks),
            lo < e < hi ==> !is_cont(bytes@[e as int]),
        decreases e - lo,
    {
        // the character ending at e: back over continuation bytes
        let mut s = e - 1;
        while s > lo && bytes[s] >= 0x80u8 && bytes[s] < 0xC0u8
            invariant lo <= s < e <= bytes@.len(), forall|i: int| s < i < e ==> #[trigger] is_cont(bytes@[i]),
            decreases s - lo,
        {
            s = s - 1;
        }
        let ghost c = bytes@.subrange(s as int, e as int);
        let ghost y = chars(bytes@.subrange(e as int, hi as int));
        proof {
            assert forall|i: int| 1 <= i < c.len() implies #[trigger] is_cont(c[i]) by { assert(c[i] == bytes@[s + i]); }
            lemma_one_char(c);
            let d = bytes@.subrange(e as int, hi as int);
            assert(d.len() == 0 || d[0] == bytes@[e as int]);
            assert(d.len() == 0 || !is_cont(d[0]));
            lemma_chars_append(c, d);
            assert(c + d =~= bytes@.subrange(s as int, hi as int));
        }
        // the literal mask of this character: by its byte, or by its entry among the multi-byte characters
        let lm: u64 = if e - s == 1 { pr.lit[bytes[s] as usize] } else { wide_mask(pr, bytes, s, e, Ghost(toks)) };
        let x = ((st >> 1u64) & (lm | one)) | (st & any);
        let ghost sj = |j: int| like_std(seq![c] + y, toks, 0, j);
        proof {
            assert forall|j: u64| j < 64 implies #[trigger] bit(x, j) == (j < 63 && bit(st, (j + 1) as u64) && (bit(lm, j) || bit(one, j)) || bit(st, j) && bit(any, j)) by {
                assert((((((st >> 1u64) & (lm | one)) | (st & any)) >> j) & 1u64 == 1u64) <==> ((j < 63 && ((st >> ((j + 1) as u64)) & 1u64 == 1u64)
                    && (((lm >> j) & 1u64 == 1u64) || ((one >> j) & 1u64 == 1u64))) || (((st >> j) & 1u64 == 1u64) && ((any >> j) & 1u64 == 1u64))))
                    by (bit_vector) requires j < 64;
            }
            assert forall|j: u64| j < 64 implies #[trigger] bit(lm, j) == (j < m && toks[j as int] == LikeTok::Lit(c)) by {
                if e - s == 1 {
                    assert(c =~= seq![bytes@[s as int]]);
                    assert(bit(pr.lit@[bytes@[s as int] as int], j) == (j < m && toks[j as int] == LikeTok::Lit(seq![bytes@[s as int] as u8])));
                }
            }
            // the non-closure part is sound, and with the closure exact
            assert forall|j: int| 0 <= j <= m implies #[trigger] sj(j) == (bit(x, j as u64) || (j < m && bit(any, j as u64) && sj(j + 1))) by {
                if j < m {
                    assert(!(toks[j] is Dangling));
                    lemma_std_front(c, y, toks, j);
                } else {
                    lemma_chars_nonempty_len(c);
                    assert(!bit(lm, m) && !bit(one, m) && !bit(any, m));
                }
            }
            assert forall|j: u64| j < 64 && #[trigger] bit(x, j) implies j <= m && sj(j as int) by {
                if j > m { assert(!bit(any, j)); assert(!bit(lm, j) && !bit(one, j)); }
            }
            assert forall|j: int| 0 <= j < m && bit(any, j as u64) && sj(j + 1) implies #[trigger] sj(j) by {
                lemma_std_front(c, y, toks, j);
            }
        }
        let z = match close(x, any, Ghost(sj), Ghost(m as int)) { Some(z) => z, None => { return None; } };
        proof {
            assert forall|j: u64| j < 64 implies #[trigger] bit(z, j) == (j <= toks.len() && like_std(chars(bytes@.subrange(s as int, hi as int)), toks, 0, j as int)) by {
                if j <= m { lemma_closed(z, x, any, sj, m as int, j as int); }
            }
        }
        st = z;
        e = s;
    }
    proof {
        assert(e == lo);
        assert(bit(st, 0) == (0 <= toks.len() && like_std(chars(bytes@.subrange(lo as int, hi as int)), toks, 0, 0)));
        assert(((st & 1u64) == 1u64) == (((st >> 0u64) & 1u64) == 1u64)) by (bit_vector);
    }
    Some(st & 1 == 1)
}

// ------------------------------------------------------------------------------------------------ compile

/// A copy of the bytes `v`.
fn copy_bytes(v: &[u8]) -> (r: Vec<u8>)
    ensures r@ == v@,
{
    let mut r: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < v.len()
        invariant i <= v@.len(), r@ == v@.subrange(0, i as int),
        decreases v@.len() - i,
    {
        r.push(v[i]);
        i = i + 1;
        proof { assert(r@ =~= v@.subrange(0, i as int)); }
    }
    proof { assert(r@ =~= v@); }
    r
}

/// Whether the character `c` is the one byte `b`.
fn is_byte(c: &Vec<u8>, b: u8) -> (r: bool)
    ensures r == (c@ == seq![b]),
{
    let r = c.len() == 1 && c[0] == b;
    proof {
        if c@.len() == 1 && c@[0] == b { assert(c@ =~= seq![b]); }
        if c@ == seq![b] { assert(c@[0] == b); }
    }
    r
}

/// The tokens of a pattern with escape backslash, compiled (`None`: a dangling escape or more than 63 tokens).
pub fn compile(pat: &[u8]) -> (r: Option<LikeProg>)
    ensures r matches Some(pr) ==> prog_ok(pr, like_tokens(chars(pat@), Some(bslash()), 0)),
{
    let pv = copy_bytes(pat);
    let pcv = chars_exec(&pv);
    let n = pcv.len();
    let ghost pc = chars(pat@);
    proof { lemma_chars_nonempty(pat@); }
    let ghost esc = Some(bslash());
    let ghost all = like_tokens(pc, esc, 0);
    let mut kinds: Vec<u8> = Vec::new();
    let mut lits: Vec<Vec<u8>> = Vec::new();
    let ghost mut done: Seq<LikeTok> = Seq::empty();
    let mut k: usize = 0;
    while k < n
        invariant
            k <= n, n == pcv@.len(), view_chars(pcv@) == pc, pc.len() == n, esc == Some(bslash()),
            forall|q: int| 0 <= q < n ==> #[trigger] pc[q].len() > 0,
            kinds@.len() == lits@.len(), done.len() == kinds@.len(),
            forall|j: int| 0 <= j < done.len() ==> #[trigger] done[j] == tok_of(kinds@[j], lits@[j]@),
            forall|j: int| 0 <= j < done.len() ==> #[trigger] kinds@[j] <= 2 && (kinds@[j] == 0 ==> lits@[j]@.len() > 0),
            done + like_tokens(pc, esc, k as int) == all,
        decreases n - k,
    {
        let ch: &Vec<u8> = &pcv[k];
        proof { assert(pc[k as int] == ch@); }
        let ghost d0 = done;
        if is_byte(ch, 0x5Cu8) {
            if k + 1 >= n {
                return None;
            }
            kinds.push(0);
            lits.push(copy_bytes(pcv[k + 1].as_slice()));
            proof {
                assert(pc[k + 1] == pcv@[k + 1]@);
                done = d0.push(LikeTok::Lit(pc[k + 1]));
                assert(like_tokens(pc, esc, k as int) == seq![LikeTok::Lit(pc[k + 1])] + like_tokens(pc, esc, k + 2));
                assert(d0 + like_tokens(pc, esc, k as int) =~= done + like_tokens(pc, esc, k + 2));
            }
            k = k + 2;
        } else {
            if is_byte(ch, 0x25u8) {
                kinds.push(2);
                lits.push(Vec::new());
                proof { done = d0.push(LikeTok::Any); }
            } else if is_byte(ch, 0x5Fu8) {
                kinds.push(1);
                lits.push(Vec::new());
                proof { done = d0.push(LikeTok::One); }
            } else {
                kinds.push(0);
                lits.push(copy_bytes(ch.as_slice()));
                proof { done = d0.push(LikeTok::Lit(pc[k as int])); }
            }
            proof {
                assert(like_tokens(pc, esc, k as int) == seq![done.last()] + like_tokens(pc, esc, k + 1));
                assert(d0 + like_tokens(pc, esc, k as int) =~= done + like_tokens(pc, esc, k + 1));
            }
            k = k + 1;
        }
        proof {
            assert forall|j: int| 0 <= j < done.len() implies #[trigger] done[j] == tok_of(kinds@[j], lits@[j]@) by {
                if j < d0.len() { assert(done[j] == d0[j]); }
            }
            assert forall|j: int| 0 <= j < done.len() implies #[trigger] kinds@[j] <= 2 && (kinds@[j] == 0 ==> lits@[j]@.len() > 0) by {
                if j < d0.len() { assert(kinds@[j] == kinds@[j]); }
            }
        }
    }
    proof {
        assert(like_tokens(pc, esc, k as int) =~= Seq::<LikeTok>::empty());
        assert(done =~= all);
    }
    let m = kinds.len();
    if m > 63 {
        return None;
    }
    // the masks
    let mut lit: Vec<u64> = Vec::new();
    let mut q: usize = 0;
    while q < 256
        invariant q <= 256, lit@.len() == q, forall|b: int| 0 <= b < q ==> #[trigger] lit@[b] == 0u64,
        decreases 256 - q,
    {
        lit.push(0);
        q = q + 1;
    }
    let mut one: u64 = 0;
    let mut any: u64 = 0;
    let mut wide: Vec<Vec<u8>> = Vec::new();
    let mut wmask: Vec<u64> = Vec::new();
    proof {
        assert forall|b: int, j: u64| 0 <= b < 256 && j < 64 implies !#[trigger] bit(lit@[b], j) by { lemma_bit_zero(j); }
        lemma_bit_zero(0);
        assert forall|j: u64| j < 64 implies !#[trigger] bit(0u64, j) by { lemma_bit_zero(j); }
    }
    let mut j: usize = 0;
    while j < m
        invariant
            j <= m, m <= 63, m == kinds@.len(), kinds@.len() == lits@.len(), done == all, done.len() == m, lit@.len() == 256,
            forall|q: int| 0 <= q < done.len() ==> #[trigger] done[q] == tok_of(kinds@[q], lits@[q]@),
            forall|q: int| 0 <= q < done.len() ==> #[trigger] kinds@[q] <= 2 && (kinds@[q] == 0 ==> lits@[q]@.len() > 0),
            forall|b: int, jj: u64| 0 <= b < 256 && jj < 64 ==> #[trigger] bit(lit@[b], jj)
                == (jj < j && done[jj as int] == LikeTok::Lit(seq![b as u8])),
            forall|jj: u64| jj < 64 ==> #[trigger] bit(one, jj) == (jj < j && done[jj as int] is One),
            forall|jj: u64| jj < 64 ==> #[trigger] bit(any, jj) == (jj < j && done[jj as int] is Any),
            wmask@.len() == wide@.len(),
            forall|q: int| 0 <= q < wide@.len() ==> (#[trigger] wide@[q]@).len() >= 2,
            forall|q1: int, q2: int| 0 <= q1 < q2 < wide@.len() ==> wide@[q1]@ != wide@[q2]@,
            forall|q: int, jj: u64| 0 <= q < wide@.len() && jj < 64 ==> #[trigger] bit(wmask@[q], jj)
                == (jj < j && done[jj as int] == LikeTok::Lit(wide@[q]@)),
            forall|jj: int| 0 <= jj < j ==> (#[trigger] done[jj] is Lit && done[jj]->Lit_0.len() >= 2 ==>
                exists|q: int| 0 <= q < wide@.len() && #[trigger] wide@[q]@ == done[jj]->Lit_0),
        decreases m - j,
    {
        let kd = kinds[j];
        let jb = j as u64;
        proof { assert(done[j as int] == tok_of(kd, lits@[j as int]@)); }
        if kd == 0 && lits[j].len() == 1 {
            // a one-byte character: its byte's mask
            let b = lits[j][0] as usize;
            proof { assert(lits@[j as int]@ =~= seq![b as u8]); }
            let old = lit[b];
            proof { assert(!bit(old, jb)); }
            lit.set(b, old | (1u64 << jb));
            proof {
                assert forall|bb: int, jj: u64| 0 <= bb < 256 && jj < 64 implies #[trigger] bit(lit@[bb], jj)
                    == (jj < j + 1 && done[jj as int] == LikeTok::Lit(seq![bb as u8])) by {
                    if bb == b as int {
                        lemma_bit_set(old, 1, jb, jj);
                        assert((1u64 << jb) == (1u64 << jb));
                    } else if jj == jb {
                        if done[jj as int] == LikeTok::Lit(seq![bb as u8]) {
                            assert(seq![b as u8][0] == seq![bb as u8][0]);
                        }
                    }
                }
                assert forall|jj: u64| jj < 64 implies #[trigger] bit(one, jj) == (jj < j + 1 && done[jj as int] is One) by {}
                assert forall|jj: u64| jj < 64 implies #[trigger] bit(any, jj) == (jj < j + 1 && done[jj as int] is Any) by {}
                assert forall|q: int, jj: u64| 0 <= q < wide@.len() && jj < 64 implies #[trigger] bit(wmask@[q], jj)
                    == (jj < j + 1 && done[jj as int] == LikeTok::Lit(wide@[q]@)) by {
                    if jj == jb { assert(wide@[q]@.len() >= 2); assert(seq![b as u8].len() == 1); }
                }
                assert forall|jj: int| 0 <= jj < j + 1 implies (#[trigger] done[jj] is Lit && done[jj]->Lit_0.len() >= 2 ==>
                    exists|q: int| 0 <= q < wide@.len() && #[trigger] wide@[q]@ == done[jj]->Lit_0) by {}
            }
        } else if kd == 0 {
            // a multi-byte character: the mask of its entry, which is added when new
            let lj: &Vec<u8> = &lits[j];
            let ghost cj = lj@;
            proof { assert(cj.len() >= 2); assert(done[j as int] == LikeTok::Lit(cj)); }
            let mut q: usize = 0;
            let mut found: bool = false;
            while q < wide.len() && !found
                invariant
                    q <= wide@.len(), lj@ == cj,
                    !found ==> forall|x: int| 0 <= x < q ==> (#[trigger] wide@[x])@ != cj,
                    found ==> q < wide@.len() && wide@[q as int]@ == cj,
                decreases wide@.len() - q + (if found { 0int } else { 1int }),
            {
                if bytes_eq(&wide[q], lj) {
                    found = true;
                } else {
                    q = q + 1;
                }
            }
            let ghost w0 = wide@;
            let ghost m0 = wmask@;
            if found {
                let old = wmask[q];
                proof { assert(!bit(old, jb)); }
                wmask.set(q, old | (1u64 << jb));
                proof {
                    assert forall|x: int, jj: u64| 0 <= x < wide@.len() && jj < 64 implies #[trigger] bit(wmask@[x], jj)
                        == (jj < j + 1 && done[jj as int] == LikeTok::Lit(wide@[x]@)) by {
                        if x == q as int {
                            lemma_bit_set(old, 1, jb, jj);
                        } else if jj == jb {
                            assert(wide@[x]@ != wide@[q as int]@) by { if x < q { } else { } }
                        }
                    }
                }
            } else {
                wide.push(copy_bytes(lj.as_slice()));
                wmask.push(1u64 << jb);
                proof {
                    assert(wide@[w0.len() as int]@ == cj);
                    assert forall|x: int| 0 <= x < wide@.len() implies (#[trigger] wide@[x]@).len() >= 2 by {
                        if x < w0.len() { assert(wide@[x] == w0[x]); }
                    }
                    assert forall|q1: int, q2: int| 0 <= q1 < q2 < wide@.len() implies wide@[q1]@ != wide@[q2]@ by {
                        if q2 < w0.len() { assert(wide@[q1] == w0[q1] && wide@[q2] == w0[q2]); } else { assert(wide@[q1] == w0[q1]); }
                    }
                    assert forall|x: int, jj: u64| 0 <= x < wide@.len() && jj < 64 implies #[trigger] bit(wmask@[x], jj)
                        == (jj < j + 1 && done[jj as int] == LikeTok::Lit(wide@[x]@)) by {
                        if x == w0.len() as int {
                            lemma_bit_zero(jj);
                            lemma_bit_zero(jb);
                            lemma_bit_set(0u64, 1, jb, jj);
                            assert((0u64 | (1u64 << jb)) == (1u64 << jb)) by (bit_vector);
                            if jj < jb && done[jj as int] == LikeTok::Lit(cj) {
                                // an earlier token with this character would have its entry
                                let y = choose|y: int| 0 <= y < w0.len() && #[trigger] w0[y]@ == done[jj as int]->Lit_0;
                                assert(w0[y]@ == cj);
                            }
                        } else {
                            assert(wide@[x] == w0[x] && wmask@[x] == m0[x]);
                            if jj == jb { assert(w0[x]@ != cj); }
                        }
                    }
                }
            }
            proof {
                assert forall|bb: int, jj: u64| 0 <= bb < 256 && jj < 64 implies #[trigger] bit(lit@[bb], jj)
                    == (jj < j + 1 && done[jj as int] == LikeTok::Lit(seq![bb as u8])) by {
                    if jj == jb { assert(seq![bb as u8].len() == 1); }
                }
                assert forall|jj: u64| jj < 64 implies #[trigger] bit(one, jj) == (jj < j + 1 && done[jj as int] is One) by {}
                assert forall|jj: u64| jj < 64 implies #[trigger] bit(any, jj) == (jj < j + 1 && done[jj as int] is Any) by {}
                assert forall|jj: int| 0 <= jj < j + 1 implies (#[trigger] done[jj] is Lit && done[jj]->Lit_0.len() >= 2 ==>
                    exists|x: int| 0 <= x < wide@.len() && #[trigger] wide@[x]@ == done[jj]->Lit_0) by {
                    if jj == j as int {
                        if found { assert(wide@[q as int]@ == cj); } else { assert(wide@[w0.len() as int]@ == cj); }
                    } else if done[jj] is Lit && done[jj]->Lit_0.len() >= 2 {
                        let y = choose|y: int| 0 <= y < w0.len() && #[trigger] w0[y]@ == done[jj]->Lit_0;
                        assert(wide@[y] == w0[y]);
                    }
                }
            }
        } else if kd == 1 {
            let old = one;
            one = old | (1u64 << jb);
            proof {
                assert forall|jj: u64| jj < 64 implies #[trigger] bit(one, jj) == (jj < j + 1 && done[jj as int] is One) by {
                    lemma_bit_set(old, 1, jb, jj);
                }
                assert forall|bb: int, jj: u64| 0 <= bb < 256 && jj < 64 implies #[trigger] bit(lit@[bb], jj)
                    == (jj < j + 1 && done[jj as int] == LikeTok::Lit(seq![bb as u8])) by {}
                assert forall|jj: u64| jj < 64 implies #[trigger] bit(any, jj) == (jj < j + 1 && done[jj as int] is Any) by {}
                assert forall|x: int, jj: u64| 0 <= x < wide@.len() && jj < 64 implies #[trigger] bit(wmask@[x], jj)
                    == (jj < j + 1 && done[jj as int] == LikeTok::Lit(wide@[x]@)) by {}
                assert forall|jj: int| 0 <= jj < j + 1 implies (#[trigger] done[jj] is Lit && done[jj]->Lit_0.len() >= 2 ==>
                    exists|x: int| 0 <= x < wide@.len() && #[trigger] wide@[x]@ == done[jj]->Lit_0) by {}
            }
        } else {
            let old = any;
            any = old | (1u64 << jb);
            proof {
                assert forall|jj: u64| jj < 64 implies #[trigger] bit(any, jj) == (jj < j + 1 && done[jj as int] is Any) by {
                    lemma_bit_set(old, 1, jb, jj);
                }
                assert forall|bb: int, jj: u64| 0 <= bb < 256 && jj < 64 implies #[trigger] bit(lit@[bb], jj)
                    == (jj < j + 1 && done[jj as int] == LikeTok::Lit(seq![bb as u8])) by {}
                assert forall|jj: u64| jj < 64 implies #[trigger] bit(one, jj) == (jj < j + 1 && done[jj as int] is One) by {}
                assert forall|x: int, jj: u64| 0 <= x < wide@.len() && jj < 64 implies #[trigger] bit(wmask@[x], jj)
                    == (jj < j + 1 && done[jj as int] == LikeTok::Lit(wide@[x]@)) by {}
                assert forall|jj: int| 0 <= jj < j + 1 implies (#[trigger] done[jj] is Lit && done[jj]->Lit_0.len() >= 2 ==>
                    exists|x: int| 0 <= x < wide@.len() && #[trigger] wide@[x]@ == done[jj]->Lit_0) by {}
            }
        }
        j = j + 1;
    }
    proof {
        assert forall|q: int| 0 <= q < m implies !(#[trigger] all[q] is Dangling) by { assert(all[q] == tok_of(kinds@[q], lits@[q]@)); }
        assert forall|q: int| 0 <= q < m implies (#[trigger] all[q] is Lit ==> all[q]->Lit_0.len() >= 1
            && (all[q]->Lit_0.len() >= 2 ==> exists|x: int| 0 <= x < wide@.len() && #[trigger] wide@[x]@ == all[q]->Lit_0)) by {
            assert(all[q] == tok_of(kinds@[q], lits@[q]@));
        }
    }
    let pr = LikeProg { m: m as u64, lit, one, any, wide, wmask };
    proof {
        assert(all.len() == pr.m && pr.m <= 63 && pr.lit@.len() == 256);
        assert(no_dangling(all));
        assert forall|q: int| 0 <= q < pr.m implies (#[trigger] all[q] is Lit ==> all[q]->Lit_0.len() >= 1
            && (all[q]->Lit_0.len() >= 2 ==> exists|x: int| 0 <= x < pr.wide@.len() && #[trigger] pr.wide@[x]@ == all[q]->Lit_0)) by {
            assert(done[q] == tok_of(kinds@[q], lits@[q]@));
            assert(kinds@[q] <= 2 && (kinds@[q] == 0 ==> lits@[q]@.len() > 0));
            if done[q] is Lit && done[q]->Lit_0.len() >= 2 {
                let x = choose|x: int| 0 <= x < wide@.len() && #[trigger] wide@[x]@ == done[q]->Lit_0;
                assert(pr.wide@[x]@ == all[q]->Lit_0);
            }
        }
        assert(forall|b: int, jj: u64| 0 <= b < 256 && jj < 64 ==> #[trigger] bit(pr.lit@[b], jj)
            == (jj < pr.m && all[jj as int] == LikeTok::Lit(seq![b as u8])));
        assert(forall|jj: u64| jj < 64 ==> #[trigger] bit(pr.one, jj) == (jj < pr.m && all[jj as int] is One));
        assert(forall|jj: u64| jj < 64 ==> #[trigger] bit(pr.any, jj) == (jj < pr.m && all[jj as int] is Any));
        assert(pr.wmask@.len() == pr.wide@.len());
        assert(forall|q: int| 0 <= q < pr.wide@.len() ==> (#[trigger] pr.wide@[q]@).len() >= 2);
        assert(forall|q: int, jj: u64| 0 <= q < pr.wide@.len() && jj < 64 ==> #[trigger] bit(pr.wmask@[q], jj)
            == (jj < pr.m && all[jj as int] == LikeTok::Lit(pr.wide@[q]@)));
    }
    Some(pr)
}

/// The statement's `LIKE` (escape backslash) of a text is the standard meaning of the compiled tokens.
pub proof fn lemma_like_std(s: Seq<u8>, pat: Seq<u8>, toks: Seq<LikeTok>)
    requires toks == like_tokens(chars(pat), Some(bslash()), 0), no_dangling(toks),
    ensures like_value(Val::Text(s), Val::Text(pat), Val::Text(seq![92u8])) == Ok::<Val, SqlError>(Val::Bool(like_std(chars(s), toks, 0, 0))),
{
    let bs = seq![92u8];
    assert(ascii(bs)) by { assert forall|i: int| 0 <= i < bs.len() implies #[trigger] bs[i] < 0x80u8 by {} }
    lemma_chars_ascii(bs);
    assert(chars(bs) =~= seq![bslash()]);
    assert(escape_of(chars(bs)) == Some(bslash()));
    lemma_like_mt_std(chars(s), toks);
}

} // verus!
