//! `s LIKE p` (escape backslash) over characters for any pattern without a dangling escape and any text, by the
//! byte matchers of `like_dp`: each character gets a one-byte id (`cid`): a one-byte ASCII character is its own
//! byte, a character equal to entry `x` of the pattern's alphabet (its distinct other literal characters, at most
//! `MAX_ALPHA`) is `128 + x`, any other character is `NO_ID`. The pattern's tokens become codes over these ids
//! (`ctokens_ok`), a text becomes the ids of its characters (`translate`; an ASCII text is its own ids), and
//! standard matching of the ids is standard matching of the characters (`lemma_agree`), because two characters
//! with the same id are equal whenever one of them is a pattern literal (`lemma_cid_inj`).
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::chars::*;
use crate::spec::fns::like::*;
use crate::exec::chars::{chars_exec, view_chars};
use crate::exec::fns::like::{ETok, like_tokens_exec, view_toks, view_tok};
use crate::bridge::fns::like::{no_dangling, lemma_like_mt_std};
use crate::agent::common::like_suffix::{ascii, lemma_chars_ascii, backslash_char};
use crate::agent::common::like_dp::{CODE_ONE, CODE_ANY, tok_of, toks_of, achars};

verus! {

/// Most alphabet entries (ids `128 ..= 254`).
pub const MAX_ALPHA: usize = 127;
/// The id of a character that is no pattern literal.
pub const NO_ID: u8 = 255;

/// The id of `ch` from alphabet entry `x` on: `128 + ` the first entry equal to `ch`, else `NO_ID`.
pub open spec fn cid_from(alpha: Seq<Seq<u8>>, ch: Seq<u8>, x: int) -> u8
    decreases alpha.len() - x,
{
    if x < 0 || x >= alpha.len() || alpha.len() > MAX_ALPHA {
        NO_ID
    } else if alpha[x] == ch {
        (128 + x) as u8
    } else {
        cid_from(alpha, ch, x + 1)
    }
}

/// The id of character `ch`.
pub open spec fn cid(alpha: Seq<Seq<u8>>, ch: Seq<u8>) -> u8 {
    if ch.len() == 1 && ch[0] < 0x80u8 { ch[0] } else { cid_from(alpha, ch, 0) }
}

/// The ids of characters `cs`.
pub open spec fn ids_of(alpha: Seq<Seq<u8>>, cs: Seq<Seq<u8>>) -> Seq<u8> {
    Seq::new(cs.len(), |i: int| cid(alpha, cs[i]))
}

/// Code `c` stands for token `t`: `%`, `_`, or a literal character whose id is not `NO_ID`.
pub open spec fn tok_rel(alpha: Seq<Seq<u8>>, t: LikeTok, c: u16) -> bool {
    match t {
        LikeTok::Any => c == CODE_ANY,
        LikeTok::One => c == CODE_ONE,
        LikeTok::Lit(ch) => c < 256 && c as u8 == cid(alpha, ch) && cid(alpha, ch) != NO_ID,
        LikeTok::Dangling => false,
    }
}

pub open spec fn toks_rel(alpha: Seq<Seq<u8>>, p: Seq<LikeTok>, codes: Seq<u16>) -> bool {
    &&& p.len() == codes.len()
    &&& alpha.len() <= MAX_ALPHA
    &&& forall|j: int| 0 <= j < p.len() ==> tok_rel(alpha, #[trigger] p[j], codes[j])
}

/// `codes` over the ids of `alpha` are the tokens of `pat` (escape backslash), none a dangling escape.
pub open spec fn ctokens_ok(pat: Seq<u8>, alpha: Seq<Seq<u8>>, codes: Seq<u16>) -> bool {
    &&& toks_rel(alpha, like_tokens(chars(pat), Some(backslash_char()), 0), codes)
    &&& forall|j: int| 0 <= j < codes.len() ==> #[trigger] codes[j] <= CODE_ANY
}

/// A found id names an alphabet entry equal to the character.
proof fn lemma_cid_from_found(alpha: Seq<Seq<u8>>, ch: Seq<u8>, x: int)
    requires 0 <= x, alpha.len() <= MAX_ALPHA,
    ensures
        cid_from(alpha, ch, x) != NO_ID ==> 128 <= cid_from(alpha, ch, x) && cid_from(alpha, ch, x) - 128 < alpha.len()
            && alpha[cid_from(alpha, ch, x) - 128] == ch,
    decreases alpha.len() - x,
{
    if x < alpha.len() && alpha[x] != ch {
        lemma_cid_from_found(alpha, ch, x + 1);
    }
}

/// Two characters with the same id are equal when the id is not `NO_ID`.
pub proof fn lemma_cid_inj(alpha: Seq<Seq<u8>>, a: Seq<u8>, b: Seq<u8>)
    requires alpha.len() <= MAX_ALPHA, cid(alpha, b) != NO_ID, cid(alpha, a) == cid(alpha, b),
    ensures a == b,
{
    lemma_cid_from_found(alpha, a, 0);
    lemma_cid_from_found(alpha, b, 0);
    if b.len() == 1 && b[0] < 0x80u8 {
        if a.len() == 1 && a[0] < 0x80u8 {
            assert(a =~= b);
        }
    }
}

/// Appending an entry keeps every found id and gives the new entry's character the next id.
proof fn lemma_cid_push(alpha: Seq<Seq<u8>>, y: Seq<u8>, ch: Seq<u8>, x: int)
    requires alpha.len() < MAX_ALPHA, 0 <= x <= alpha.len(),
    ensures
        cid_from(alpha.push(y), ch, x) == if cid_from(alpha, ch, x) != NO_ID { cid_from(alpha, ch, x) }
            else if y == ch { (128 + alpha.len()) as u8 } else { NO_ID },
    decreases alpha.len() - x,
{
    let a2 = alpha.push(y);
    if x < alpha.len() {
        assert(a2[x] == alpha[x]);
        if alpha[x] != ch {
            lemma_cid_push(alpha, y, ch, x + 1);
        }
    } else {
        assert(a2[x] == y);
        if y != ch {
            assert(cid_from(a2, ch, x + 1) == NO_ID);
        }
    }
}

/// Standard matching of the characters is standard matching of their ids.
pub proof fn lemma_agree(t: Seq<Seq<u8>>, p: Seq<LikeTok>, alpha: Seq<Seq<u8>>, codes: Seq<u16>, i: int, j: int)
    requires toks_rel(alpha, p, codes),
    ensures like_std(t, p, i, j) == like_std(achars(ids_of(alpha, t)), toks_of(codes), i, j),
    decreases (t.len() - i) + (p.len() - j),
{
    let t2 = achars(ids_of(alpha, t));
    let p2 = toks_of(codes);
    assert(t2.len() == t.len() && p2.len() == p.len());
    if i < 0 || i > t.len() || j < 0 || j >= p.len() {
    } else {
        assert(p2[j] == tok_of(codes[j]));
        assert(tok_rel(alpha, p[j], codes[j]));
        match p[j] {
            LikeTok::Lit(c) => {
                if i < t.len() {
                    lemma_agree(t, p, alpha, codes, i + 1, j + 1);
                    let a = cid(alpha, t[i]);
                    assert(t2[i] == seq![a]);
                    assert(p2[j] == LikeTok::Lit(seq![codes[j] as u8]));
                    assert((seq![a] == seq![codes[j] as u8]) == (a == codes[j] as u8)) by {
                        if seq![a] == seq![codes[j] as u8] { assert(seq![a][0] == seq![codes[j] as u8][0]); }
                    }
                    if a == codes[j] as u8 {
                        lemma_cid_inj(alpha, t[i], c);
                    }
                }
            },
            LikeTok::One => {
                if i < t.len() {
                    lemma_agree(t, p, alpha, codes, i + 1, j + 1);
                }
            },
            LikeTok::Any => {
                lemma_agree(t, p, alpha, codes, i, j + 1);
                if i < t.len() {
                    lemma_agree(t, p, alpha, codes, i + 1, j);
                }
            },
            LikeTok::Dangling => {},
        }
    }
}

/// `s LIKE pat` is standard matching of the ids of `s`'s characters against `codes`, and never an error.
pub proof fn lemma_like_chars(s: Seq<u8>, pat: Seq<u8>, alpha: Seq<Seq<u8>>, codes: Seq<u16>)
    requires ctokens_ok(pat, alpha, codes),
    ensures
        like_value(Val::Text(s), Val::Text(pat), Val::Text(seq![92u8]))
            == Ok::<Val, SqlError>(Val::Bool(like_std(achars(ids_of(alpha, chars(s))), toks_of(codes), 0, 0))),
{
    let bs = seq![92u8];
    assert(ascii(bs)) by { assert forall|i: int| 0 <= i < bs.len() implies #[trigger] bs[i] < 0x80u8 by {} }
    lemma_chars_ascii(bs);
    let ec = chars(bs);
    assert(ec =~= seq![seq![92u8]]);
    assert(escape_of(ec) == Some(backslash_char()));
    let p = like_tokens(chars(pat), Some(backslash_char()), 0);
    assert(no_dangling(p)) by {
        assert forall|k: int| 0 <= k < p.len() implies !(#[trigger] p[k] is Dangling) by {
            assert(tok_rel(alpha, p[k], codes[k]));
        }
    }
    lemma_like_mt_std(chars(s), p);
    lemma_agree(chars(s), p, alpha, codes, 0, 0);
}

/// The ids of an ASCII text are its bytes.
pub proof fn lemma_ids_ascii(alpha: Seq<Seq<u8>>, s: Seq<u8>)
    requires ascii(s),
    ensures ids_of(alpha, chars(s)) == s,
{
    lemma_chars_ascii(s);
    let cs = chars(s);
    assert forall|i: int| 0 <= i < s.len() implies #[trigger] ids_of(alpha, cs)[i] == s[i] by {
        assert(cs[i] == seq![s[i]]);
    }
    assert(ids_of(alpha, cs) =~= s);
}

/// Whether `a == tb[s..e]`.
fn slice_eq(a: &Vec<u8>, tb: &[u8], s: usize, e: usize) -> (r: bool)
    requires s <= e <= tb@.len(),
    ensures r == (a@ == tb@.subrange(s as int, e as int)),
{
    let n = e - s;
    if a.len() != n {
        return false;
    }
    let mut i: usize = 0;
    while i < n
        invariant
            n == e - s, s <= e <= tb@.len(), a@.len() == n,
            i <= n,
            forall|q: int| 0 <= q < i ==> a@[q] == tb@[s + q],
        decreases n - i,
    {
        if a[i] != tb[s + i] {
            assert(a@[i as int] != tb@.subrange(s as int, e as int)[i as int]);
            return false;
        }
        i = i + 1;
    }
    assert(a@ =~= tb@.subrange(s as int, e as int));
    true
}

/// The id of the character `tb[s..e]`.
pub fn char_id(alpha: &Vec<Vec<u8>>, tb: &[u8], s: usize, e: usize) -> (r: u8)
    requires s <= e <= tb@.len(), alpha@.len() <= MAX_ALPHA,
    ensures r == cid(view_chars(alpha@), tb@.subrange(s as int, e as int)),
{
    let ghost av = view_chars(alpha@);
    let ghost ch = tb@.subrange(s as int, e as int);
    if e - s == 1 && tb[s] < 0x80u8 {
        assert(ch.len() == 1 && ch[0] == tb@[s as int]);
        return tb[s];
    }
    assert(!(ch.len() == 1 && ch[0] < 0x80u8));
    let mut x: usize = 0;
    while x < alpha.len()
        invariant
            av == view_chars(alpha@), ch == tb@.subrange(s as int, e as int),
            s <= e <= tb@.len(), alpha@.len() <= MAX_ALPHA,
            x <= alpha@.len(),
            !(ch.len() == 1 && ch[0] < 0x80u8),
            cid_from(av, ch, 0) == cid_from(av, ch, x as int),
        decreases alpha@.len() - x,
    {
        assert(av[x as int] == alpha@[x as int]@);
        if slice_eq(&alpha[x], tb, s, e) {
            assert(av[x as int] == ch);
            assert(cid_from(av, ch, x as int) == (128 + x) as u8);
            return (128 + x) as u8;
        }
        x = x + 1;
    }
    NO_ID
}

/// Appends to the empty `out` the ids of the characters of `tb[from..to]` (any bytes).
pub fn translate(alpha: &Vec<Vec<u8>>, tb: &[u8], from: usize, to: usize, out: &mut Vec<u8>)
    requires from <= to <= tb@.len(), alpha@.len() <= MAX_ALPHA, old(out)@.len() == 0,
    ensures final(out)@ == ids_of(view_chars(alpha@), chars(tb@.subrange(from as int, to as int))),
{
    let ghost av = view_chars(alpha@);
    if from == to {
        assert(tb@.subrange(from as int, to as int) =~= Seq::<u8>::empty());
        assert(ids_of(av, chars(Seq::<u8>::empty())) =~= out@);
        return;
    }
    // The first byte starts the first character.
    let ghost b1 = tb@.subrange(from as int, from + 1);
    assert(b1.drop_last() =~= Seq::<u8>::empty());
    assert(chars(Seq::<u8>::empty()) =~= Seq::<Seq<u8>>::empty());
    assert(b1.last() == tb@[from as int]);
    assert(chars(b1) =~= seq![seq![tb@[from as int]]]);
    let ghost mut done: Seq<Seq<u8>> = Seq::empty();
    let mut cs = from;
    let mut q = from + 1;
    proof {
        assert(tb@.subrange(cs as int, q as int) =~= seq![tb@[from as int]]);
        assert(chars(tb@.subrange(from as int, q as int)) =~= done.push(tb@.subrange(cs as int, q as int)));
        assert(out@ =~= ids_of(av, done));
    }
    while q < to
        invariant
            av == view_chars(alpha@), alpha@.len() <= MAX_ALPHA,
            from <= cs < q <= to <= tb@.len(),
            chars(tb@.subrange(from as int, q as int)) == done.push(tb@.subrange(cs as int, q as int)),
            out@ == ids_of(av, done),
        decreases to - q,
    {
        let x = tb[q];
        let ghost b = tb@.subrange(from as int, q + 1);
        let ghost cur = tb@.subrange(cs as int, q as int);
        proof {
            assert(b.drop_last() =~= tb@.subrange(from as int, q as int));
            assert(b.last() == x);
        }
        if 0x80u8 <= x && x < 0xC0u8 {
            proof {
                let c0 = done.push(cur);
                assert(c0.drop_last() =~= done);
                assert(cur.push(x) =~= tb@.subrange(cs as int, q + 1));
                assert(chars(b) == c0.drop_last().push(c0.last().push(x)));
            }
        } else {
            let id = char_id(alpha, tb, cs, q);
            let ghost o0 = out@;
            out.push(id);
            proof {
                assert(chars(b) == done.push(cur).push(seq![x]));
                assert(seq![x] =~= tb@.subrange(q as int, q + 1));
                assert(out@ =~= ids_of(av, done.push(cur)));
                done = done.push(cur);
            }
            cs = q;
        }
        q = q + 1;
    }
    let id = char_id(alpha, tb, cs, to);
    out.push(id);
    proof {
        assert(out@ =~= ids_of(av, done.push(tb@.subrange(cs as int, to as int))));
    }
}

/// The codes and the alphabet of `pat`, or `None` when it has a dangling escape or more than `MAX_ALPHA`
/// distinct literal characters that are not one ASCII byte.
pub fn tokenize_chars(pat: &[u8]) -> (r: Option<(Vec<u16>, Vec<Vec<u8>>)>)
    ensures
        r matches Some((codes, alpha)) ==> ctokens_ok(pat@, view_chars(alpha@), codes@) && alpha@.len() <= MAX_ALPHA,
{
    let mut pv: Vec<u8> = Vec::with_capacity(pat.len());
    let mut i: usize = 0;
    while i < pat.len()
        invariant i <= pat@.len(), pv@ == pat@.subrange(0, i as int),
        decreases pat@.len() - i,
    {
        pv.push(pat[i]);
        proof { assert(pv@ =~= pat@.subrange(0, i + 1)); }
        i = i + 1;
    }
    assert(pv@ =~= pat@);
    let pc = chars_exec(&pv);
    let mut ev: Vec<u8> = Vec::new();
    ev.push(92u8);
    assert(ev@ =~= backslash_char());
    let esc: Option<Vec<u8>> = Some(ev);
    let toks = like_tokens_exec(&pc, &esc);
    let ghost p = like_tokens(chars(pat@), Some(backslash_char()), 0);
    assert(view_toks(toks@) == p);
    let mut alpha: Vec<Vec<u8>> = Vec::new();
    let mut codes: Vec<u16> = Vec::new();
    let mut j: usize = 0;
    while j < toks.len()
        invariant
            view_toks(toks@) == p,
            j <= toks@.len(),
            codes@.len() == j,
            alpha@.len() <= MAX_ALPHA,
            forall|k: int| 0 <= k < j ==> tok_rel(view_chars(alpha@), #[trigger] p[k], codes@[k]),
            forall|k: int| 0 <= k < j ==> #[trigger] codes@[k] <= CODE_ANY,
        decreases toks@.len() - j,
    {
        assert(p[j as int] == view_tok(toks@[j as int]));
        let code: u16 = match &toks[j] {
            ETok::Any => CODE_ANY,
            ETok::One => CODE_ONE,
            ETok::Dangling => { return None; },
            ETok::Lit(ch) => {
                let chs = ch.as_slice();
                assert(chs@.subrange(0, chs@.len() as int) =~= ch@);
                let id = char_id(&alpha, chs, 0, ch.len());
                if id != NO_ID {
                    id as u16
                } else {
                    if alpha.len() >= MAX_ALPHA {
                        return None;
                    }
                    let ghost a0 = view_chars(alpha@);
                    let n0 = alpha.len();
                    alpha.push(ch.clone());
                    proof {
                        let a1 = view_chars(alpha@);
                        assert(a1 =~= a0.push(ch@));
                        lemma_cid_push(a0, ch@, ch@, 0);
                        assert forall|k: int| 0 <= k < j implies tok_rel(a1, #[trigger] p[k], codes@[k]) by {
                            assert(tok_rel(a0, p[k], codes@[k]));
                            match p[k] {
                                LikeTok::Lit(c2) => { lemma_cid_push(a0, ch@, c2, 0); },
                                _ => {},
                            }
                        }
                    }
                    (128 + n0) as u16
                }
            },
        };
        codes.push(code);
        j = j + 1;
    }
    proof {
        assert(p.len() == toks@.len());
        assert(toks_rel(view_chars(alpha@), p, codes@));
    }
    Some((codes, alpha))
}

} // verus!
