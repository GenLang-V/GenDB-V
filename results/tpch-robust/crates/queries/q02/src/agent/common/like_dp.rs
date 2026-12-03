//! `s LIKE p` (escape backslash) for any ASCII pattern without a dangling escape, on ASCII text, without
//! allocation: the pattern is read once into token codes (`tokenize`; a byte is a literal, `CODE_ONE` is `_`,
//! `CODE_ANY` is `%`), and each text is matched by dynamic programming over (text position, token) in two rows
//! of `m + 1` flags (`dp_match`, standard matching `like_std`). Without a dangling escape PostgreSQL's matcher
//! never raises and agrees with standard matching (`lemma_like_general`), so the value is `Ok(Bool(..))` for
//! every text.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::chars::*;
use crate::spec::fns::like::*;
use crate::bridge::fns::like::{no_dangling, lemma_like_mt_std};
use crate::agent::common::like_suffix::{ascii, lemma_chars_ascii, backslash_char};

verus! {

/// Token code of `_`.
pub const CODE_ONE: u16 = 256;
/// Token code of `%`.
pub const CODE_ANY: u16 = 257;

/// The token of a code: a byte is the literal character of that byte.
pub open spec fn tok_of(c: u16) -> LikeTok {
    if c < 256 { LikeTok::Lit(seq![c as u8]) } else if c == CODE_ONE { LikeTok::One } else { LikeTok::Any }
}

pub open spec fn toks_of(codes: Seq<u16>) -> Seq<LikeTok> {
    Seq::new(codes.len(), |j: int| tok_of(codes[j]))
}

/// The characters of ASCII bytes: one per byte.
pub open spec fn achars(b: Seq<u8>) -> Seq<Seq<u8>> {
    Seq::new(b.len(), |i: int| seq![b[i]])
}

/// `codes` are the tokens of the ASCII pattern `pat` (escape backslash) and none is a dangling escape.
pub open spec fn tokens_ok(pat: Seq<u8>, codes: Seq<u16>) -> bool {
    &&& ascii(pat)
    &&& toks_of(codes) == like_tokens(chars(pat), Some(backslash_char()), 0)
    &&& forall|j: int| 0 <= j < codes.len() ==> #[trigger] codes[j] <= CODE_ANY
}

/// One-byte sequences are equal exactly when their bytes are.
proof fn lemma_seq1(a: u8, b: u8)
    ensures (seq![a] == seq![b]) == (a == b),
{
    if seq![a] == seq![b] {
        assert(seq![a][0] == a);
        assert(seq![b][0] == b);
    }
}

/// The token codes of `pat`, or `None` when it is not ASCII or ends in a dangling escape.
pub fn tokenize(pat: &[u8]) -> (r: Option<Vec<u16>>)
    ensures r matches Some(codes) ==> tokens_ok(pat@, codes@),
{
    let n = pat.len();
    let mut i: usize = 0;
    while i < n
        invariant n == pat@.len(), i <= n, forall|q: int| 0 <= q < i ==> #[trigger] pat@[q] < 0x80u8,
        decreases n - i,
    {
        if pat[i] >= 0x80u8 {
            return None;
        }
        i = i + 1;
    }
    proof { lemma_chars_ascii(pat@); }
    let ghost pc = chars(pat@);
    let ghost esc = Some(backslash_char());
    assert(pc.len() == n);
    let mut codes: Vec<u16> = Vec::new();
    let mut k: usize = 0;
    while k < n
        invariant
            n == pat@.len(), k <= n,
            ascii(pat@),
            pc == chars(pat@),
            pc == Seq::new(pat@.len(), |q: int| seq![pat@[q]]),
            esc == Some(backslash_char()),
            like_tokens(pc, esc, 0) == toks_of(codes@) + like_tokens(pc, esc, k as int),
            forall|j: int| 0 <= j < codes@.len() ==> #[trigger] codes@[j] <= CODE_ANY,
        decreases n - k,
    {
        let b = pat[k];
        let ghost c0 = codes@;
        proof {
            assert(pc[k as int] == seq![b]);
            lemma_seq1(b, 0x5Cu8);
            lemma_seq1(b, 0x25u8);
            lemma_seq1(b, 0x5Fu8);
            assert(backslash_char() == seq![0x5Cu8]);
            assert(pct() == seq![0x25u8]);
            assert(underscore() == seq![0x5Fu8]);
        }
        if b == 0x5Cu8 {
            if k + 1 >= n {
                return None;
            }
            let b2 = pat[k + 1];
            codes.push(b2 as u16);
            proof {
                assert(pc[k + 1] == seq![b2]);
                assert(tok_of(b2 as u16) == LikeTok::Lit(seq![b2]));
                assert(like_tokens(pc, esc, k as int) == seq![LikeTok::Lit(pc[k + 1])] + like_tokens(pc, esc, k + 2));
                assert(toks_of(codes@) =~= toks_of(c0).push(LikeTok::Lit(pc[k + 1])));
                assert(toks_of(c0) + like_tokens(pc, esc, k as int) =~= toks_of(codes@) + like_tokens(pc, esc, k + 2));
            }
            k = k + 2;
        } else {
            let code: u16 = if b == 0x25u8 { CODE_ANY } else if b == 0x5Fu8 { CODE_ONE } else { b as u16 };
            codes.push(code);
            proof {
                let t = if b == 0x25u8 { LikeTok::Any } else if b == 0x5Fu8 { LikeTok::One } else { LikeTok::Lit(pc[k as int]) };
                assert(tok_of(code) == t);
                assert(like_tokens(pc, esc, k as int) == seq![t] + like_tokens(pc, esc, k + 1));
                assert(toks_of(codes@) =~= toks_of(c0).push(t));
                assert(toks_of(c0) + like_tokens(pc, esc, k as int) =~= toks_of(codes@) + like_tokens(pc, esc, k + 1));
            }
            k = k + 1;
        }
    }
    proof {
        assert(like_tokens(pc, esc, k as int) == Seq::<LikeTok>::empty());
        assert(toks_of(codes@) + Seq::<LikeTok>::empty() =~= toks_of(codes@));
    }
    Some(codes)
}

/// Whether text bytes `tb[s..e]` (ASCII) match the tokens of `codes` (standard matching). `d` and `w` are
/// scratch rows of `m + 1` flags.
pub fn dp_match(tb: &[u8], s: usize, e: usize, codes: &Vec<u16>, m: usize, d: &mut Vec<bool>, w: &mut Vec<bool>) -> (r: bool)
    requires
        s <= e <= tb@.len(),
        codes@.len() == m,
        old(d)@.len() == m + 1,
        old(w)@.len() == m + 1,
        forall|j: int| 0 <= j < m ==> #[trigger] codes@[j] <= CODE_ANY,
    ensures
        final(d)@.len() == m + 1,
        final(w)@.len() == m + 1,
        r == like_std(achars(tb@.subrange(s as int, e as int)), toks_of(codes@), 0, 0),
    no_unwind
{
    let ghost t = achars(tb@.subrange(s as int, e as int));
    let ghost p = toks_of(codes@);
    let n = e - s;
    assert(t.len() == n && p.len() == m);
    // Row n: only a run of `%` matches the empty rest.
    d[m] = true;
    let mut j = m;
    while j > 0
        invariant
            t == achars(tb@.subrange(s as int, e as int)), p == toks_of(codes@),
            t.len() == n, p.len() == m, n == e - s, s <= e <= tb@.len(),
            codes@.len() == m, d@.len() == m + 1, w@.len() == m + 1,
            forall|j: int| 0 <= j < m ==> #[trigger] codes@[j] <= CODE_ANY,
            j <= m,
            forall|q: int| j <= q <= m ==> #[trigger] d@[q] == like_std(t, p, n as int, q),
        decreases j,
    {
        j = j - 1;
        let c = codes[j];
        let v = c == CODE_ANY && d[j + 1];
        d[j] = v;
        proof {
            assert(p[j as int] == tok_of(c));
            assert(like_std(t, p, n as int, j as int) == v);
        }
    }
    // Rows n-1 down to 0.
    let mut i = n;
    while i > 0
        invariant
            t == achars(tb@.subrange(s as int, e as int)), p == toks_of(codes@),
            t.len() == n, p.len() == m, n == e - s, s <= e <= tb@.len(),
            codes@.len() == m, d@.len() == m + 1, w@.len() == m + 1,
            i <= n,
            forall|j: int| 0 <= j < m ==> #[trigger] codes@[j] <= CODE_ANY,
            forall|q: int| 0 <= q <= m ==> #[trigger] d@[q] == like_std(t, p, i as int, q),
        decreases i,
    {
        let ip = i - 1;
        let ch = tb[s + ip];
        proof { assert(t[ip as int] == seq![ch]); }
        w[m] = false;
        let mut j = m;
        while j > 0
            invariant
                t == achars(tb@.subrange(s as int, e as int)), p == toks_of(codes@),
                t.len() == n, p.len() == m, n == e - s, s <= e <= tb@.len(),
                codes@.len() == m, d@.len() == m + 1, w@.len() == m + 1,
                ip < n, i == ip + 1,
                t[ip as int] == seq![ch],
                forall|j: int| 0 <= j < m ==> #[trigger] codes@[j] <= CODE_ANY,
                forall|q: int| 0 <= q <= m ==> #[trigger] d@[q] == like_std(t, p, i as int, q),
                j <= m,
                forall|q: int| j <= q <= m ==> #[trigger] w@[q] == like_std(t, p, ip as int, q),
            decreases j,
        {
            j = j - 1;
            let c = codes[j];
            let v = if c == CODE_ANY {
                w[j + 1] || d[j]
            } else if c == CODE_ONE {
                d[j + 1]
            } else {
                ch as u16 == c && d[j + 1]
            };
            w[j] = v;
            proof {
                assert(p[j as int] == tok_of(c));
                if c < 256 {
                    lemma_seq1(ch, c as u8);
                    assert((ch as u16 == c) == (ch == c as u8));
                }
                assert(like_std(t, p, ip as int, j as int) == v);
            }
        }
        // The new row becomes the current one.
        let dl = d.len();
        let mut q: usize = 0;
        while q < dl
            invariant
                d@.len() == m + 1, w@.len() == m + 1, dl == m + 1,
                q <= m + 1,
                forall|x: int| 0 <= x < q ==> #[trigger] d@[x] == w@[x],
            decreases m + 1 - q,
        {
            let x = w[q];
            d[q] = x;
            q = q + 1;
        }
        proof {
            assert forall|x: int| 0 <= x <= m implies #[trigger] d@[x] == like_std(t, p, ip as int, x) by {
                assert(d@[x] == w@[x]);
            }
        }
        i = ip;
    }
    d[0]
}

// ------------------------------------------------------------------------------------------ bit-parallel matcher

/// Bit `j` of `x`.
pub open spec fn bit(x: u64, j: int) -> bool {
    (x >> (j as u64)) & 1u64 == 1u64
}

/// Token code `c` accepts byte `b` in one step (a literal `b` or `_`).
pub open spec fn accepts(c: u16, b: u8) -> bool {
    (c < 256 && c as u8 == b) || c == CODE_ONE
}

proof fn lemma_bit_and(x: u64, y: u64, j: u64)
    requires j < 64,
    ensures ((x & y) >> j) & 1u64 == 1u64 <==> ((x >> j) & 1u64 == 1u64 && (y >> j) & 1u64 == 1u64),
{
    assert(((x & y) >> j) & 1u64 == 1u64 <==> ((x >> j) & 1u64 == 1u64 && (y >> j) & 1u64 == 1u64)) by (bit_vector) requires j < 64;
}

proof fn lemma_bit_or(x: u64, y: u64, j: u64)
    requires j < 64,
    ensures ((x | y) >> j) & 1u64 == 1u64 <==> ((x >> j) & 1u64 == 1u64 || (y >> j) & 1u64 == 1u64),
{
    assert(((x | y) >> j) & 1u64 == 1u64 <==> ((x >> j) & 1u64 == 1u64 || (y >> j) & 1u64 == 1u64)) by (bit_vector) requires j < 64;
}

proof fn lemma_bit_shr1(x: u64, j: u64)
    requires j < 63,
    ensures ((x >> 1u64) >> j) & 1u64 == 1u64 <==> (x >> (j + 1) as u64) & 1u64 == 1u64,
{
    assert(((x >> 1u64) >> j) & 1u64 == 1u64 <==> (x >> (j + 1) as u64) & 1u64 == 1u64) by (bit_vector) requires j < 63;
}

proof fn lemma_bit_shr1_top(x: u64)
    ensures !(((x >> 1u64) >> 63u64) & 1u64 == 1u64),
{
    assert(!(((x >> 1u64) >> 63u64) & 1u64 == 1u64)) by (bit_vector);
}

proof fn lemma_bit_one(a: u64, j: u64)
    requires a < 64, j < 64,
    ensures ((1u64 << a) >> j) & 1u64 == 1u64 <==> a == j,
{
    assert(((1u64 << a) >> j) & 1u64 == 1u64 <==> a == j) by (bit_vector) requires a < 64, j < 64;
}

proof fn lemma_bit_zero(j: u64)
    requires j < 64,
    ensures !((0u64 >> j) & 1u64 == 1u64),
{
    assert(!((0u64 >> j) & 1u64 == 1u64)) by (bit_vector) requires j < 64;
}

/// `x` with bit `a` set: bit `j` is set exactly when `j == a` or it was.
proof fn lemma_set(x: u64, a: u64)
    requires a < 64,
    ensures forall|j: int| 0 <= j < 64 ==> #[trigger] bit(x | (1u64 << a), j) == (j == a || bit(x, j)),
{
    assert forall|j: int| 0 <= j < 64 implies #[trigger] bit(x | (1u64 << a), j) == (j == a || bit(x, j)) by {
        let jj = j as u64;
        lemma_bit_or(x, 1u64 << a, jj);
        lemma_bit_one(a, jj);
    }
}

/// The branch-free update of `propagate`: bit `a` is set when bit `a + 1` is.
proof fn lemma_set_cond(x: u64, a: u64, b: u64)
    requires a < 63, b == a + 1,
    ensures x | (((x >> b) & 1u64) << a) == (if (x >> b) & 1u64 == 1u64 { x | (1u64 << a) } else { x }),
{
    assert(x | (((x >> b) & 1u64) << a) == (if (x >> b) & 1u64 == 1u64 { x | (1u64 << a) } else { x })) by (bit_vector)
        requires a < 63, b == a + 1;
}

/// Tables of a pattern of at most 62 tokens: `lm[b]` has bit `j` when token `j` accepts byte `b`; `any` has
/// bit `j` when token `j` is `%`; `anys` lists the `%` positions in decreasing order.
pub struct BitPat {
    pub lm: Vec<u64>,
    pub any: u64,
    pub anys: Vec<usize>,
    pub m: usize,
}

impl BitPat {
    pub open spec fn wf(&self, codes: Seq<u16>) -> bool {
        &&& self.m == codes.len() && self.m <= 62
        &&& forall|j: int| 0 <= j < codes.len() ==> #[trigger] codes[j] <= CODE_ANY
        &&& self.lm@.len() == 256
        &&& forall|b: int, j: int| 0 <= b < 256 && 0 <= j < 64 ==>
            #[trigger] bit(self.lm@[b], j) == (j < self.m && accepts(codes[j], b as u8))
        &&& forall|j: int| 0 <= j < 64 ==> #[trigger] bit(self.any, j) == (j < self.m && codes[j] == CODE_ANY)
        &&& forall|k: int| 0 <= k < self.anys@.len() ==> (#[trigger] self.anys@[k]) < self.m && codes[self.anys@[k] as int] == CODE_ANY
        &&& forall|k: int, k2: int| 0 <= k < k2 < self.anys@.len() ==> self.anys@[k] > self.anys@[k2]
        &&& forall|j: int| 0 <= j < self.m && codes[j] == CODE_ANY ==> exists|k: int| 0 <= k < self.anys@.len() && #[trigger] self.anys@[k] == j
    }

    /// The tables of `codes` (at most 62 tokens).
    pub fn new(codes: &Vec<u16>) -> (r: BitPat)
        requires codes@.len() <= 62, forall|j: int| 0 <= j < codes@.len() ==> #[trigger] codes@[j] <= CODE_ANY,
        ensures r.wf(codes@),
    {
        let m = codes.len();
        let mut lm: Vec<u64> = vec![0u64; 256];
        let mut any: u64 = 0;
        proof {
            assert forall|b: int, j: int| 0 <= b < 256 && 0 <= j < 64 implies #[trigger] bit(lm@[b], j) == (j < 0 && accepts(codes@[j], b as u8)) by {
                assert(cloned(0u64, lm@[b]));
                lemma_bit_zero(j as u64);
            }
            assert forall|j: int| 0 <= j < 64 implies #[trigger] bit(any, j) == (j < 0 && codes@[j] == CODE_ANY) by {
                lemma_bit_zero(j as u64);
            }
        }
        let mut j: usize = 0;
        while j < m
            invariant
                m == codes@.len(), m <= 62, j <= m,
                forall|q: int| 0 <= q < codes@.len() ==> #[trigger] codes@[q] <= CODE_ANY,
                lm@.len() == 256,
                forall|b: int, jj: int| 0 <= b < 256 && 0 <= jj < 64 ==>
                    #[trigger] bit(lm@[b], jj) == (jj < j && accepts(codes@[jj], b as u8)),
                forall|jj: int| 0 <= jj < 64 ==> #[trigger] bit(any, jj) == (jj < j && codes@[jj] == CODE_ANY),
            decreases m - j,
        {
            let c = codes[j];
            let jb = j as u64;
            let ghost l0 = lm@;
            if c < 256 {
                let b = c as usize;
                let old_w = lm[b];
                lm[b] = old_w | (1u64 << jb);
                proof {
                    lemma_set(old_w, jb);
                    assert forall|bb: int, jj: int| 0 <= bb < 256 && 0 <= jj < 64 implies
                        #[trigger] bit(lm@[bb], jj) == (jj < j + 1 && accepts(codes@[jj], bb as u8)) by {
                        if bb != b as int { assert(lm@[bb] == l0[bb]); }
                        if jj == j as int {
                            assert(accepts(c, bb as u8) == (bb == b as int));
                        }
                    }
                }
            } else if c == CODE_ONE {
                let mut b: usize = 0;
                while b < 256
                    invariant
                        lm@.len() == 256, b <= 256, j < m, m <= 62, m == codes@.len(), codes@[j as int] == CODE_ONE,
                        jb == j as u64,
                        forall|bb: int, jj: int| 0 <= bb < 256 && 0 <= jj < 64 ==>
                            #[trigger] bit(lm@[bb], jj) == (jj < (if bb < b { j + 1 } else { j as int }) && accepts(codes@[jj], bb as u8)),
                    decreases 256 - b,
                {
                    let ghost l1 = lm@;
                    let old_w = lm[b];
                    lm[b] = old_w | (1u64 << jb);
                    proof {
                        lemma_set(old_w, jb);
                        assert forall|bb: int, jj: int| 0 <= bb < 256 && 0 <= jj < 64 implies
                            #[trigger] bit(lm@[bb], jj) == (jj < (if bb < b + 1 { j + 1 } else { j as int }) && accepts(codes@[jj], bb as u8)) by {
                            if bb != b as int { assert(lm@[bb] == l1[bb]); }
                        }
                    }
                    b = b + 1;
                }
            } else {
                let a0 = any;
                any = a0 | (1u64 << jb);
                proof { lemma_set(a0, jb); }
            }
            proof {
                if c != CODE_ANY && !(c >= 256) {
                } 
                assert forall|jj: int| 0 <= jj < 64 implies #[trigger] bit(any, jj) == (jj < j + 1 && codes@[jj] == CODE_ANY) by {
                    if c < 256 || c == CODE_ONE {
                        if jj == j as int { assert(codes@[jj] != CODE_ANY); }
                    }
                }
                if c >= 256 && c != CODE_ONE {
                    assert forall|bb: int, jj: int| 0 <= bb < 256 && 0 <= jj < 64 implies
                        #[trigger] bit(lm@[bb], jj) == (jj < j + 1 && accepts(codes@[jj], bb as u8)) by {
                        assert(lm@[bb] == l0[bb]);
                    }
                }
            }
            j = j + 1;
        }
        // The `%` positions, in decreasing order.
        let mut anys: Vec<usize> = Vec::new();
        let mut q = m;
        while q > 0
            invariant
                m == codes@.len(), q <= m,
                forall|k: int| 0 <= k < anys@.len() ==> q <= (#[trigger] anys@[k]) < m && codes@[anys@[k] as int] == CODE_ANY,
                forall|k: int, k2: int| 0 <= k < k2 < anys@.len() ==> anys@[k] > anys@[k2],
                forall|jj: int| q <= jj < m && codes@[jj] == CODE_ANY ==> exists|k: int| 0 <= k < anys@.len() && #[trigger] anys@[k] == jj,
            decreases q,
        {
            q = q - 1;
            if codes[q] == CODE_ANY {
                let ghost a0 = anys@;
                anys.push(q);
                proof {
                    assert forall|jj: int| q <= jj < m && codes@[jj] == CODE_ANY implies exists|k: int| 0 <= k < anys@.len() && #[trigger] anys@[k] == jj by {
                        if jj == q as int {
                            assert(anys@[a0.len() as int] == jj);
                        } else {
                            let k = choose|k: int| 0 <= k < a0.len() && #[trigger] a0[k] == jj;
                            assert(anys@[k] == jj);
                        }
                    }
                }
            }
        }
        BitPat { lm, any, anys, m }
    }

    /// Complete row `x` by the `%` recurrence: bit `a` of a `%` position becomes set when bit `a + 1` of the
    /// result is (positions in decreasing order, so bit `a + 1` is final first).
    #[inline(always)]
    fn propagate(&self, x: u64, Ghost(codes): Ghost<Seq<u16>>, Ghost(tg): Ghost<Seq<bool>>) -> (r: u64)
        requires
            self.wf(codes),
            tg.len() == self.m + 1,
            forall|j: int| 0 <= j <= self.m && (j == self.m || codes[j] != CODE_ANY) ==> #[trigger] bit(x, j) == tg[j],
            forall|j: int| 0 <= j < self.m && codes[j] == CODE_ANY ==> #[trigger] tg[j] == (bit(x, j) || tg[j + 1]),
            forall|j: int| self.m < j < 64 ==> !#[trigger] bit(x, j),
        ensures
            forall|j: int| 0 <= j <= self.m ==> #[trigger] bit(r, j) == tg[j],
            forall|j: int| self.m < j < 64 ==> !#[trigger] bit(r, j),
        no_unwind
    {
        let na = self.anys.len();
        let mut r = x;
        let mut k: usize = 0;
        while k < na
            invariant
                self.wf(codes),
                na == self.anys@.len(),
                tg.len() == self.m + 1,
                k <= na,
                forall|j: int| 0 <= j < self.m && codes[j] == CODE_ANY ==> #[trigger] tg[j] == (bit(x, j) || tg[j + 1]),
                // Positions at or above the cut are final; `%` positions below it still hold `x`'s bit.
                forall|j: int| 0 <= j <= self.m && (j == self.m || codes[j] != CODE_ANY
                    || (k > 0 && j >= self.anys@[k - 1])) ==> #[trigger] bit(r, j) == tg[j],
                forall|j: int| 0 <= j < self.m && codes[j] == CODE_ANY && !(k > 0 && j >= self.anys@[k - 1]) ==> #[trigger] bit(r, j) == bit(x, j),
                forall|j: int| self.m < j < 64 ==> !#[trigger] bit(r, j),
            decreases na - k,
        {
            let a = self.anys[k];
            let ghost r0 = r;
            proof {
                assert(a < self.m && codes[a as int] == CODE_ANY);
                // Bit a + 1 is final: it is m, a non-% position, or a processed % position.
                let a1 = a + 1;
                if a1 < self.m && codes[a1 as int] == CODE_ANY {
                    let k1 = choose|k1: int| 0 <= k1 < self.anys@.len() && #[trigger] self.anys@[k1] == a1;
                    if k1 >= k as int {
                        if k1 > k as int { assert(self.anys@[k as int] > self.anys@[k1]); }
                    }
                    assert(k > 0 && a1 >= self.anys@[k - 1]) by {
                        if k1 < k as int {
                            if k1 < k - 1 { assert(self.anys@[k1] > self.anys@[k - 1]); }
                        }
                    }
                }
                assert(bit(r, a1 as int) == tg[a1 as int]);
            }
            // Without a branch: bit `a` takes bit `a + 1` (or stays set).
            r = r | (((r >> ((a + 1) as u64)) & 1u64) << (a as u64));
            proof {
                lemma_set_cond(r0, a as u64, (a + 1) as u64);
                lemma_set(r0, a as u64);
                assert(bit(r, a as int) == tg[a as int]);
                assert forall|j: int| 0 <= j <= self.m && (j == self.m || codes[j] != CODE_ANY
                    || (k + 1 > 0 && j >= self.anys@[k as int])) implies #[trigger] bit(r, j) == tg[j] by {
                    if j != a as int {
                        assert(bit(r, j) == bit(r0, j));
                        if codes[j] == CODE_ANY && j < self.m && !(k > 0 && j >= self.anys@[k - 1]) {
                            // A % position strictly between a and the cut would be listed between them.
                            let kj = choose|kj: int| 0 <= kj < self.anys@.len() && #[trigger] self.anys@[kj] == j;
                            if kj < k as int {
                                if kj < k - 1 { assert(self.anys@[kj] > self.anys@[k - 1]); }
                            } else if kj > k as int {
                                assert(self.anys@[k as int] > self.anys@[kj]);
                            }
                        }
                    }
                }
                assert forall|j: int| 0 <= j < self.m && codes[j] == CODE_ANY && !(k + 1 > 0 && j >= self.anys@[k as int]) implies #[trigger] bit(r, j) == bit(x, j) by {
                    assert(bit(r, j) == bit(r0, j));
                    if k > 0 && j >= self.anys@[k - 1] {
                        assert(self.anys@[k - 1] > self.anys@[k as int]);
                    }
                }
            }
            k = k + 1;
        }
        proof {
            assert forall|j: int| 0 <= j <= self.m implies #[trigger] bit(r, j) == tg[j] by {
                if j < self.m && codes[j] == CODE_ANY && !(k > 0 && j >= self.anys@[k - 1]) {
                    let kj = choose|kj: int| 0 <= kj < self.anys@.len() && #[trigger] self.anys@[kj] == j;
                    if kj < k - 1 { assert(self.anys@[kj] > self.anys@[k - 1]); }
                }
            }
        }
        r
    }

    /// Whether text bytes `tb[s..e]` (ASCII) match the tokens `codes` (standard matching), one machine word per
    /// text position.
    pub fn bp_match(&self, tb: &[u8], s: usize, e: usize, Ghost(codes): Ghost<Seq<u16>>) -> (r: bool)
        requires self.wf(codes), s <= e <= tb@.len(),
        ensures r == like_std(achars(tb@.subrange(s as int, e as int)), toks_of(codes), 0, 0),
        no_unwind
    {
        let ghost t = achars(tb@.subrange(s as int, e as int));
        let ghost p = toks_of(codes);
        let m = self.m;
        let n = e - s;
        assert(t.len() == n && p.len() == m);
        // Row n: only position m and the % runs before it.
        let ghost tg0 = Seq::new((m + 1) as nat, |j: int| like_std(t, p, n as int, j));
        let x0: u64 = 1u64 << (m as u64);
        proof {
            assert forall|j: int| 0 <= j < 64 implies #[trigger] bit(x0, j) == (j == m) by {
                lemma_bit_one(m as u64, j as u64);
            }
            assert forall|j: int| 0 <= j <= m && (j == m || codes[j] != CODE_ANY) implies #[trigger] bit(x0, j) == tg0[j] by {
                if j < m { assert(p[j] == tok_of(codes[j])); }
            }
            assert forall|j: int| 0 <= j < m && codes[j] == CODE_ANY implies #[trigger] tg0[j] == (bit(x0, j) || tg0[j + 1]) by {
                assert(p[j] == tok_of(codes[j]));
            }
        }
        let mut d = self.propagate(x0, Ghost(codes), Ghost(tg0));
        let mut i = n;
        while i > 0
            invariant
                self.wf(codes), m == self.m,
                t == achars(tb@.subrange(s as int, e as int)), p == toks_of(codes),
                t.len() == n, p.len() == m, n == e - s, s <= e <= tb@.len(),
                i <= n,
                forall|j: int| 0 <= j <= m ==> #[trigger] bit(d, j) == like_std(t, p, i as int, j),
                forall|j: int| m < j < 64 ==> !#[trigger] bit(d, j),
            decreases i,
        {
            let ip = i - 1;
            let ch = tb[s + ip];
            proof { assert(t[ip as int] == seq![ch]); }
            let lmv = self.lm[ch as usize];
            let x = (lmv & (d >> 1u64)) | (self.any & d);
            let ghost tg = Seq::new((m + 1) as nat, |j: int| like_std(t, p, ip as int, j));
            proof {
                assert forall|j: int| 0 <= j < 64 implies #[trigger] bit(x, j) ==
                    ((bit(lmv, j) && (j < 63 && bit(d, j + 1))) || (bit(self.any, j) && bit(d, j))) by {
                    let jj = j as u64;
                    lemma_bit_or(lmv & (d >> 1u64), self.any & d, jj);
                    lemma_bit_and(lmv, d >> 1u64, jj);
                    lemma_bit_and(self.any, d, jj);
                    if j < 63 { lemma_bit_shr1(d, jj); } else { lemma_bit_shr1_top(d); }
                }
                assert forall|j: int| 0 <= j <= m && (j == m || codes[j] != CODE_ANY) implies #[trigger] bit(x, j) == tg[j] by {
                    if j < m {
                        assert(p[j] == tok_of(codes[j]));
                        assert(bit(lmv, j) == accepts(codes[j], ch));
                        if codes[j] < 256 {
                            lemma_seq1(ch, codes[j] as u8);
                        }
                    }
                }
                assert forall|j: int| 0 <= j < m && codes[j] == CODE_ANY implies #[trigger] tg[j] == (bit(x, j) || tg[j + 1]) by {
                    assert(p[j] == tok_of(codes[j]));
                    assert(!accepts(codes[j], ch));
                }
            }
            d = self.propagate(x, Ghost(codes), Ghost(tg));
            i = ip;
        }
        proof {
            assert((d >> 0u64) & 1u64 == d & 1u64) by (bit_vector);
            assert(bit(d, 0) == like_std(t, p, 0, 0));
        }
        (d & 1u64) == 1u64
    }
}

/// `s LIKE pat` with tokens `codes` is standard matching of the tokens, and never an error.
pub proof fn lemma_like_general(s: Seq<u8>, pat: Seq<u8>, codes: Seq<u16>)
    requires tokens_ok(pat, codes),
    ensures
        like_value(Val::Text(s), Val::Text(pat), Val::Text(seq![92u8]))
            == Ok::<Val, SqlError>(Val::Bool(like_std(chars(s), toks_of(codes), 0, 0))),
{
    let bs = seq![92u8];
    assert(ascii(bs)) by { assert forall|i: int| 0 <= i < bs.len() implies #[trigger] bs[i] < 0x80u8 by {} }
    lemma_chars_ascii(bs);
    let ec = chars(bs);
    assert(ec =~= seq![seq![92u8]]);
    assert(escape_of(ec) == Some(backslash_char()));
    let toks = toks_of(codes);
    assert(no_dangling(toks)) by {
        assert forall|k: int| 0 <= k < toks.len() implies !(#[trigger] toks[k] is Dangling) by {
            assert(toks[k] == tok_of(codes[k]));
        }
    }
    lemma_like_mt_std(chars(s), toks);
}

/// The characters of an ASCII text are its bytes.
pub proof fn lemma_achars(b: Seq<u8>)
    requires ascii(b),
    ensures chars(b) == achars(b),
{
    lemma_chars_ascii(b);
    assert(chars(b) =~= achars(b));
}

} // verus!
