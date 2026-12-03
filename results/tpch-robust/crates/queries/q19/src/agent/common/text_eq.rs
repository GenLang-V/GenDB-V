//! Equality of a stored text value (a column of offsets and bytes, `link::query::TextView`) with a byte string,
//! without allocation and without `slice::len` (so worker bodies may call it): the length test, then a byte loop.
//! `text_is` compares with a slice; `text_is_lit` with the first `n` bytes of a 24-byte array (a literal written in
//! the code).
use vstd::prelude::*;
use crate::link::query::{text_at, text_wf, TextView};

verus! {

/// The text column of the offsets `offs` and bytes `bytes`.
pub open spec fn tview(offs: Seq<i64>, bytes: Seq<u8>) -> TextView {
    TextView { offsets: offs, bytes }
}

/// The bytes `b[s..e]` equal `lit` (whose length is `n`).
pub fn bytes_eq(b: &[u8], s: usize, e: usize, lit: &[u8], n: usize) -> (r: bool)
    requires s <= e <= b@.len(), n == lit@.len(),
    ensures r == (b@.subrange(s as int, e as int) == lit@),
    no_unwind
{
    let ghost v = b@.subrange(s as int, e as int);
    if e - s != n {
        proof {
            if v == lit@ {
                assert(v.len() == n);
            }
        }
        return false;
    }
    let mut i: usize = 0;
    while i < n
        invariant
            s <= e <= b@.len(), n == lit@.len(), e - s == n, i <= n, v == b@.subrange(s as int, e as int),
            forall|j: int| 0 <= j < i ==> #[trigger] v[j] == lit@[j],
        decreases n - i,
    {
        if b[s + i] != lit[i] {
            proof {
                assert(v[i as int] == b@[s + i]);
            }
            return false;
        }
        i = i + 1;
    }
    proof {
        assert(v =~= lit@);
    }
    true
}

/// Row `r` of the text column `(offs, bytes)` (of `rows` rows) equals `lit` (whose length is `n`).
pub fn text_is(offs: &[i64], bytes: &[u8], r: usize, lit: &[u8], n: usize, Ghost(rows): Ghost<int>) -> (b: bool)
    requires text_wf(tview(offs@, bytes@), rows), r < rows, n == lit@.len(),
    ensures b == (text_at(tview(offs@, bytes@), r as int) == lit@),
    no_unwind
{
    proof {
        assert(0 <= offs@[r as int] <= offs@[r + 1] <= bytes@.len());
        // a slice's length is a `usize`
        assert(vstd::slice::spec_slice_len(bytes) as int == bytes@.len());
    }
    let s = offs[r] as usize;
    let e = offs[r + 1] as usize;
    bytes_eq(bytes, s, e, lit, n)
}

/// The literal of a padded array: its first `n` bytes.
pub open spec fn lit_of(lit: [u8; 24], n: usize) -> Seq<u8> { lit@.subrange(0, n as int) }

/// The bytes `b[s..e]` equal the first `n` bytes of the padded literal `lit` (arrays are indexed directly: an array
/// coerced to a slice is not `no_unwind` in the pinned vstd).
pub fn bytes_eq_lit(b: &[u8], s: usize, e: usize, lit: &[u8; 24], n: usize) -> (r: bool)
    requires s <= e <= b@.len(), n <= 24,
    ensures r == (b@.subrange(s as int, e as int) == lit_of(*lit, n)),
    no_unwind
{
    let ghost v = b@.subrange(s as int, e as int);
    let ghost w = lit_of(*lit, n);
    if e - s != n {
        proof {
            if v == w {
                assert(v.len() == n);
            }
        }
        return false;
    }
    let mut i: usize = 0;
    while i < n
        invariant
            s <= e <= b@.len(), n <= 24, e - s == n, i <= n, v == b@.subrange(s as int, e as int), w == lit_of(*lit, n),
            forall|j: int| 0 <= j < i ==> #[trigger] v[j] == w[j],
        decreases n - i,
    {
        if b[s + i] != lit[i] {
            proof {
                assert(v[i as int] == b@[s + i]);
                assert(w[i as int] == lit@[i as int]);
            }
            return false;
        }
        i = i + 1;
    }
    proof {
        assert(v =~= w);
    }
    true
}

/// Row `r` of the text column `(offs, bytes)` (of `rows` rows) equals the first `n` bytes of the padded literal.
pub fn text_is_lit(offs: &[i64], bytes: &[u8], r: usize, lit: &[u8; 24], n: usize, Ghost(rows): Ghost<int>) -> (b: bool)
    requires text_wf(tview(offs@, bytes@), rows), r < rows, n <= 24,
    ensures b == (text_at(tview(offs@, bytes@), r as int) == lit_of(*lit, n)),
    no_unwind
{
    proof {
        assert(0 <= offs@[r as int] <= offs@[r + 1] <= bytes@.len());
        assert(vstd::slice::spec_slice_len(bytes) as int == bytes@.len());
    }
    let s = offs[r] as usize;
    let e = offs[r + 1] as usize;
    bytes_eq_lit(bytes, s, e, lit, n)
}

// ------------------------------------------------------------------------------------------------ short literals

/// The 3 bytes from `s` are the literal `l` (the bytes' differences or-ed, no branch per byte).
#[inline(always)]
pub fn eq_at3(b: &[u8], s: usize, l: [u8; 3]) -> (r: bool)
    requires s + 3 <= b@.len(),
    ensures r == (b@.subrange(s as int, s + 3) == l@),
    no_unwind
{
    let (_, t) = b.split_at(s);
    let (w, _) = t.split_at(3);
    let d: u8 = (w[0] ^ l[0]) | (w[1] ^ l[1]) | (w[2] ^ l[2]);
    proof {
        assert(w@ =~= b@.subrange(s as int, s + 3));
        let x0 = w@[0]; let x1 = w@[1]; let x2 = w@[2];
        let y0 = l@[0]; let y1 = l@[1]; let y2 = l@[2];
        assert(((x0 ^ y0) | (x1 ^ y1) | (x2 ^ y2)) == 0u8 <==> (x0 == y0 && x1 == y1 && x2 == y2)) by (bit_vector);
        if d == 0u8 { assert(w@ =~= l@); }
        if w@ == l@ { assert(w@[0] == l@[0] && w@[1] == l@[1] && w@[2] == l@[2]); }
    }
    d == 0u8
}

/// The 6 bytes from `s` are the literal `l` (the bytes' differences or-ed, no branch per byte).
#[inline(always)]
pub fn eq_at6(b: &[u8], s: usize, l: [u8; 6]) -> (r: bool)
    requires s + 6 <= b@.len(),
    ensures r == (b@.subrange(s as int, s + 6) == l@),
    no_unwind
{
    let (_, t) = b.split_at(s);
    let (w, _) = t.split_at(6);
    let d: u8 = (w[0] ^ l[0]) | (w[1] ^ l[1]) | (w[2] ^ l[2]) | (w[3] ^ l[3]) | (w[4] ^ l[4]) | (w[5] ^ l[5]);
    proof {
        assert(w@ =~= b@.subrange(s as int, s + 6));
        let x0 = w@[0]; let x1 = w@[1]; let x2 = w@[2]; let x3 = w@[3]; let x4 = w@[4]; let x5 = w@[5];
        let y0 = l@[0]; let y1 = l@[1]; let y2 = l@[2]; let y3 = l@[3]; let y4 = l@[4]; let y5 = l@[5];
        assert(((x0 ^ y0) | (x1 ^ y1) | (x2 ^ y2) | (x3 ^ y3) | (x4 ^ y4) | (x5 ^ y5)) == 0u8 <==> (x0 == y0 && x1 == y1 && x2 == y2 && x3 == y3 && x4 == y4 && x5 == y5)) by (bit_vector);
        if d == 0u8 { assert(w@ =~= l@); }
        if w@ == l@ { assert(w@[0] == l@[0] && w@[1] == l@[1] && w@[2] == l@[2] && w@[3] == l@[3] && w@[4] == l@[4] && w@[5] == l@[5]); }
    }
    d == 0u8
}

/// The 7 bytes from `s` are the literal `l` (the bytes' differences or-ed, no branch per byte).
#[inline(always)]
pub fn eq_at7(b: &[u8], s: usize, l: [u8; 7]) -> (r: bool)
    requires s + 7 <= b@.len(),
    ensures r == (b@.subrange(s as int, s + 7) == l@),
    no_unwind
{
    let (_, t) = b.split_at(s);
    let (w, _) = t.split_at(7);
    let d: u8 = (w[0] ^ l[0]) | (w[1] ^ l[1]) | (w[2] ^ l[2]) | (w[3] ^ l[3]) | (w[4] ^ l[4]) | (w[5] ^ l[5]) | (w[6] ^ l[6]);
    proof {
        assert(w@ =~= b@.subrange(s as int, s + 7));
        let x0 = w@[0]; let x1 = w@[1]; let x2 = w@[2]; let x3 = w@[3]; let x4 = w@[4]; let x5 = w@[5]; let x6 = w@[6];
        let y0 = l@[0]; let y1 = l@[1]; let y2 = l@[2]; let y3 = l@[3]; let y4 = l@[4]; let y5 = l@[5]; let y6 = l@[6];
        assert(((x0 ^ y0) | (x1 ^ y1) | (x2 ^ y2) | (x3 ^ y3) | (x4 ^ y4) | (x5 ^ y5) | (x6 ^ y6)) == 0u8 <==> (x0 == y0 && x1 == y1 && x2 == y2 && x3 == y3 && x4 == y4 && x5 == y5 && x6 == y6)) by (bit_vector);
        if d == 0u8 { assert(w@ =~= l@); }
        if w@ == l@ { assert(w@[0] == l@[0] && w@[1] == l@[1] && w@[2] == l@[2] && w@[3] == l@[3] && w@[4] == l@[4] && w@[5] == l@[5] && w@[6] == l@[6]); }
    }
    d == 0u8
}

/// The 8 bytes from `s` are the literal `l` (the bytes' differences or-ed, no branch per byte).
#[inline(always)]
pub fn eq_at8(b: &[u8], s: usize, l: [u8; 8]) -> (r: bool)
    requires s + 8 <= b@.len(),
    ensures r == (b@.subrange(s as int, s + 8) == l@),
    no_unwind
{
    let (_, t) = b.split_at(s);
    let (w, _) = t.split_at(8);
    let d: u8 = (w[0] ^ l[0]) | (w[1] ^ l[1]) | (w[2] ^ l[2]) | (w[3] ^ l[3]) | (w[4] ^ l[4]) | (w[5] ^ l[5]) | (w[6] ^ l[6]) | (w[7] ^ l[7]);
    proof {
        assert(w@ =~= b@.subrange(s as int, s + 8));
        let x0 = w@[0]; let x1 = w@[1]; let x2 = w@[2]; let x3 = w@[3]; let x4 = w@[4]; let x5 = w@[5]; let x6 = w@[6]; let x7 = w@[7];
        let y0 = l@[0]; let y1 = l@[1]; let y2 = l@[2]; let y3 = l@[3]; let y4 = l@[4]; let y5 = l@[5]; let y6 = l@[6]; let y7 = l@[7];
        assert(((x0 ^ y0) | (x1 ^ y1) | (x2 ^ y2) | (x3 ^ y3) | (x4 ^ y4) | (x5 ^ y5) | (x6 ^ y6) | (x7 ^ y7)) == 0u8 <==> (x0 == y0 && x1 == y1 && x2 == y2 && x3 == y3 && x4 == y4 && x5 == y5 && x6 == y6 && x7 == y7)) by (bit_vector);
        if d == 0u8 { assert(w@ =~= l@); }
        if w@ == l@ { assert(w@[0] == l@[0] && w@[1] == l@[1] && w@[2] == l@[2] && w@[3] == l@[3] && w@[4] == l@[4] && w@[5] == l@[5] && w@[6] == l@[6] && w@[7] == l@[7]); }
    }
    d == 0u8
}

/// Two adjacent byte ranges equal two literals exactly when their concatenations are equal.
pub proof fn lemma_concat_eq(b: Seq<u8>, s: int, m: int, e: int, x: Seq<u8>, y: Seq<u8>)
    requires 0 <= s <= m <= e <= b.len(), x.len() == m - s, y.len() == e - m,
    ensures (b.subrange(s, e) == x + y) == (b.subrange(s, m) == x && b.subrange(m, e) == y),
{
    let v = b.subrange(s, e);
    if v == x + y {
        assert(b.subrange(s, m) =~= (x + y).subrange(0, m - s));
        assert(b.subrange(m, e) =~= (x + y).subrange(m - s, e - s));
        assert((x + y).subrange(0, m - s) =~= x);
        assert((x + y).subrange(m - s, e - s) =~= y);
    }
    if b.subrange(s, m) == x && b.subrange(m, e) == y {
        assert(v =~= x + y);
    }
}

} // verus!
