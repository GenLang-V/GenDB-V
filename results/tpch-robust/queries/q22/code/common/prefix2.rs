//! `SUBSTRING(s FROM 1 FOR 2)` (the first two characters of a text) as a byte prefix: on texts that start with two
//! ASCII bytes followed by the end or a character start it is those two bytes (`lemma_prefix2_ascii`); on every
//! text it is the bytes before the second character start after position 0, or the whole text when there is none
//! (`lemma_prefix2_general`). The character segmentation `spec::chars::chars` splits at every character start
//! (`lemma_chars_split`).
use vstd::prelude::*;
use crate::spec::chars::*;
use crate::spec::fns::substring::*;

verus! {

/// The value of `SUBSTRING(b FROM 1 FOR 2)` on a non-NULL text `b` (`spec::fns::substring::substring_value`).
/// Opaque: callers reveal it only where the character segmentation is needed.
#[verifier::opaque]
pub open spec fn prefix2(b: Seq<u8>) -> Seq<u8> {
    char_range(chars(b), 1, substring_end(1, 2))
}

/// A non-empty text has a character.
pub proof fn lemma_chars_nonempty_len(b: Seq<u8>)
    requires b.len() > 0,
    ensures chars(b).len() > 0,
{
}

/// Position `k` starts a character of `b` (or is its end): the characters of `b` are those of `b[..k]` followed
/// by those of `b[k..]`.
pub proof fn lemma_chars_split(b: Seq<u8>, k: int)
    requires 0 < k <= b.len(), k == b.len() || !is_cont(b[k]),
    ensures chars(b) == chars(b.subrange(0, k)) + chars(b.subrange(k, b.len() as int)),
    decreases b.len() - k,
{
    let n = b.len() as int;
    if k == n {
        assert(b.subrange(0, k) =~= b);
        assert(b.subrange(k, n) =~= Seq::<u8>::empty());
        assert(chars(b.subrange(k, n)) =~= Seq::<Seq<u8>>::empty());
        assert(chars(b) + Seq::<Seq<u8>>::empty() =~= chars(b));
    } else {
        let bd = b.drop_last();
        let x = b.last();
        if k < n - 1 {
            assert(bd[k] == b[k]);
        }
        lemma_chars_split(bd, k);
        let a = chars(b.subrange(0, k));
        let tail = b.subrange(k, n);
        let tail_d = bd.subrange(k, n - 1);
        assert(bd.subrange(0, k) =~= b.subrange(0, k));
        assert(tail.drop_last() =~= tail_d);
        assert(tail.last() == x);
        let bb = chars(tail_d);
        assert(chars(bd) == a + bb);
        // one step of `chars` on `b` and on its tail
        assert(chars(b) == if is_cont(x) && chars(bd).len() > 0 {
            chars(bd).drop_last().push(chars(bd).last().push(x))
        } else {
            chars(bd).push(seq![x])
        });
        assert(chars(tail) == if is_cont(x) && bb.len() > 0 {
            bb.drop_last().push(bb.last().push(x))
        } else {
            bb.push(seq![x])
        });
        if bb.len() == 0 {
            // the tail before `x` is empty: `x` is `b[k]`, a character start
            if tail_d.len() > 0 {
                lemma_chars_nonempty_len(tail_d);
            }
            assert(k == n - 1);
            assert(x == b[k]);
            assert(!is_cont(x));
            assert(chars(b) == (a + bb).push(seq![x]));
            assert((a + bb).push(seq![x]) =~= a + bb.push(seq![x]));
        } else if is_cont(x) {
            assert((a + bb).drop_last().push((a + bb).last().push(x)) =~= a + bb.drop_last().push(bb.last().push(x)));
        } else {
            assert((a + bb).push(seq![x]) =~= a + bb.push(seq![x]));
        }
    }
}

/// Two ASCII bytes are two one-byte characters.
pub proof fn lemma_chars_two_ascii(b0: u8, b1: u8)
    requires b0 < 0x80, b1 < 0x80,
    ensures chars(seq![b0, b1]) == seq![seq![b0], seq![b1]],
{
    let s = seq![b0, b1];
    let s0 = s.drop_last();
    assert(s0 =~= seq![b0]);
    let e = Seq::<u8>::empty();
    assert(seq![b0].drop_last() =~= e);
    assert(chars(e).len() == 0);
    assert(seq![b0].last() == b0);
    assert(chars(seq![b0]) == chars(e).push(seq![b0]));
    assert(chars(seq![b0]) =~= seq![seq![b0]]);
    assert(!is_cont(b1));
    assert(s.last() == b1);
    assert(chars(s) =~= seq![seq![b0], seq![b1]]);
}

/// The first two characters of a text starting with two ASCII bytes, followed by the end or a character start,
/// are those two bytes.
pub proof fn lemma_prefix2_ascii(b: Seq<u8>)
    requires
        b.len() >= 2,
        b[0] < 0x80,
        b[1] < 0x80,
        b.len() == 2 || !is_cont(b[2]),
    ensures prefix2(b) == b.subrange(0, 2),
{
    reveal(prefix2);
    let n = b.len() as int;
    lemma_chars_split(b, 2);
    let head = b.subrange(0, 2);
    assert(head =~= seq![b[0], b[1]]);
    lemma_chars_two_ascii(b[0], b[1]);
    let cs = chars(b);
    let hc = seq![seq![b[0]], seq![b[1]]];
    assert(cs == hc + chars(b.subrange(2, n)));
    assert(cs.len() >= 2);
    assert(substring_end(1, 2) == Some(3int)) by {
        assert(crate::spec::limits::int4_max() == 2147483647);
    }
    assert(cs.subrange(0, 2) =~= hc);
    assert(hc.drop_last() =~= seq![seq![b[0]]]);
    let ce = Seq::<Seq<u8>>::empty();
    assert(seq![seq![b[0]]].drop_last() =~= ce);
    assert(concat(ce).len() == 0);
    assert(concat(seq![seq![b[0]]]) == concat(ce) + seq![b[0]]);
    assert(concat(seq![seq![b[0]]]) =~= seq![b[0]]);
    assert(concat(hc) =~= seq![b[0], b[1]]);
}

/// A non-empty text with no character start after its first byte is one character.
pub proof fn lemma_one_char(x: Seq<u8>)
    requires x.len() > 0, forall|j: int| 1 <= j < x.len() ==> is_cont(#[trigger] x[j]),
    ensures chars(x) == seq![x],
    decreases x.len(),
{
    let xd = x.drop_last();
    if x.len() == 1 {
        assert(xd =~= Seq::<u8>::empty());
        assert(chars(xd).len() == 0);
        assert(seq![x.last()] =~= x);
    } else {
        assert forall|j: int| 1 <= j < xd.len() implies is_cont(#[trigger] xd[j]) by { assert(xd[j] == x[j]); }
        lemma_one_char(xd);
        assert(is_cont(x[x.len() - 1]));
        assert(xd.push(x.last()) =~= x);
        assert(seq![xd].drop_last().push(seq![xd].last().push(x.last())) =~= seq![x]);
    }
}

/// The concatenation of two characters.
proof fn lemma_concat2(a: Seq<u8>, b: Seq<u8>)
    ensures concat(seq![a, b]) == a + b,
{
    let e = Seq::<Seq<u8>>::empty();
    assert(seq![a, b].drop_last() =~= seq![a]);
    assert(seq![a].drop_last() =~= e);
    assert(concat(e) == Seq::<u8>::empty());
    assert(concat(seq![a]) == concat(e) + a);
    assert(Seq::<u8>::empty() + a =~= a);
}

/// `SUBSTRING(b FROM 1 FOR 2)` is the prefix `b[..e]`: `p1` is the first character start after position 0 (or the
/// length), and `e` the next one after `p1` (or the length; `e == p1` when `p1` is the length).
pub proof fn lemma_prefix2_general(b: Seq<u8>, p1: int, e: int)
    requires
        b.len() == 0 ==> p1 == 0 && e == 0,
        b.len() > 0 ==> 1 <= p1 <= b.len() && (p1 == b.len() || !is_cont(b[p1])),
        forall|j: int| 1 <= j < p1 ==> is_cont(#[trigger] b[j]),
        b.len() > 0 && p1 == b.len() ==> e == p1,
        p1 < b.len() ==> p1 < e <= b.len() && (e == b.len() || !is_cont(b[e])),
        forall|j: int| p1 < j < e ==> is_cont(#[trigger] b[j]),
    ensures prefix2(b) == b.subrange(0, e),
{
    reveal(prefix2);
    let n = b.len() as int;
    assert(substring_end(1, 2) == Some(3int)) by {
        assert(crate::spec::limits::int4_max() == 2147483647);
    }
    if n == 0 {
        assert(chars(b).len() == 0);
        assert(chars(b).subrange(0, 0) =~= Seq::<Seq<u8>>::empty());
        assert(b.subrange(0, 0) =~= b);
    } else if p1 == n {
        lemma_one_char(b);
        assert(chars(b).subrange(0, 1) =~= seq![b]);
        let e0 = Seq::<Seq<u8>>::empty();
        assert(seq![b].drop_last() =~= e0);
        assert(concat(e0) == Seq::<u8>::empty());
        assert(concat(seq![b]) == concat(e0) + b);
        assert(Seq::<u8>::empty() + b =~= b);
        assert(b.subrange(0, n) =~= b);
    } else {
        lemma_chars_split(b, e);
        let head = b.subrange(0, e);
        assert(!is_cont(head[p1]));
        lemma_chars_split(head, p1);
        let c1 = head.subrange(0, p1);
        let c2 = head.subrange(p1, e);
        assert forall|j: int| 1 <= j < c1.len() implies is_cont(#[trigger] c1[j]) by { assert(c1[j] == b[j]); }
        assert forall|j: int| 1 <= j < c2.len() implies is_cont(#[trigger] c2[j]) by { assert(c2[j] == b[p1 + j]); }
        lemma_one_char(c1);
        lemma_one_char(c2);
        assert(chars(head) =~= seq![c1, c2]);
        let cs = chars(b);
        assert(cs == seq![c1, c2] + chars(b.subrange(e, n)));
        assert(cs.subrange(0, 2) =~= seq![c1, c2]);
        lemma_concat2(c1, c2);
        assert(c1 + c2 =~= head);
    }
}

} // verus!
