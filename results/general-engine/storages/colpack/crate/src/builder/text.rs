//! Text lists as parts (U64 offsets from 0 + U8 bytes): well-formedness, entries, strict sortedness, and the strict
//! byte-order transitivity the dictionary needs. Adapted from the admitted SEC reuse library's `text.rs`.
use vstd::prelude::*;
use crate::spec::text::lex_cmp;
use crate::bridge::equality::lemma_lex_cmp_zero;
use crate::bridge::order::lemma_lex_cmp_antisym;

verus! {

/// Value `k` of a text list: the byte range `[off[k], off[k + 1])`.
pub open spec fn text_entry(off: Seq<u64>, bytes: Seq<u8>, k: int) -> Seq<u8> {
    bytes.subrange(off[k] as int, off[k + 1] as int)
}

/// `count` values: `count + 1` nondecreasing offsets, the last within `bytes`.
pub open spec fn text_parts_wf(off: Seq<u64>, bytes: Seq<u8>, count: int) -> bool {
    &&& count >= 0
    &&& off.len() == count + 1
    &&& off[count] <= bytes.len()
    &&& forall|a: int, b: int| 0 <= a <= b <= count ==> #[trigger] off[a] <= #[trigger] off[b]
}

/// The values strictly increase in byte order (a sorted dictionary: distinct values, code order = value order).
pub open spec fn text_strictly_sorted(off: Seq<u64>, bytes: Seq<u8>, count: int) -> bool {
    forall|a: int, b: int| 0 <= a < b < count
        ==> lex_cmp(#[trigger] text_entry(off, bytes, a), #[trigger] text_entry(off, bytes, b)) < 0
}

/// Strict byte order is transitive.
pub proof fn lemma_lex_cmp_lt_trans(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    requires lex_cmp(a, b) < 0, lex_cmp(b, c) < 0,
    ensures lex_cmp(a, c) < 0,
{
    crate::bridge::order::lemma_lex_cmp_trans(a, b, c);
    lemma_lex_cmp_zero(a, c);
    if a == c {
        lemma_lex_cmp_antisym(b, c);
    }
}

} // verus!
