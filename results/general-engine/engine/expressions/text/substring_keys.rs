//! `SUBSTRING` of a stored text column as an exact integer key (`key_expressions::KFn::Sub`). A short substring (at most
//! `SUB_KEY_MAX` bytes) maps to its bijective base-257 numeral (`kenc`: digit `byte + 1` per byte), so distinct
//! byte strings have distinct integers and the string is recovered from the integer (`kdec`, `lemma_kdec_kenc`). A
//! two-character code becomes an integer of a few hundred values: a dense GROUP BY key. The substring is computed
//! from the row's bytes for ASCII rows only (there `SUBSTRING` is a byte range, `like_and_substring::lemma_sub_ascii`); another
//! row has no key integer and the computed-key paths fall back.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::agent::storage_access::base_tables::*;
use crate::agent::expressions::compiled_expressions::{flat_text, bytes_fit, txt_bounds_nu};
use crate::agent::expressions::text::like_and_substring::{
    sub_text, oend, sub_bounds, lemma_sub_ascii, sub_par_ok
};

verus! {

/// Longest substring (in bytes) with a key integer.
pub const SUB_KEY_MAX: usize = 8;

pub open spec fn kenc(s: Seq<u8>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { kenc(s.drop_last()) * 257 + s.last() as int + 1 }
}

/// The byte string of a numeral (at most `f` digits).
pub open spec fn kdec(x: int, f: nat) -> Seq<u8>
    decreases f,
{
    if f == 0 || x <= 0 {
        Seq::empty()
    } else {
        kdec((x - 1) / 257, (f - 1) as nat).push(((x - 1) % 257) as u8)
    }
}

pub proof fn lemma_kenc_nonneg(s: Seq<u8>)
    ensures kenc(s) >= 0,
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_kenc_nonneg(s.drop_last());
    }
}

pub proof fn lemma_kdec_kenc(s: Seq<u8>, f: nat)
    requires s.len() <= f,
    ensures kdec(kenc(s), f) == s,
    decreases s.len(),
{
    if s.len() > 0 {
        let p = s.drop_last();
        let b = s.last() as int;
        lemma_kenc_nonneg(p);
        lemma_kdec_kenc(p, (f - 1) as nat);
        let x = kenc(s);
        assert(x == kenc(p) * 257 + b + 1);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(x - 1, 257, kenc(p), b);
        assert((x - 1) / 257 == kenc(p));
        assert((x - 1) % 257 == b);
        assert(kdec(x, f) == kdec(kenc(p), (f - 1) as nat).push(b as u8));
        assert(p.push(s.last()) =~= s);
    }
}

/// The key integer of `SUBSTRING` of row `id` of a text column (`None`: longer than `SUB_KEY_MAX` bytes).
pub open spec fn sub_kint(col: TCol, id: int, start: i128, end: Option<i128>) -> Option<int> {
    let s = sub_text(tcol_value(col, id)->Text_0, start, end);
    if s.len() <= SUB_KEY_MAX { Some(kenc(s)) } else { None }
}

/// `SUBSTRING` of row `id` of a flat text column as a byte range of the column's bytes (`None`: a non-ASCII row).
pub fn sub_slice(col: &TCol, id: usize, start: i128, end: Option<i128>, Ghost(n): Ghost<int>)
    -> (r: Option<(&'static [u8], usize, usize)>)
    requires tcol_wf(*col, n), flat_text(*col), bytes_fit(*col), (id as int) < n, sub_par_ok(start, end),
    ensures
        r matches Some((b, lo, hi)) ==> lo <= hi <= b@.len() && tcol_value(*col, id as int) is Text
            && b@.subrange(lo as int, hi as int) == sub_text(tcol_value(*col, id as int)->Text_0, start, end),
    no_unwind
{
    let (b, lo, hi) = match txt_bounds_nu(col, id, Ghost(n)) {
        Some(x) => x,
        None => { return None; },
    };
    if !crate::agent::expressions::text::literal_like_matcher::ascii_words(b, lo, hi) {
        return None;
    }
    let (p, q) = sub_bounds(hi - lo, start, end);
    proof {
        let row = b@.subrange(lo as int, hi as int);
        lemma_sub_ascii(row, start as int, oend(end));
        assert(row.subrange(p as int, q as int) =~= b@.subrange(lo + p, lo + q));
    }
    Some((b, lo + p, lo + q))
}

/// `sub_kint`, executable (`None`: a non-ASCII row or a longer substring).
pub fn sub_key(col: &TCol, id: usize, start: i128, end: Option<i128>, Ghost(n): Ghost<int>) -> (r: Option<i128>)
    requires tcol_wf(*col, n), flat_text(*col), bytes_fit(*col), (id as int) < n, sub_par_ok(start, end),
    ensures r matches Some(x) ==> sub_kint(*col, id as int, start, end) == Some(x as int),
    no_unwind
{
    let (b, lo, hi) = match sub_slice(col, id, start, end, Ghost(n)) {
        Some(x) => x,
        None => { return None; },
    };
    if hi - lo > SUB_KEY_MAX {
        return None;
    }
    let mut acc: i128 = 0;
    let mut i: usize = lo;
    while i < hi
        invariant
            lo <= i <= hi <= b@.len(),
            0 <= acc,
            acc as int == kenc(b@.subrange(lo as int, i as int)),
        decreases hi - i,
    {
        if acc > 0x1_0000_0000_0000_0000_0000i128 {
            return None;
        }
        proof {
            assert(acc * 257 <= 0x1_0000_0000_0000_0000_0000i128 * 257) by (nonlinear_arith)
                requires 0 <= acc <= 0x1_0000_0000_0000_0000_0000i128;
            let s1 = b@.subrange(lo as int, i + 1);
            assert(s1.drop_last() =~= b@.subrange(lo as int, i as int));
            assert(s1.last() == b@[i as int]);
        }
        acc = acc * 257 + b[i] as i128 + 1;
        i = i + 1;
    }
    Some(acc)
}

} // verus!
