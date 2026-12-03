//! Country-code group ids of customer rows (`normal::grp` of `SUBSTRING(c_phone, 1, 2)` as a byte: the first
//! parameter slot equal to the code, `NONE` = 7 when none).
//!
//! - `fast_code` (worker-safe): a phone starting with two ASCII bytes followed by the end or a character start
//!   has those two bytes as its code (`common::prefix2`); their group id is read from a 16384-entry table indexed
//!   by `128 * b0 + b1` (`lut_ok`, built by `build_lut`). Any other phone gives `SLOW`.
//! - `gen_code` (worker-safe, no allocation): any other phone. Its code is the byte prefix that ends at the second
//!   character start after position 0 (`common::prefix2::lemma_prefix2_general`), compared with the seven
//!   parameter texts (`Texts7`, a copy of the binding that tasks can own).
use vstd::prelude::*;
use crate::spec::ast::Literal;
use crate::spec::chars::is_cont;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_params::Params;
use crate::agent::common::prefix2::*;
use crate::agent::tables::*;
use crate::agent::normal::*;
use crate::agent::cols::*;

verus! {

/// Group id of a row whose code matches no parameter.
pub const NONE: u8 = 7;
/// Group id of a row whose code the fast test cannot decide.
pub const SLOW: u8 = 8;

/// The seven parameter texts, in slot order.
#[derive(Clone, Copy)]
pub struct Texts7 {
    pub t0: &'static [u8],
    pub t1: &'static [u8],
    pub t2: &'static [u8],
    pub t3: &'static [u8],
    pub t4: &'static [u8],
    pub t5: &'static [u8],
    pub t6: &'static [u8],
}

/// The texts are the binding's parameter texts.
pub open spec fn texts_ok(t: Texts7, ps: Seq<Literal>) -> bool {
    &&& t.t0@ == pt(ps, 0) && t.t1@ == pt(ps, 1) && t.t2@ == pt(ps, 2) && t.t3@ == pt(ps, 3)
    &&& t.t4@ == pt(ps, 4) && t.t5@ == pt(ps, 5) && t.t6@ == pt(ps, 6)
}

/// The binding's parameter texts.
pub fn texts_of(params: &Params) -> (t: Texts7)
    ensures texts_ok(t, params@),
{
    Texts7 { t0: params.p0, t1: params.p1, t2: params.p2, t3: params.p3, t4: params.p4, t5: params.p5, t6: params.p6 }
}

/// The text of slot `k`.
fn text_at(t: &Texts7, k: usize) -> (p: &'static [u8])
    requires k < 7,
    ensures
        k == 0 ==> p@ == t.t0@, k == 1 ==> p@ == t.t1@, k == 2 ==> p@ == t.t2@, k == 3 ==> p@ == t.t3@,
        k == 4 ==> p@ == t.t4@, k == 5 ==> p@ == t.t5@, k == 6 ==> p@ == t.t6@,
    no_unwind
{
    if k == 0 { t.t0 } else if k == 1 { t.t1 } else if k == 2 { t.t2 } else if k == 3 { t.t3 }
    else if k == 4 { t.t4 } else if k == 5 { t.t5 } else { t.t6 }
}

/// The group id of customer row `i` as a byte.
pub open spec fn gid(sv: StoresView, ps: Seq<Literal>, i: int) -> u8 { grp(ps, code_of(sv, i)) as u8 }

/// The two bytes of table index `k`.
pub open spec fn key_text(k: int) -> Seq<u8> { seq![(k / 128) as u8, (k % 128) as u8] }

/// Entry `128 * b0 + b1` is the group id of the code `b0 b1` (both ASCII).
pub open spec fn lut_ok(lut: Seq<u8>, ps: Seq<Literal>) -> bool {
    &&& lut.len() == 16384
    &&& forall|k: int| 0 <= k < 16384 ==> #[trigger] lut[k] == grp(ps, key_text(k)) as u8
}

/// The text of parameter slot `k`.
#[verifier::spinoff_prover]
pub fn param_at(params: &Params, k: usize) -> (p: &'static [u8])
    requires k < 7,
    ensures p@ == pt(params@, k as int),
{
    if k == 0 { params.p0 } else if k == 1 { params.p1 } else if k == 2 { params.p2 } else if k == 3 { params.p3 }
    else if k == 4 { params.p4 } else if k == 5 { params.p5 } else { params.p6 }
}

/// Whether the text `p` is exactly the two bytes `b0 b1`.
#[verifier::spinoff_prover]
fn pair_eq(p: &[u8], b0: u8, b1: u8) -> (r: bool)
    ensures r == (p@ == seq![b0, b1]),
{
    if p.len() != 2 {
        return false;
    }
    let r = p[0] == b0 && p[1] == b1;
    proof {
        if r { assert(p@ =~= seq![b0, b1]); }
        if p@ == seq![b0, b1] { assert(p@[0] == b0 && p@[1] == b1); }
    }
    r
}

/// The group id of the code `b0 b1`.
#[verifier::spinoff_prover]
fn grp_pair(params: &Params, b0: u8, b1: u8) -> (g: u8)
    ensures g == grp(params@, seq![b0, b1]) as u8,
{
    let ghost t = seq![b0, b1];
    if pair_eq(param_at(params, 0), b0, b1) { 0 }
    else if pair_eq(param_at(params, 1), b0, b1) { 1 }
    else if pair_eq(param_at(params, 2), b0, b1) { 2 }
    else if pair_eq(param_at(params, 3), b0, b1) { 3 }
    else if pair_eq(param_at(params, 4), b0, b1) { 4 }
    else if pair_eq(param_at(params, 5), b0, b1) { 5 }
    else if pair_eq(param_at(params, 6), b0, b1) { 6 }
    else { NONE }
}

/// The group-id table of all two-byte ASCII codes.
#[verifier::spinoff_prover]
pub fn build_lut(params: &Params) -> (lut: Vec<u8>)
    ensures lut_ok(lut@, params@),
{
    let mut lut: Vec<u8> = Vec::with_capacity(16384);
    let mut k: usize = 0;
    while k < 16384
        invariant
            k <= 16384,
            lut@.len() == k,
            forall|j: int| 0 <= j < k ==> #[trigger] lut@[j] == grp(params@, key_text(j)) as u8,
        decreases 16384 - k,
    {
        let b0 = (k / 128) as u8;
        let b1 = (k % 128) as u8;
        let g = grp_pair(params, b0, b1);
        proof { assert(key_text(k as int) == seq![b0, b1]); }
        lut.push(g);
        k = k + 1;
    }
    lut
}

/// The group id of customer row `i` by the fast test, or `SLOW`.
#[verifier::spinoff_prover]
pub fn fast_code(c: &Cols, lut: &Vec<u8>, i: usize, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (g: u8)
    requires cols_ok(*c, sv), lut_ok(lut@, ps), i < c.nc,
    ensures g == SLOW || g == gid(sv, ps, i as int),
    no_unwind
{
    proof { lemma_phone_range(*c, sv, i as int); }
    let a = c.poffs[i];
    let b = c.poffs[i + 1];
    if b - a < 2 {
        return SLOW;
    }
    let au = a as usize;
    let bu = b as usize;
    let b0 = c.pbytes[au];
    let b1 = c.pbytes[au + 1];
    if b0 >= 0x80 || b1 >= 0x80 {
        return SLOW;
    }
    let ghost ph = phone(sv, i as int);
    proof {
        assert(ph.len() == bu - au);
        assert(ph[0] == b0 && ph[1] == b1);
    }
    if bu - au > 2 {
        let b2 = c.pbytes[au + 2];
        if 0x80 <= b2 && b2 < 0xC0 {
            return SLOW;
        }
        proof { assert(ph[2] == b2); assert(!crate::spec::chars::is_cont(ph[2])); }
    }
    proof {
        lemma_prefix2_ascii(ph);
        assert(ph.subrange(0, 2) =~= seq![b0, b1]);
    }
    let key = (b0 as usize) * 128 + (b1 as usize);
    proof {
        assert(key / 128 == b0 as usize && key % 128 == b1 as usize);
        assert(key_text(key as int) =~= seq![b0, b1]);
    }
    lut[key]
}

/// Whether the text `p` equals the bytes `bytes[a..e)`.
#[verifier::spinoff_prover]
fn range_eq(p: &[u8], bytes: &[u8], a: usize, e: usize) -> (r: bool)
    requires a <= e <= bytes@.len(),
    ensures r == (p@ == bytes@.subrange(a as int, e as int)),
{
    let n = p.len();
    if n != e - a {
        return false;
    }
    // the last byte first: codes of one script often differ only there
    if n > 0 && p[n - 1] != bytes[e - 1] {
        proof { assert(bytes@.subrange(a as int, e as int)[n - 1] == bytes@[e - 1]); }
        return false;
    }
    let mut j: usize = 0;
    while j < p.len()
        invariant
            a <= e <= bytes@.len(), p@.len() == e - a, j <= p@.len(),
            forall|m: int| 0 <= m < j ==> p@[m] == bytes@[a + m],
        decreases p@.len() - j,
    {
        if p[j] != bytes[a + j] {
            proof { assert(bytes@.subrange(a as int, e as int)[j as int] == bytes@[a + j]); }
            return false;
        }
        j = j + 1;
    }
    proof { assert(p@ =~= bytes@.subrange(a as int, e as int)); }
    true
}

/// The group id of the code `bytes[a..e)`.
#[verifier::spinoff_prover]
fn grp_range(t: &Texts7, bytes: &[u8], a: usize, e: usize, Ghost(ps): Ghost<Seq<Literal>>) -> (g: u8)
    requires a <= e <= bytes@.len(), texts_ok(*t, ps),
    ensures g == grp(ps, bytes@.subrange(a as int, e as int)) as u8,
{
    if range_eq(text_at(t, 0), bytes, a, e) { 0 }
    else if range_eq(text_at(t, 1), bytes, a, e) { 1 }
    else if range_eq(text_at(t, 2), bytes, a, e) { 2 }
    else if range_eq(text_at(t, 3), bytes, a, e) { 3 }
    else if range_eq(text_at(t, 4), bytes, a, e) { 4 }
    else if range_eq(text_at(t, 5), bytes, a, e) { 5 }
    else if range_eq(text_at(t, 6), bytes, a, e) { 6 }
    else { NONE }
}

/// The first character start after position `from` of `bytes[a..b)` (relative to `a`), or `b - a`.
#[verifier::spinoff_prover]
fn next_start(bytes: &[u8], a: usize, b: usize, from: usize) -> (p: usize)
    requires a <= b <= bytes@.len(), from < b - a,
    ensures
        from < p <= b - a,
        p == b - a || !is_cont(bytes@[a + p]),
        forall|j: int| from < j < p ==> is_cont(#[trigger] bytes@[a + j]),
    no_unwind
{
    let mut p = from + 1;
    while p < b - a && 0x80 <= bytes[a + p] && bytes[a + p] < 0xC0
        invariant
            a <= b <= bytes@.len(), from < p <= b - a,
            forall|j: int| from < j < p ==> is_cont(#[trigger] bytes@[a + j]),
        decreases b - a - p,
    {
        p = p + 1;
    }
    p
}

/// The group id of customer row `i` for any phone: its code is the phone's prefix up to the second character
/// start after position 0 (or the whole phone).
#[verifier::spinoff_prover]
pub fn gen_code(c: &Cols, t: &Texts7, i: usize, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (g: u8)
    requires cols_ok(*c, sv), texts_ok(*t, ps), i < c.nc,
    ensures g == gid(sv, ps, i as int),
{
    proof { lemma_phone_range(*c, sv, i as int); }
    let a = c.poffs[i] as usize;
    let b = c.poffs[i + 1] as usize;
    let ghost ph = phone(sv, i as int);
    let e: usize = if b == a {
        proof { lemma_prefix2_general(ph, 0, 0); }
        0
    } else {
        let p1 = next_start(c.pbytes, a, b, 0);
        if p1 == b - a {
            proof {
                assert forall|j: int| 1 <= j < p1 implies is_cont(#[trigger] ph[j]) by { assert(ph[j] == c.pbytes@[a + j]); }
                lemma_prefix2_general(ph, p1 as int, p1 as int);
            }
            p1
        } else {
            let e = next_start(c.pbytes, a, b, p1);
            proof {
                assert forall|j: int| 1 <= j < p1 implies is_cont(#[trigger] ph[j]) by { assert(ph[j] == c.pbytes@[a + j]); }
                assert forall|j: int| p1 < j < e implies is_cont(#[trigger] ph[j]) by { assert(ph[j] == c.pbytes@[a + j]); }
                assert(ph[p1 as int] == c.pbytes@[a + p1]);
                if e < b - a { assert(ph[e as int] == c.pbytes@[a + e]); }
                lemma_prefix2_general(ph, p1 as int, e as int);
            }
            e
        }
    };
    proof { assert(ph.subrange(0, e as int) =~= c.pbytes@.subrange(a as int, a + e)); }
    grp_range(t, c.pbytes, a, a + e, Ghost(ps))
}

} // verus!
