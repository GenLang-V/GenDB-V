//! Column encoders: each turns one source column (a whole-column slice of the flat source, with its validity when
//! nullable) into its fixed slots of parts and returns its layout entries (kind, first part, scale, validity part,
//! key index status, biased smallest key, index starts part, index permutation part). The slots by type class:
//! integer `[I32, starts, perm]`, bigint `[I32, I64, starts, perm]`, numeric `[I32, I64, I128]`, date `[I32]`, text
//! `[codes, U64 offsets, U8 bytes, U32 offsets, I64 offsets]`, then the validity slot of a nullable column. Integers
//! and dates are copied as they are (a bigint narrowed to I32 when the plan asks and every value fits); numerics as
//! I32 coefficients (plan, every value fits), I64 (NOT NULL, every value fits) or I128; text as a sorted dictionary
//! with one code per row in the narrowest unsigned width that holds the entry count (the code of NULL), or (plan,
//! NOT NULL) a small sorted dictionary with U8 codes, else plain U32 / I64 offsets. Part positions count the layout
//! part 0 (`data.len() + 1`).
use vstd::prelude::*;
use crate::gendb_abi::OwnedPart;
use crate::gendb_entry::layout::{owned_part_view, PartView};
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS};
use crate::gendb_entry::runtime::QueryError;
use crate::gendb_entry::source_check::date32_val;
use crate::spec::types::Column;
use crate::spec::value::Val;
use crate::spec::text::lex_cmp;
use super::own::iface::{KIND_DICT, KIND_INT32, KIND_INT64, KIND_NUM32, KIND_NUM64, KIND_NUM128, KIND_DATE, KIND_SDICT,
    KIND_TEXT32, KIND_TEXT64, NO_PART, IX_NONE, IX_PERM, IX_SORTED, LO_BIAS};
use super::own::iface::{enc_ok, enc_value, kind_fits, code_width_ok, is_code_part, code_len, code_at, dict_ok,
    entry_at, entry32_at, text64_at, u64s, u32s, u8s, i64s, ix_held, vindex_ok, is_text_kind, enc_width, sdict_wf,
    text32_wf, text64_wf};
use super::sort::{SortOrder, TextOrder};
use super::dict::{build_text_dict, emit_text_list, lemma_emitted_sorted, row_in, dict_ids_ok, codes_ok};
use super::text::{text_entry, text_parts_wf, text_strictly_sorted};
use super::ints::{fits_i32, fits_i32_wide, narrow_to_i32, narrow_wide_to_i32, all_i32, all_i32_wide};
use super::plain::{src_text_ok, src_text, rebase_u32, rebase_i64, lemma_rebased_rows};
use super::small::dict_encode;

verus! {

/// The eight layout entries of one column.
pub struct LayoutEntry {
    pub kind: u64,
    pub first: u64,
    pub scale: u64,
    pub valid: u64,
    pub ixs: u64,
    pub ixlo: u64,
    pub ixsp: u64,
    pub ixpp: u64,
}

/// A key index built over a column: smallest key, sorted flag, bucket starts, permutation.
pub struct BuiltIx {
    pub lo: i64,
    pub sorted: bool,
    pub starts: Vec<u32>,
    pub perm: Vec<u32>,
}

/// `b` is a sound and complete key index of the column values `vs`, its keys in the `i32` range.
pub open spec fn built_ok(b: BuiltIx, vs: Seq<Val>) -> bool {
    &&& i32::MIN <= b.lo <= i32::MAX
    &&& b.starts@.len() <= u32::MAX
    &&& vs.len() < u32::MAX
    &&& vindex_ok(b.lo as int, b.sorted, b.starts@, b.perm@, vs)
}

// ------------------------------------------------------------------------------------------------ specs

/// The parts written so far as the stored parts hold them: part 0 (the layout, written last) a placeholder, then
/// the data parts.
pub open spec fn full_view(data: Seq<OwnedPart>) -> Seq<PartView> {
    Seq::new((data.len() + 1) as nat, |i: int| if i == 0 { PartView::U64(Seq::empty()) } else { owned_part_view(data[i - 1]) })
}

/// `d1` is a prefix of `d2`.
pub open spec fn prefix(d1: Seq<OwnedPart>, d2: Seq<OwnedPart>) -> bool {
    &&& d1.len() <= d2.len()
    &&& forall|i: int| 0 <= i < d1.len() ==> #[trigger] d1[i] == d2[i]
}

/// `d2` extends `d1` by at most eight parts.
pub open spec fn grows(d1: Seq<OwnedPart>, d2: Seq<OwnedPart>) -> bool {
    &&& prefix(d1, d2)
    &&& d2.len() <= d1.len() + 8
}

/// The layout entries `e` name a well-formed encoding (outside part 0) of the values `vs`, and its key index (if
/// any) is sound and complete.
pub open spec fn enc_vals(ps: Seq<PartView>, e: LayoutEntry, vs: Seq<Val>) -> bool {
    &&& 1 <= e.first
    &&& (e.valid == NO_PART || 1 <= e.valid)
    &&& (e.ixs == IX_NONE || (1 <= e.ixsp && 1 <= e.ixpp))
    &&& enc_ok(ps, e.kind, e.first as int, e.scale, e.valid, vs.len() as int)
    &&& forall|i: int| 0 <= i < vs.len() ==> #[trigger] vs[i] == enc_value(ps, e.kind, e.first as int, e.scale, e.valid, i)
    &&& ix_held(ps, vs, e.ixs, e.ixlo, e.ixsp, e.ixpp)
}

/// `enc_vals`, by an encoding that fits the declared column `col`.
pub open spec fn col_ok(ps: Seq<PartView>, e: LayoutEntry, vs: Seq<Val>, col: Column) -> bool {
    &&& enc_vals(ps, e, vs)
    &&& kind_fits(e.kind, e.scale, e.valid, col.ty, col.nullable)
}

/// Value `x` of row `i`, or NULL when the validity given says so.
pub open spec fn opt_val(valid: Option<&'static [u8]>, i: int, x: Val) -> Val {
    match valid {
        Some(vb) => if vb@[i] == 0 { Val::Null } else { x },
        None => x,
    }
}

/// The validity given (if any) has `n` bytes.
pub open spec fn opt_len(valid: Option<&'static [u8]>, n: int) -> bool {
    match valid {
        Some(vb) => vb@.len() == n,
        None => true,
    }
}

/// The code of row `i`: its dictionary position, or `entries` (NULL) for a row outside the dictionary.
pub open spec fn code_of(codes: Seq<u64>, valid: Seq<u8>, nullable: bool, entries: u64, i: int) -> int {
    if row_in(valid, nullable, i) { codes[i] as int } else { entries as int }
}

/// The views of a prefix stay.
pub proof fn lemma_view_prefix(d1: Seq<OwnedPart>, d2: Seq<OwnedPart>)
    requires prefix(d1, d2),
    ensures forall|i: int| 1 <= i <= d1.len() ==> #[trigger] full_view(d2)[i] == full_view(d1)[i],
{
    assert forall|i: int| 1 <= i <= d1.len() implies #[trigger] full_view(d2)[i] == full_view(d1)[i] by {
        assert(d1[i - 1] == d2[i - 1]);
    }
}

/// A prefix of a prefix.
pub proof fn lemma_prefix_trans(d1: Seq<OwnedPart>, d2: Seq<OwnedPart>, d3: Seq<OwnedPart>)
    requires prefix(d1, d2), prefix(d2, d3),
    ensures prefix(d1, d3),
{
    assert forall|i: int| 0 <= i < d1.len() implies #[trigger] d1[i] == d3[i] by {
        assert(d1[i] == d2[i]);
        assert(d2[i] == d3[i]);
    }
}

/// An encoding stays the same when parts are only added after it (part 0 aside).
pub proof fn lemma_enc_vals_extend(ps1: Seq<PartView>, ps2: Seq<PartView>, e: LayoutEntry, vs: Seq<Val>)
    requires
        enc_vals(ps1, e, vs),
        ps1.len() <= ps2.len(),
        forall|i: int| 1 <= i < ps1.len() ==> #[trigger] ps2[i] == ps1[i],
    ensures
        enc_vals(ps2, e, vs),
{
    let p = e.first as int;
    let v = e.valid;
    assert(ps2[p] == ps1[p]);
    if is_text_kind(e.kind) {
        assert(ps2[p + 1] == ps1[p + 1]);
        assert(ps2[p + 2] == ps1[p + 2]);
        assert(ps2[p + 3] == ps1[p + 3]);
        assert(ps2[p + 4] == ps1[p + 4]);
    }
    if v != NO_PART {
        assert(ps2[v as int] == ps1[v as int]);
    }
    if e.ixs != IX_NONE {
        assert(ps2[e.ixsp as int] == ps1[e.ixsp as int]);
        assert(ps2[e.ixpp as int] == ps1[e.ixpp as int]);
    }
    assert forall|i: int| 0 <= i < vs.len() implies #[trigger] vs[i] == enc_value(ps2, e.kind, p, e.scale, v, i) by {
        assert(vs[i] == enc_value(ps1, e.kind, p, e.scale, v, i));
    }
}

/// `enc_vals` survives adding parts.
pub proof fn lemma_enc_vals_prefix(d1: Seq<OwnedPart>, d2: Seq<OwnedPart>, e: LayoutEntry, vs: Seq<Val>)
    requires
        enc_vals(full_view(d1), e, vs),
        prefix(d1, d2),
    ensures
        enc_vals(full_view(d2), e, vs),
{
    lemma_view_prefix(d1, d2);
    let (ps1, ps2) = (full_view(d1), full_view(d2));
    assert forall|i: int| 1 <= i < ps1.len() implies #[trigger] ps2[i] == ps1[i] by {}
    lemma_enc_vals_extend(ps1, ps2, e, vs);
}

/// `col_ok` survives adding parts.
pub proof fn lemma_col_ok_grow(d1: Seq<OwnedPart>, d2: Seq<OwnedPart>, e: LayoutEntry, vs: Seq<Val>, col: Column)
    requires
        col_ok(full_view(d1), e, vs, col),
        prefix(d1, d2),
    ensures
        col_ok(full_view(d2), e, vs, col),
{
    lemma_enc_vals_prefix(d1, d2, e, vs);
}

// ------------------------------------------------------------------------------------------------ helpers

/// The next part position (part 0 is the layout).
fn next_pos(data: &Vec<OwnedPart>) -> (p: u64)
    requires data@.len() < 0x1000_0000,
    ensures p == data@.len() + 1,
{
    (data.len() + 1) as u64
}

/// An empty I64 part (an unused slot).
pub fn empty_slot() -> (r: OwnedPart)
    ensures r matches OwnedPart::I64(v) && v@.len() == 0,
{
    OwnedPart::I64(Vec::new())
}

/// Push one part.
fn push_part(data: &mut Vec<OwnedPart>, x: OwnedPart) -> (p: u64)
    requires old(data)@.len() < 0x1000_0000,
    ensures
        final(data)@ == old(data)@.push(x),
        prefix(old(data)@, final(data)@),
        p == old(data)@.len() + 1,
        full_view(final(data)@)[p as int] == owned_part_view(x),
{
    let p = next_pos(data);
    data.push(x);
    p
}

/// The index slots of an integer column (bucket starts, permutation; empty parts and status none without an index)
/// and then its validity slot when nullable.
fn push_tail(data: &mut Vec<OwnedPart>, with_ix: bool, ix: Option<BuiltIx>, valid: Option<&'static [u8]>,
    Ghost(vs): Ghost<Seq<Val>>) -> (r: (u64, u64, u64, u64, u64))
    requires
        old(data)@.len() < 0x0fff_0100,
        ix is Some ==> with_ix,
        ix matches Some(b) ==> built_ok(b, vs),
    ensures
        prefix(old(data)@, final(data)@),
        final(data)@.len() <= old(data)@.len() + 3,
        ix_held(full_view(final(data)@), vs, r.0, r.1, r.2, r.3),
        r.0 == IX_NONE || (1 <= r.2 && 1 <= r.3),
        valid is None ==> r.4 == NO_PART,
        valid matches Some(vb) ==> 1 <= r.4 <= final(data)@.len() && full_view(final(data)@)[r.4 as int] == PartView::U8(vb@),
{
    let ghost d0 = data@;
    let (st, lb, sp, pp) = if with_ix {
        match ix {
            Some(b) => {
                let ghost bs = b.starts@;
                let ghost bp = b.perm@;
                let lb = (b.lo + LO_BIAS as i64) as u64;
                let st = if b.sorted { IX_SORTED } else { IX_PERM };
                let sp = push_part(data, OwnedPart::U32(b.starts));
                let ghost d1 = data@;
                let pp = push_part(data, OwnedPart::U32(b.perm));
                proof {
                    lemma_view_prefix(d1, data@);
                    let ps = full_view(data@);
                    assert(ps[sp as int] == PartView::U32(bs));
                    assert(ps[pp as int] == PartView::U32(bp));
                    assert(lb - LO_BIAS == b.lo);
                    lemma_prefix_trans(d0, d1, data@);
                }
                (st, lb, sp, pp)
            },
            None => {
                let ghost d1 = data@;
                push_part(data, OwnedPart::U32(Vec::new()));
                let ghost d2 = data@;
                push_part(data, OwnedPart::U32(Vec::new()));
                proof {
                    lemma_prefix_trans(d1, d2, data@);
                }
                (IX_NONE, 0, NO_PART, NO_PART)
            },
        }
    } else {
        (IX_NONE, 0, NO_PART, NO_PART)
    };
    let ghost d1 = data@;
    proof {
        assert(ix_held(full_view(d1), vs, st, lb, sp, pp));
    }
    let v = match valid {
        Some(vb) => {
            let x = vstd::slice::slice_to_vec(vb);
            let ghost xv = x@;
            let p = push_part(data, OwnedPart::U8(x));
            proof {
                assert(xv == vb@);
            }
            p
        },
        None => NO_PART,
    };
    proof {
        lemma_view_prefix(d1, data@);
        lemma_prefix_trans(d0, d1, data@);
        if st != IX_NONE {
            assert(full_view(data@)[sp as int] == full_view(d1)[sp as int]);
            assert(full_view(data@)[pp as int] == full_view(d1)[pp as int]);
        }
    }
    (st, lb, sp, pp, v)
}

// ------------------------------------------------------------------------------------------------ encoders

/// An integer (`integer`, I32, slots `[I32, starts, perm]`) or date (I32 days, slot `[I32]`) column.
pub fn encode_i32(data: &mut Vec<OwnedPart>, vals: &'static [i32], kind: u64, valid: Option<&'static [u8]>,
    ix: Option<BuiltIx>, Ghost(vs): Ghost<Seq<Val>>) -> (e: LayoutEntry)
    requires
        old(data)@.len() < 0x0fff_0000,
        kind == KIND_INT32 || kind == KIND_DATE,
        kind == KIND_DATE ==> ix is None,
        ix matches Some(b) ==> built_ok(b, vs),
        vs.len() == vals@.len(),
        opt_len(valid, vs.len() as int),
        forall|i: int| 0 <= i < vs.len() ==> #[trigger] vs[i]
            == opt_val(valid, i, if kind == KIND_INT32 { Val::Int(vals@[i] as int) } else { date32_val(vals@[i]) }),
    ensures
        grows(old(data)@, final(data)@),
        enc_vals(full_view(final(data)@), e, vs),
        e.kind == kind, e.scale == 0, e.valid != NO_PART ==> valid is Some,
{
    let ghost d0 = data@;
    let x = vstd::slice::slice_to_vec(vals);
    let ghost xv = x@;
    let first = push_part(data, OwnedPart::I32(x));
    let ghost d1 = data@;
    let (st, lb, sp, pp, v) = push_tail(data, kind == KIND_INT32, ix, valid, Ghost(vs));
    let e = LayoutEntry { kind, first, scale: 0, valid: v, ixs: st, ixlo: lb, ixsp: sp, ixpp: pp };
    proof {
        lemma_view_prefix(d1, data@);
        lemma_prefix_trans(d0, d1, data@);
        let ps = full_view(data@);
        assert(xv == vals@);
        assert(ps[first as int] == PartView::I32(vals@));
        assert forall|i: int| 0 <= i < vs.len() implies #[trigger] vs[i] == enc_value(ps, e.kind, e.first as int, e.scale, e.valid, i) by {
        }
    }
    e
}

/// A `bigint` column (slots `[I32, I64, starts, perm]`): I32 when `narrow`, NOT NULL and every value fits, else I64.
pub fn encode_i64(data: &mut Vec<OwnedPart>, vals: &'static [i64], narrow: bool, valid: Option<&'static [u8]>,
    ix: Option<BuiltIx>, Ghost(vs): Ghost<Seq<Val>>) -> (e: LayoutEntry)
    requires
        old(data)@.len() < 0x0fff_0000,
        ix matches Some(b) ==> built_ok(b, vs),
        vs.len() == vals@.len(),
        opt_len(valid, vs.len() as int),
        forall|i: int| 0 <= i < vs.len() ==> #[trigger] vs[i] == opt_val(valid, i, Val::Int(vals@[i] as int)),
    ensures
        grows(old(data)@, final(data)@),
        enc_vals(full_view(final(data)@), e, vs),
        e.kind == KIND_INT64 || e.kind == KIND_INT32, e.scale == 0, e.valid != NO_PART ==> valid is Some,
{
    let ghost d0 = data@;
    let small = narrow && valid.is_none() && fits_i32(vals);
    let (kind, first) = if small {
        let x = narrow_to_i32(vals);
        let ghost xv = x@;
        let p = push_part(data, OwnedPart::I32(x));
        let ghost d1 = data@;
        push_part(data, OwnedPart::I64(Vec::new()));
        proof {
            lemma_view_prefix(d1, data@);
            lemma_prefix_trans(d0, d1, data@);
            assert(full_view(data@)[p as int] == PartView::I32(xv));
            assert forall|i: int| 0 <= i < vs.len() implies #[trigger] vs[i] == Val::Int(xv[i] as int) by {}
        }
        (KIND_INT32, p)
    } else {
        let p0 = push_part(data, OwnedPart::I32(Vec::new()));
        let ghost d1 = data@;
        let x = vstd::slice::slice_to_vec(vals);
        let ghost xv = x@;
        let p = push_part(data, OwnedPart::I64(x));
        proof {
            lemma_prefix_trans(d0, d1, data@);
            assert(xv == vals@);
            assert(full_view(data@)[p as int] == PartView::I64(vals@));
        }
        (KIND_INT64, p)
    };
    let ghost d1 = data@;
    let ghost pv = full_view(d1)[first as int];
    let (st, lb, sp, pp, v) = push_tail(data, true, ix, valid, Ghost(vs));
    let e = LayoutEntry { kind, first, scale: 0, valid: v, ixs: st, ixlo: lb, ixsp: sp, ixpp: pp };
    proof {
        lemma_view_prefix(d1, data@);
        lemma_prefix_trans(d0, d1, data@);
        let ps = full_view(data@);
        assert(ps[first as int] == pv);
        assert forall|i: int| 0 <= i < vs.len() implies #[trigger] vs[i] == enc_value(ps, e.kind, e.first as int, e.scale, e.valid, i) by {
        }
    }
    e
}

/// Every coefficient fits `i64`.
fn fits_i64(vals: &'static [i128]) -> (r: bool)
    ensures r == forall|i: int| 0 <= i < vals@.len() ==> i64::MIN <= #[trigger] vals@[i] <= i64::MAX,
{
    let n = vals.len();
    let mut i: usize = 0;
    while i < n
        invariant
            n == vals@.len(), i <= n,
            forall|k: int| 0 <= k < i ==> i64::MIN <= #[trigger] vals@[k] <= i64::MAX,
        decreases n - i,
    {
        let x = vals[i];
        if x < i64::MIN as i128 || x > i64::MAX as i128 {
            return false;
        }
        i = i + 1;
    }
    true
}

/// The coefficients as `i64` (every one fits).
fn narrow_i64(vals: &'static [i128]) -> (r: Vec<i64>)
    requires forall|i: int| 0 <= i < vals@.len() ==> i64::MIN <= #[trigger] vals@[i] <= i64::MAX,
    ensures r@.len() == vals@.len(), forall|i: int| 0 <= i < vals@.len() ==> #[trigger] r@[i] as int == vals@[i] as int,
{
    let n = vals.len();
    let mut r: Vec<i64> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            n == vals@.len(), i <= n, r@.len() == i,
            forall|k: int| 0 <= k < vals@.len() ==> i64::MIN <= #[trigger] vals@[k] <= i64::MAX,
            forall|k: int| 0 <= k < i ==> #[trigger] r@[k] as int == vals@[k] as int,
        decreases n - i,
    {
        r.push(vals[i] as i64);
        i = i + 1;
    }
    r
}

/// A numeric column (slots `[I32, I64, I128]`, then validity): I32 coefficients when `narrow`, NOT NULL and every
/// value fits; I64 when NOT NULL and every value fits; else I128.
pub fn encode_numeric(data: &mut Vec<OwnedPart>, vals: &'static [i128], scale: u32, narrow: bool,
    valid: Option<&'static [u8]>, Ghost(vs): Ghost<Seq<Val>>) -> (e: LayoutEntry)
    requires
        old(data)@.len() < 0x0fff_0000,
        vs.len() == vals@.len(),
        opt_len(valid, vs.len() as int),
        forall|i: int| 0 <= i < vs.len() ==> #[trigger] vs[i]
            == opt_val(valid, i, Val::Num { coeff: vals@[i] as int, scale: scale as nat }),
    ensures
        grows(old(data)@, final(data)@),
        enc_vals(full_view(final(data)@), e, vs),
        e.kind == KIND_NUM32 || e.kind == KIND_NUM64 || e.kind == KIND_NUM128, e.scale == scale as u64,
        e.valid != NO_PART ==> valid is Some,
{
    let ghost d0 = data@;
    if valid.is_none() && narrow && fits_i32_wide(vals) {
        let x = narrow_wide_to_i32(vals);
        let ghost xv = x@;
        let p = push_part(data, OwnedPart::I32(x));
        let ghost d1 = data@;
        push_part(data, OwnedPart::I64(Vec::new()));
        let ghost d2 = data@;
        push_part(data, OwnedPart::I128(Vec::new()));
        let e = LayoutEntry { kind: KIND_NUM32, first: p, scale: scale as u64, valid: NO_PART, ixs: IX_NONE, ixlo: 0,
            ixsp: NO_PART, ixpp: NO_PART };
        proof {
            lemma_prefix_trans(d1, d2, data@);
            lemma_view_prefix(d1, data@);
            lemma_prefix_trans(d0, d1, data@);
            let ps = full_view(data@);
            assert(ps[p as int] == PartView::I32(xv));
            assert forall|i: int| 0 <= i < vs.len() implies #[trigger] vs[i] == enc_value(ps, e.kind, e.first as int, e.scale, e.valid, i) by {
                assert(xv[i] as int == vals@[i] as int);
            }
        }
        e
    } else if valid.is_none() && fits_i64(vals) {
        let p0 = push_part(data, OwnedPart::I32(Vec::new()));
        let ghost d1 = data@;
        let x = narrow_i64(vals);
        let ghost xv = x@;
        let p = push_part(data, OwnedPart::I64(x));
        let ghost d2 = data@;
        push_part(data, OwnedPart::I128(Vec::new()));
        let e = LayoutEntry { kind: KIND_NUM64, first: p, scale: scale as u64, valid: NO_PART, ixs: IX_NONE, ixlo: 0,
            ixsp: NO_PART, ixpp: NO_PART };
        proof {
            lemma_view_prefix(d2, data@);
            lemma_prefix_trans(d1, d2, data@);
            lemma_prefix_trans(d0, d1, data@);
            let ps = full_view(data@);
            assert(ps[p as int] == PartView::I64(xv));
            assert forall|i: int| 0 <= i < vs.len() implies #[trigger] vs[i] == enc_value(ps, e.kind, e.first as int, e.scale, e.valid, i) by {
                assert(xv[i] as int == vals@[i] as int);
            }
        }
        e
    } else {
        push_part(data, OwnedPart::I32(Vec::new()));
        let ghost d1 = data@;
        push_part(data, OwnedPart::I64(Vec::new()));
        let ghost d2 = data@;
        let x = vstd::slice::slice_to_vec(vals);
        let ghost xv = x@;
        let p = push_part(data, OwnedPart::I128(x));
        let ghost d3 = data@;
        let (_st, _lb, _sp, _pp, v) = push_tail(data, false, None, valid, Ghost(vs));
        let e = LayoutEntry { kind: KIND_NUM128, first: p, scale: scale as u64, valid: v, ixs: IX_NONE, ixlo: 0,
            ixsp: NO_PART, ixpp: NO_PART };
        proof {
            lemma_view_prefix(d3, data@);
            lemma_prefix_trans(d2, d3, data@);
            lemma_prefix_trans(d1, d2, data@);
            lemma_prefix_trans(d0, d1, data@);
            let ps = full_view(data@);
            assert(xv == vals@);
            assert(ps[p as int] == PartView::I128(vals@));
            assert forall|i: int| 0 <= i < vs.len() implies #[trigger] vs[i] == enc_value(ps, e.kind, e.first as int, e.scale, e.valid, i) by {
            }
        }
        e
    }
}

/// The codes in the narrowest of U8 / U16 / U32 / U64 that holds `entries` (the code of NULL): row `i`'s code is
/// `entries` when the row is NULL, else `codes[i]`.
pub fn narrow_codes(codes: &Vec<u64>, valid: &'static [u8], nullable: bool, entries: u64) -> (r: OwnedPart)
    requires
        nullable ==> valid@.len() == codes@.len(),
        entries < u64::MAX,
        forall|i: int| 0 <= i < codes@.len() && row_in(valid@, nullable, i) ==> #[trigger] codes@[i] < entries,
    ensures
        is_code_part(owned_part_view(r)),
        code_len(owned_part_view(r)) == codes@.len(),
        code_width_ok(owned_part_view(r), entries as int + 1),
        forall|i: int| 0 <= i < codes@.len() ==> #[trigger] code_at(owned_part_view(r), i) == code_of(codes@, valid@, nullable, entries, i),
{
    let n = codes.len();
    if entries < 0x100 {
        let mut out: Vec<u8> = Vec::with_capacity(n);
        let mut i: usize = 0;
        while i < n
            invariant
                n == codes@.len(), i <= n, out@.len() == i, nullable ==> valid@.len() == n, entries < 0x100,
                forall|k: int| 0 <= k < codes@.len() && row_in(valid@, nullable, k) ==> #[trigger] codes@[k] < entries,
                forall|k: int| 0 <= k < i ==> #[trigger] out@[k] as int == code_of(codes@, valid@, nullable, entries, k),
            decreases n - i,
        {
            let c = if nullable && valid[i] == 0 { entries } else { codes[i] };
            proof { assert(c <= entries); }
            out.push(c as u8);
            i = i + 1;
        }
        let r = OwnedPart::U8(out);
        proof {
            assert forall|k: int| 0 <= k < codes@.len() implies #[trigger] code_at(owned_part_view(r), k) == code_of(codes@, valid@, nullable, entries, k) by {
                assert(out@[k] as int == code_of(codes@, valid@, nullable, entries, k));
            }
        }
        r
    } else if entries < 0x1_0000 {
        let mut out: Vec<u16> = Vec::with_capacity(n);
        let mut i: usize = 0;
        while i < n
            invariant
                n == codes@.len(), i <= n, out@.len() == i, nullable ==> valid@.len() == n, entries < 0x1_0000,
                forall|k: int| 0 <= k < codes@.len() && row_in(valid@, nullable, k) ==> #[trigger] codes@[k] < entries,
                forall|k: int| 0 <= k < i ==> #[trigger] out@[k] as int == code_of(codes@, valid@, nullable, entries, k),
            decreases n - i,
        {
            let c = if nullable && valid[i] == 0 { entries } else { codes[i] };
            proof { assert(c <= entries); }
            out.push(c as u16);
            i = i + 1;
        }
        let r = OwnedPart::U16(out);
        proof {
            assert forall|k: int| 0 <= k < codes@.len() implies #[trigger] code_at(owned_part_view(r), k) == code_of(codes@, valid@, nullable, entries, k) by {
                assert(out@[k] as int == code_of(codes@, valid@, nullable, entries, k));
            }
        }
        r
    } else if entries < 0x1_0000_0000 {
        let mut out: Vec<u32> = Vec::with_capacity(n);
        let mut i: usize = 0;
        while i < n
            invariant
                n == codes@.len(), i <= n, out@.len() == i, nullable ==> valid@.len() == n, entries < 0x1_0000_0000,
                forall|k: int| 0 <= k < codes@.len() && row_in(valid@, nullable, k) ==> #[trigger] codes@[k] < entries,
                forall|k: int| 0 <= k < i ==> #[trigger] out@[k] as int == code_of(codes@, valid@, nullable, entries, k),
            decreases n - i,
        {
            let c = if nullable && valid[i] == 0 { entries } else { codes[i] };
            proof { assert(c <= entries); }
            out.push(c as u32);
            i = i + 1;
        }
        let r = OwnedPart::U32(out);
        proof {
            assert forall|k: int| 0 <= k < codes@.len() implies #[trigger] code_at(owned_part_view(r), k) == code_of(codes@, valid@, nullable, entries, k) by {
                assert(out@[k] as int == code_of(codes@, valid@, nullable, entries, k));
            }
        }
        r
    } else {
        let mut out: Vec<u64> = Vec::with_capacity(n);
        let mut i: usize = 0;
        while i < n
            invariant
                n == codes@.len(), i <= n, out@.len() == i, nullable ==> valid@.len() == n,
                forall|k: int| 0 <= k < codes@.len() && row_in(valid@, nullable, k) ==> #[trigger] codes@[k] < entries,
                forall|k: int| 0 <= k < i ==> #[trigger] out@[k] as int == code_of(codes@, valid@, nullable, entries, k),
            decreases n - i,
        {
            let c = if nullable && valid[i] == 0 { entries } else { codes[i] };
            out.push(c);
            i = i + 1;
        }
        let r = OwnedPart::U64(out);
        proof {
            assert forall|k: int| 0 <= k < codes@.len() implies #[trigger] code_at(owned_part_view(r), k) == code_of(codes@, valid@, nullable, entries, k) by {
                assert(out@[k] as int == code_of(codes@, valid@, nullable, entries, k));
            }
        }
        r
    }
}

/// An emitted dictionary (offsets `off`, bytes) of strictly increasing values is `dict_ok`.
proof fn lemma_dict_ok(off: Seq<u64>, bytes: Seq<u8>, count: int)
    requires
        text_parts_wf(off, bytes, count),
        text_strictly_sorted(off, bytes, count),
    ensures
        dict_ok(off, bytes),
        off.len() == count + 1,
{
    assert forall|d: int| 0 <= d < off.len() - 1 implies #[trigger] off[d] <= off[d + 1] <= bytes.len() by {
        assert(off[d] <= off[d + 1]);
        assert(off[d + 1] <= off[count]);
    }
    assert forall|a: int, b: int| 0 <= a < b < off.len() - 1
        implies lex_cmp(#[trigger] entry_at(off, bytes, a), #[trigger] entry_at(off, bytes, b)) < 0 by {
        assert(lex_cmp(text_entry(off, bytes, a), text_entry(off, bytes, b)) < 0);
    }
}

/// The two unused plain-offset slots of a dictionary text column (U32 offsets, I64 offsets): empty parts.
fn push_text_pads(data: &mut Vec<OwnedPart>) -> (r: ())
    requires old(data)@.len() < 0x0fff_0100,
    ensures
        prefix(old(data)@, final(data)@),
        final(data)@.len() == old(data)@.len() + 2,
        full_view(final(data)@)[old(data)@.len() as int + 1] is U32,
        full_view(final(data)@)[old(data)@.len() as int + 2] is I64,
{
    let ghost d0 = data@;
    push_part(data, OwnedPart::U32(Vec::new()));
    let ghost d1 = data@;
    push_part(data, OwnedPart::I64(Vec::new()));
    proof {
        lemma_view_prefix(d1, data@);
        lemma_prefix_trans(d0, d1, data@);
    }
}

/// A text column as a sorted dictionary: codes, U64 offsets, U8 bytes (`valid`: the validity when `nullable`), then
/// the two unused plain-offset slots.
pub fn encode_text(data: &mut Vec<OwnedPart>, o: TextOrder, valid: &'static [u8], nullable: bool, workers: usize,
    dispatch: &mut Dispatch, Ghost(vs): Ghost<Seq<Val>>) -> (r: Result<LayoutEntry, QueryError>)
    requires
        old(data)@.len() < 0x0fff_0000,
        o.wf(),
        nullable ==> valid@.len() == o.rows,
        1 <= workers <= MAX_WORKERS,
        vs.len() == o.rows,
        forall|i: int| 0 <= i < vs.len() ==> #[trigger] vs[i]
            == if row_in(valid@, nullable, i) { Val::Text(o.value(i as u64)) } else { Val::Null },
    ensures
        match r {
            Ok(e) => prefix(old(data)@, final(data)@) && enc_vals(full_view(final(data)@), e, vs)
                && e.kind == KIND_DICT && e.scale == 0 && e.valid == NO_PART
                && final(data)@.len() == old(data)@.len() + 5,
            Err(e) => e is WorkerFailed,
        },
{
    let ghost d0 = data@;
    let first = next_pos(data);
    let d = build_text_dict(o, valid, nullable, workers, dispatch)?;
    let (offs, bytes) = emit_text_list(&o, &d.ids);
    let entries = d.ids.len() as u64;
    let ghost ids = d.ids@;
    let ghost cv = d.codes@;
    let ghost (ov, bv) = (offs@, bytes@);
    proof {
        lemma_emitted_sorted(o, ids, ov, bv);
        lemma_dict_ok(ov, bv, ids.len() as int);
        assert forall|i: int| 0 <= i < cv.len() && row_in(valid@, nullable, i) implies #[trigger] cv[i] < entries by {
            assert(cv[i] < ids.len());
        }
    }
    let codes = narrow_codes(&d.codes, valid, nullable, entries);
    let ghost cpv = owned_part_view(codes);
    data.push(codes);
    let ghost d1 = data@;
    data.push(OwnedPart::U64(offs));
    let ghost d2 = data@;
    data.push(OwnedPart::U8(bytes));
    let ghost d3 = data@;
    push_text_pads(data);
    let e = LayoutEntry { kind: KIND_DICT, first, scale: 0, valid: NO_PART, ixs: IX_NONE, ixlo: 0, ixsp: NO_PART,
        ixpp: NO_PART };
    proof {
        lemma_view_prefix(d3, data@);
        let ps = full_view(data@);
        let p = first as int;
        assert(d3[p - 1] == d1[p - 1]);
        assert(d3[p] == d2[p]);
        assert(ps[p] == cpv);
        assert(ps[p + 1] == PartView::U64(ov));
        assert(ps[p + 2] == PartView::U8(bv));
        assert(u64s(ps[p + 1]) == ov);
        assert(ov.len() == entries + 1);
        assert forall|i: int| 0 <= i < d0.len() implies #[trigger] d0[i] == data@[i] by {
            assert(d1[i] == d0[i]);
            assert(d2[i] == d0[i]);
            assert(d3[i] == d0[i]);
        }
        assert forall|i: int| 0 <= i < vs.len() implies 0 <= #[trigger] code_at(ps[p], i) <= u64s(ps[p + 1]).len() - 1 by {
            assert(code_at(cpv, i) == code_of(cv, valid@, nullable, entries, i));
        }
        assert forall|i: int| 0 <= i < vs.len() implies #[trigger] vs[i] == enc_value(ps, e.kind, e.first as int, e.scale, e.valid, i) by {
            assert(code_at(cpv, i) == code_of(cv, valid@, nullable, entries, i));
            if row_in(valid@, nullable, i) {
                let k = cv[i] as int;
                assert(k < ids.len());
                assert(text_entry(ov, bv, k) == o.value(ids[k]));
                assert(o.value(ids[k]) == o.value(i as u64));
                assert(entry_at(ov, bv, k) == text_entry(ov, bv, k));
            }
        }
        assert(enc_ok(ps, e.kind, p, e.scale, e.valid, vs.len() as int));
    }
    Ok(e)
}

/// The plain U32 offsets (rebased to 0) and the bytes of a NOT NULL text column whose bytes fit U32 offsets.
fn plain32(o: &[i64], b: &[u8], Ghost(vs): Ghost<Seq<Val>>) -> (r: (Vec<u32>, Vec<u8>))
    requires
        o@.len() >= 1,
        src_text_ok(o@, b@, o@.len() - 1),
        b@.len() <= u32::MAX,
        vs.len() == o@.len() - 1,
        forall|i: int| 0 <= i < vs.len() ==> #[trigger] vs[i] == Val::Text(src_text(o@, b@, i)),
    ensures
        text32_wf(r.0@, r.1@, vs.len() as int),
        forall|i: int| 0 <= i < vs.len() ==> #[trigger] vs[i] == Val::Text(entry32_at(r.0@, r.1@, i)),
{
    let ghost n = o@.len() - 1;
    let offs = rebase_u32(o, b);
    let bytes = vstd::slice::slice_to_vec(b);
    let ghost (ov, bv) = (offs@, bytes@);
    proof {
        let r = Seq::new((n + 1) as nat, |i: int| ov[i] as int);
        lemma_rebased_rows(o@, b@, n, r);
        assert forall|i: int| 0 <= i < n implies #[trigger] ov[i] <= ov[i + 1] <= bv.len() by {
            assert(r[i] == ov[i] as int && r[i + 1] == ov[i + 1] as int);
        }
        assert forall|i: int| 0 <= i < n implies #[trigger] vs[i] == Val::Text(entry32_at(ov, bv, i)) by {
            assert(r[i] == ov[i] as int && r[i + 1] == ov[i + 1] as int);
            assert(b@.subrange(r[i], r[i + 1]) == src_text(o@, b@, i));
        }
    }
    (offs, bytes)
}

/// The plain I64 offsets (rebased to 0) and the bytes of a NOT NULL text column.
fn plain64(o: &[i64], b: &[u8], Ghost(vs): Ghost<Seq<Val>>) -> (r: (Vec<i64>, Vec<u8>))
    requires
        o@.len() >= 1,
        src_text_ok(o@, b@, o@.len() - 1),
        vs.len() == o@.len() - 1,
        forall|i: int| 0 <= i < vs.len() ==> #[trigger] vs[i] == Val::Text(src_text(o@, b@, i)),
    ensures
        text64_wf(r.0@, r.1@, vs.len() as int),
        forall|i: int| 0 <= i < vs.len() ==> #[trigger] vs[i] == Val::Text(text64_at(r.0@, r.1@, i)),
{
    let ghost n = o@.len() - 1;
    let offs = rebase_i64(o, b);
    let bytes = vstd::slice::slice_to_vec(b);
    let ghost (ov, bv) = (offs@, bytes@);
    proof {
        let r = Seq::new((n + 1) as nat, |i: int| ov[i] as int);
        lemma_rebased_rows(o@, b@, n, r);
        assert forall|i: int| 0 <= i < n implies 0 <= #[trigger] ov[i] <= ov[i + 1] <= bv.len() by {
            assert(r[i] == ov[i] as int && r[i + 1] == ov[i + 1] as int);
        }
        assert forall|i: int| 0 <= i < n implies #[trigger] vs[i] == Val::Text(text64_at(ov, bv, i)) by {
            assert(r[i] == ov[i] as int && r[i + 1] == ov[i + 1] as int);
            assert(b@.subrange(r[i], r[i + 1]) == src_text(o@, b@, i));
        }
    }
    (offs, bytes)
}

/// The five text slots `v0 .. v4` hold the values `vs` in the plain kind `kd` (`enc_ok` and `enc_value` of a text
/// column whose slots start at `p`, stated of the slots).
pub open spec fn slots_ok(kd: u64, v0: PartView, v2: PartView, v3: PartView, v4: PartView, vs: Seq<Val>) -> bool {
    if kd == KIND_SDICT {
        &&& v0 is U8 && v3 is U32 && v2 is U8 && sdict_wf(u8s(v0), u32s(v3), u8s(v2), vs.len() as int)
        &&& forall|i: int| 0 <= i < vs.len() ==> #[trigger] vs[i] == Val::Text(entry32_at(u32s(v3), u8s(v2), u8s(v0)[i] as int))
    } else if kd == KIND_TEXT32 {
        &&& v3 is U32 && v2 is U8 && text32_wf(u32s(v3), u8s(v2), vs.len() as int)
        &&& forall|i: int| 0 <= i < vs.len() ==> #[trigger] vs[i] == Val::Text(entry32_at(u32s(v3), u8s(v2), i))
    } else {
        &&& kd == KIND_TEXT64
        &&& v4 is I64 && v2 is U8 && text64_wf(i64s(v4), u8s(v2), vs.len() as int)
        &&& forall|i: int| 0 <= i < vs.len() ==> #[trigger] vs[i] == Val::Text(text64_at(i64s(v4), u8s(v2), i))
    }
}

/// The five slots of a NOT NULL text column in a plain kind: a small sorted dictionary (at most 256 distinct
/// values; tried when `small`), else plain U32 offsets (bytes that fit), else plain I64 offsets.
fn plain_slots(o: &[i64], b: &[u8], small: bool, Ghost(vs): Ghost<Seq<Val>>)
    -> (r: (u64, OwnedPart, OwnedPart, OwnedPart, OwnedPart, OwnedPart))
    requires
        o@.len() >= 1,
        src_text_ok(o@, b@, o@.len() - 1),
        vs.len() == o@.len() - 1,
        forall|i: int| 0 <= i < vs.len() ==> #[trigger] vs[i] == Val::Text(src_text(o@, b@, i)),
    ensures
        slots_ok(r.0, owned_part_view(r.1), owned_part_view(r.3), owned_part_view(r.4), owned_part_view(r.5), vs),
{
    let d = if small { dict_encode(o, b) } else { None };
    match d {
        Some((codes, offs, bytes)) => {
            let ghost (cv, ov, bv) = (codes@, offs@, bytes@);
            let r = (KIND_SDICT, OwnedPart::U8(codes), OwnedPart::U64(Vec::new()), OwnedPart::U8(bytes),
                OwnedPart::U32(offs), OwnedPart::I64(Vec::new()));
            proof {
                assert(owned_part_view(r.1) == PartView::U8(cv));
                assert(owned_part_view(r.3) == PartView::U8(bv));
                assert(owned_part_view(r.4) == PartView::U32(ov));
                assert forall|i: int| 0 <= i < vs.len() implies #[trigger] vs[i] == Val::Text(entry32_at(ov, bv, cv[i] as int)) by {}
            }
            r
        },
        None => {
            if b.len() <= u32::MAX as usize {
                let (offs, bytes) = plain32(o, b, Ghost(vs));
                let ghost (ov, bv) = (offs@, bytes@);
                let r = (KIND_TEXT32, OwnedPart::U8(Vec::new()), OwnedPart::U64(Vec::new()), OwnedPart::U8(bytes),
                    OwnedPart::U32(offs), OwnedPart::I64(Vec::new()));
                proof {
                    assert(owned_part_view(r.3) == PartView::U8(bv));
                    assert(owned_part_view(r.4) == PartView::U32(ov));
                }
                r
            } else {
                let (offs, bytes) = plain64(o, b, Ghost(vs));
                let ghost (ov, bv) = (offs@, bytes@);
                let r = (KIND_TEXT64, OwnedPart::U8(Vec::new()), OwnedPart::U64(Vec::new()), OwnedPart::U8(bytes),
                    OwnedPart::U32(Vec::new()), OwnedPart::I64(offs));
                proof {
                    assert(owned_part_view(r.3) == PartView::U8(bv));
                    assert(owned_part_view(r.5) == PartView::I64(ov));
                }
                r
            }
        },
    }
}

/// Slots that hold the values in a plain kind, pushed at `p`, are a well-formed encoding of them.
proof fn lemma_slots_enc(ps: Seq<PartView>, kd: u64, p: int, vs: Seq<Val>)
    requires
        1 <= p,
        p + 5 <= ps.len(),
        slots_ok(kd, ps[p], ps[p + 2], ps[p + 3], ps[p + 4], vs),
    ensures
        enc_ok(ps, kd, p, 0, NO_PART, vs.len() as int),
        forall|i: int| 0 <= i < vs.len() ==> #[trigger] vs[i] == enc_value(ps, kd, p, 0, NO_PART, i),
{
}

/// A NOT NULL text column (source offsets `o`, bytes `b`) as a small sorted dictionary (at most 256 distinct
/// values: U8 codes, U32 offsets), else plain U32 offsets (bytes that fit), else plain I64 offsets; slots
/// `[codes, U64 offsets, U8 bytes, U32 offsets, I64 offsets]`, the unused ones empty (`small`: try the small
/// dictionary).
pub fn encode_text_plain(data: &mut Vec<OwnedPart>, o: &[i64], b: &[u8], small: bool, Ghost(vs): Ghost<Seq<Val>>) -> (e: LayoutEntry)
    requires
        old(data)@.len() < 0x0fff_0000,
        o@.len() >= 1,
        src_text_ok(o@, b@, o@.len() - 1),
        vs.len() == o@.len() - 1,
        forall|i: int| 0 <= i < vs.len() ==> #[trigger] vs[i] == Val::Text(src_text(o@, b@, i)),
    ensures
        prefix(old(data)@, final(data)@),
        final(data)@.len() == old(data)@.len() + 5,
        enc_vals(full_view(final(data)@), e, vs),
        e.kind == KIND_SDICT || e.kind == KIND_TEXT32 || e.kind == KIND_TEXT64, e.scale == 0, e.valid == NO_PART,
{
    let ghost d0 = data@;
    let first = next_pos(data);
    let (kind, p0, p1, p2, p3, p4) = plain_slots(o, b, small, Ghost(vs));
    let ghost (v0, v2, v3, v4) = (owned_part_view(p0), owned_part_view(p2), owned_part_view(p3), owned_part_view(p4));
    data.push(p0);
    data.push(p1);
    data.push(p2);
    data.push(p3);
    data.push(p4);
    let e = LayoutEntry { kind, first, scale: 0, valid: NO_PART, ixs: IX_NONE, ixlo: 0, ixsp: NO_PART, ixpp: NO_PART };
    proof {
        let ps = full_view(data@);
        let p = first as int;
        assert(data@ == d0.push(p0).push(p1).push(p2).push(p3).push(p4));
        assert(ps[p] == v0);
        assert(ps[p + 2] == v2);
        assert(ps[p + 3] == v3);
        assert(ps[p + 4] == v4);
        assert forall|i: int| 0 <= i < d0.len() implies #[trigger] d0[i] == data@[i] by {}
        lemma_slots_enc(ps, kind, p, vs);
    }
    e
}

/// A text column of no rows: no codes, an empty dictionary, the two unused plain-offset slots.
pub fn encode_text_empty(data: &mut Vec<OwnedPart>) -> (e: LayoutEntry)
    requires old(data)@.len() < 0x0fff_0000,
    ensures
        prefix(old(data)@, final(data)@),
        enc_vals(full_view(final(data)@), e, Seq::empty()),
        e.kind == KIND_DICT, e.scale == 0, e.valid == NO_PART,
        final(data)@.len() == old(data)@.len() + 5,
{
    let ghost d0 = data@;
    let first = next_pos(data);
    data.push(OwnedPart::U8(Vec::new()));
    let mut offs: Vec<u64> = Vec::new();
    offs.push(0u64);
    let ghost ov = offs@;
    data.push(OwnedPart::U64(offs));
    data.push(OwnedPart::U8(Vec::new()));
    let ghost d3 = data@;
    push_text_pads(data);
    let e = LayoutEntry { kind: KIND_DICT, first, scale: 0, valid: NO_PART, ixs: IX_NONE, ixlo: 0, ixsp: NO_PART,
        ixpp: NO_PART };
    proof {
        lemma_view_prefix(d3, data@);
        let ps = full_view(data@);
        let p = first as int;
        assert(ps[p + 1] == PartView::U64(ov));
        assert(u64s(ps[p + 1]).len() == 1);
        assert(ps[p] is U8 && code_len(ps[p]) == 0);
        assert(ps[p + 2] is U8);
        assert forall|i: int| 0 <= i < d0.len() implies #[trigger] d0[i] == data@[i] by {
            assert(d3[i] == d0[i]);
        }
    }
    e
}

/// A column of no rows of an integer class or a date (`kind`: I32 for integer and date, I64 for bigint): its slots
/// (`[I32, starts, perm]`, `[I32, I64, starts, perm]`, `[I32]`), then the validity slot when nullable.
pub fn encode_plain_empty(data: &mut Vec<OwnedPart>, kind: u64, nullable: bool) -> (e: LayoutEntry)
    requires
        old(data)@.len() < 0x0fff_0000,
        kind == KIND_INT32 || kind == KIND_DATE || kind == KIND_INT64,
    ensures
        grows(old(data)@, final(data)@),
        enc_vals(full_view(final(data)@), e, Seq::empty()),
        e.kind == kind, e.scale == 0, e.valid != NO_PART ==> nullable,
{
    let ghost d0 = data@;
    let p0 = push_part(data, OwnedPart::I32(Vec::new()));
    let first = if kind == KIND_INT64 {
        let ghost d1 = data@;
        let p = push_part(data, OwnedPart::I64(Vec::new()));
        proof { lemma_prefix_trans(d0, d1, data@); }
        p
    } else {
        p0
    };
    let ghost d1 = data@;
    let ghost pv = full_view(d1)[first as int];
    let valid: Option<&'static [u8]> = None;
    let (st, lb, sp, pp, _v) = push_tail(data, kind != KIND_DATE, None, valid, Ghost(Seq::empty()));
    let ghost d2 = data@;
    let v = if nullable {
        push_part(data, OwnedPart::U8(Vec::new()))
    } else {
        NO_PART
    };
    let e = LayoutEntry { kind, first, scale: 0, valid: v, ixs: st, ixlo: lb, ixsp: sp, ixpp: pp };
    proof {
        lemma_prefix_trans(d1, d2, data@);
        lemma_view_prefix(d1, data@);
        lemma_prefix_trans(d0, d1, data@);
        let ps = full_view(data@);
        assert(ps[first as int] == pv);
        assert(enc_ok(ps, e.kind, e.first as int, e.scale, e.valid, 0));
    }
    e
}

/// A numeric column of no rows (`[I32, I64, I128]`; I64 kind when NOT NULL, else I128 kind and the validity slot).
pub fn encode_numeric_empty(data: &mut Vec<OwnedPart>, scale: u32, nullable: bool) -> (e: LayoutEntry)
    requires old(data)@.len() < 0x0fff_0000,
    ensures
        grows(old(data)@, final(data)@),
        enc_vals(full_view(final(data)@), e, Seq::empty()),
        e.kind == KIND_NUM64 || e.kind == KIND_NUM128, e.scale == scale as u64, e.valid != NO_PART ==> nullable,
{
    let ghost d0 = data@;
    push_part(data, OwnedPart::I32(Vec::new()));
    let ghost d1 = data@;
    let p1 = push_part(data, OwnedPart::I64(Vec::new()));
    let ghost d2 = data@;
    let p2 = push_part(data, OwnedPart::I128(Vec::new()));
    let ghost d3 = data@;
    let (kind, first, v) = if nullable {
        let v = push_part(data, OwnedPart::U8(Vec::new()));
        (KIND_NUM128, p2, v)
    } else {
        (KIND_NUM64, p1, NO_PART)
    };
    let e = LayoutEntry { kind, first, scale: scale as u64, valid: v, ixs: IX_NONE, ixlo: 0, ixsp: NO_PART,
        ixpp: NO_PART };
    proof {
        lemma_view_prefix(d3, data@);
        lemma_view_prefix(d2, d3);
        lemma_prefix_trans(d2, d3, data@);
        lemma_prefix_trans(d1, d2, data@);
        lemma_prefix_trans(d0, d1, data@);
        let ps = full_view(data@);
        assert(enc_ok(ps, e.kind, e.first as int, e.scale, e.valid, 0));
    }
    e
}

} // verus!
