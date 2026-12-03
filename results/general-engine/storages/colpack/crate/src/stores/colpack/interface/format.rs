//! Column encodings of the family `colpack` (schema free): the element views of parts, the encoding kinds, their
//! well-formedness (`enc_ok`) and decoded values (`enc_value`), the key index vocabulary (`vindex_ok`, `index_ok`,
//! `ix_held`), and the lemmas a reader or builder needs about them.
//!
//! An encoded column is `(kind, p, scale, validity)` over the parts: its data starts at part `p`:
//! - `KIND_INT32`: I32 integers at `p` (`Val::Int`); `KIND_INT64`: I64 integers;
//! - `KIND_NUM32` / `KIND_NUM64` / `KIND_NUM128`: I32 / I64 / I128 numeric coefficients at `scale` (`Val::Num`);
//! - `KIND_DATE`: I32 days since 1970-01-01 (`date32_val`);
//! - text kinds take the column's five text slots from `p`: codes `p`, U64 dictionary offsets `p + 1`, U8 bytes
//!   `p + 2`, U32 offsets `p + 3`, I64 offsets `p + 4`:
//!   - `KIND_DICT`: codes (U8/U16/U32/U64) at `p`, U64 offsets at `p + 1`, bytes at `p + 2`; entry `d` is
//!     `bytes[offs[d] .. offs[d + 1]]`, strictly increasing; code = entry count is NULL;
//!   - `KIND_SDICT`: U8 codes at `p`, U32 offsets at `p + 3`, bytes at `p + 2`; at most 256 strictly increasing
//!     entries, every code names one (NOT NULL);
//!   - `KIND_TEXT32`: U32 offsets (rows + 1) at `p + 3`, bytes at `p + 2`; row `i` is `bytes[offs[i] .. offs[i + 1]]`;
//!   - `KIND_TEXT64`: I64 offsets (rows + 1) at `p + 4`, bytes at `p + 2`.
//! - the validity part (U8, 0: NULL), or `NO_PART`; text kinds and the narrowed numerics have none.
use vstd::prelude::*;
use crate::gendb_entry::layout::PartView;
use crate::gendb_entry::source_check::date32_val;
use crate::spec::text::lex_cmp;
use crate::spec::types::SqlType;
use crate::spec::value::{Row, Val};

verus! {

// ------------------------------------------------------------------------------------------------ kinds

/// Integers as I32 (an `integer` column, or a `bigint` column whose values all fit).
pub const KIND_INT32: u64 = 1;
/// Integers as I64 (a `bigint` column).
pub const KIND_INT64: u64 = 2;
/// Numeric coefficients as I64 (every value fits).
pub const KIND_NUM64: u64 = 3;
/// Numeric coefficients as I128.
pub const KIND_NUM128: u64 = 4;
/// Dates as I32 days since 1970-01-01.
pub const KIND_DATE: u64 = 5;
/// Text as a sorted dictionary with codes of the narrowest width, NULL = entry count.
pub const KIND_DICT: u64 = 6;
/// Numeric coefficients as I32 (every value fits).
pub const KIND_NUM32: u64 = 7;
/// Text as a sorted dictionary of at most 256 entries with U32 offsets and U8 codes (NOT NULL).
pub const KIND_SDICT: u64 = 8;
/// Text as U32 offsets and U8 bytes (NOT NULL).
pub const KIND_TEXT32: u64 = 9;
/// Text as I64 offsets and U8 bytes (NOT NULL).
pub const KIND_TEXT64: u64 = 10;
/// No validity part / no index part.
pub const NO_PART: u64 = 0xffff_ffff_ffff_ffff;

/// Key index status: none.
pub const IX_NONE: u64 = 0;
/// Key index status: bucket starts and a permutation.
pub const IX_PERM: u64 = 1;
/// Key index status: bucket starts of a column sorted ascending (positions are rows, no permutation).
pub const IX_SORTED: u64 = 2;
/// The smallest key is stored plus `2^31` (keys are in the `i32` range).
pub const LO_BIAS: u64 = 0x8000_0000;

/// The text kinds.
pub open spec fn is_text_kind(kd: u64) -> bool {
    kd == KIND_DICT || kd == KIND_SDICT || kd == KIND_TEXT32 || kd == KIND_TEXT64
}

pub fn is_text_kind_exec(kd: u64) -> (r: bool)
    ensures r == is_text_kind(kd),
{
    kd == KIND_DICT || kd == KIND_SDICT || kd == KIND_TEXT32 || kd == KIND_TEXT64
}

// ------------------------------------------------------------------------------------------------ element views

pub open spec fn i32s(p: PartView) -> Seq<i32> {
    match p { PartView::I32(s) => s, _ => Seq::empty() }
}

pub open spec fn i64s(p: PartView) -> Seq<i64> {
    match p { PartView::I64(s) => s, _ => Seq::empty() }
}

pub open spec fn i128s(p: PartView) -> Seq<i128> {
    match p { PartView::I128(s) => s, _ => Seq::empty() }
}

pub open spec fn u8s(p: PartView) -> Seq<u8> {
    match p { PartView::U8(s) => s, _ => Seq::empty() }
}

pub open spec fn u32s(p: PartView) -> Seq<u32> {
    match p { PartView::U32(s) => s, _ => Seq::empty() }
}

pub open spec fn u64s(p: PartView) -> Seq<u64> {
    match p { PartView::U64(s) => s, _ => Seq::empty() }
}

/// A code part: one of U8, U16, U32, U64.
pub open spec fn is_code_part(p: PartView) -> bool {
    p is U8 || p is U16 || p is U32 || p is U64
}

/// The code part's element type is the narrowest that holds every code `0 .. entries` for `entries + 1 == len`
/// offsets: U8 up to 256 codes, U16 up to 65536, U32 up to 2^32, else U64.
pub open spec fn code_width_ok(p: PartView, len: int) -> bool {
    if len <= 0x100 { p is U8 } else if len <= 0x1_0000 { p is U16 } else if len <= 0x1_0000_0000 { p is U32 } else { p is U64 }
}

/// The number of codes of a code part.
pub open spec fn code_len(p: PartView) -> int {
    match p {
        PartView::U8(s) => s.len() as int,
        PartView::U16(s) => s.len() as int,
        PartView::U32(s) => s.len() as int,
        PartView::U64(s) => s.len() as int,
        _ => 0,
    }
}

/// Code `i` of a code part.
pub open spec fn code_at(p: PartView, i: int) -> int {
    match p {
        PartView::U8(s) => s[i] as int,
        PartView::U16(s) => s[i] as int,
        PartView::U32(s) => s[i] as int,
        PartView::U64(s) => s[i] as int,
        _ => 0,
    }
}

// ------------------------------------------------------------------------------------------------ dictionaries

/// Entry `d` of a dictionary: `bytes[offs[d] .. offs[d + 1]]`.
pub open spec fn entry_at(offs: Seq<u64>, bytes: Seq<u8>, d: int) -> Seq<u8> {
    bytes.subrange(offs[d] as int, offs[d + 1] as int)
}

/// The entries (`offs.len() - 1` of them) are byte ranges inside `bytes` and strictly increasing bytewise.
pub open spec fn dict_ok(offs: Seq<u64>, bytes: Seq<u8>) -> bool {
    &&& 1 <= offs.len()
    &&& forall|d: int| 0 <= d < offs.len() - 1 ==> #[trigger] offs[d] <= offs[d + 1] <= bytes.len()
    &&& forall|a: int, b: int| 0 <= a < b < offs.len() - 1
        ==> lex_cmp(#[trigger] entry_at(offs, bytes, a), #[trigger] entry_at(offs, bytes, b)) < 0
}

/// The value of code `k`: NULL for the code one past the last entry, else its entry.
pub open spec fn dict_value(offs: Seq<u64>, bytes: Seq<u8>, k: int) -> Val {
    if k == offs.len() - 1 { Val::Null } else { Val::Text(entry_at(offs, bytes, k)) }
}

/// Value `d` of U32 offsets and bytes: `bytes[offs[d] .. offs[d + 1]]`.
pub open spec fn entry32_at(offs: Seq<u32>, bytes: Seq<u8>, d: int) -> Seq<u8> {
    bytes.subrange(offs[d] as int, offs[d + 1] as int)
}

/// Value `i` of I64 offsets and bytes: `bytes[offs[i] .. offs[i + 1]]`.
pub open spec fn text64_at(offs: Seq<i64>, bytes: Seq<u8>, i: int) -> Seq<u8> {
    bytes.subrange(offs[i] as int, offs[i + 1] as int)
}

/// `n` values in U32 offsets (`n + 1`) and bytes: each value is a byte range inside `bytes`.
pub open spec fn text32_wf(offs: Seq<u32>, bytes: Seq<u8>, n: int) -> bool {
    &&& offs.len() == n + 1
    &&& forall|i: int| 0 <= i < n ==> #[trigger] offs[i] <= offs[i + 1] <= bytes.len()
}

/// `n` values in I64 offsets (`n + 1`) and bytes: each value is a byte range inside `bytes`.
pub open spec fn text64_wf(offs: Seq<i64>, bytes: Seq<u8>, n: int) -> bool {
    &&& offs.len() == n + 1
    &&& forall|i: int| 0 <= i < n ==> 0 <= #[trigger] offs[i] <= offs[i + 1] <= bytes.len()
}

/// The small dictionary's entries (U32 offsets and bytes) are strictly increasing bytewise.
pub open spec fn sdict_sorted(offs: Seq<u32>, bytes: Seq<u8>) -> bool {
    forall|a: int, b: int| 0 <= a < b < offs.len() - 1
        ==> lex_cmp(#[trigger] entry32_at(offs, bytes, a), #[trigger] entry32_at(offs, bytes, b)) < 0
}

/// A small dictionary column of `n` rows: one code per row naming one of at most 256 sorted, distinct entries.
pub open spec fn sdict_wf(codes: Seq<u8>, offs: Seq<u32>, bytes: Seq<u8>, n: int) -> bool {
    &&& codes.len() == n
    &&& 1 <= offs.len() <= 257
    &&& text32_wf(offs, bytes, offs.len() - 1)
    &&& forall|i: int| 0 <= i < n ==> (#[trigger] codes[i] as int) < offs.len() - 1
    &&& sdict_sorted(offs, bytes)
}

// ------------------------------------------------------------------------------------------------ encoded columns

/// Whether a column type is held as text.
pub open spec fn is_text_type(ty: SqlType) -> bool {
    ty is Text || ty is Varchar || ty is Bpchar
}

/// The number of parts from `p` an encoding of kind `kd` reads.
pub open spec fn enc_width(kd: u64) -> int {
    if is_text_kind(kd) { 5 } else { 1 }
}

/// The parts from `p` hold a well-formed column of `n` rows of kind `kd` (validity part `v` or `NO_PART`).
pub open spec fn enc_ok(ps: Seq<PartView>, kd: u64, p: int, sc: u64, v: u64, n: int) -> bool {
    &&& 0 <= p
    &&& p + enc_width(kd) <= ps.len()
    &&& sc <= u32::MAX
    &&& (v == NO_PART || (v < ps.len() && ps[v as int] is U8 && u8s(ps[v as int]).len() == n))
    &&& (is_text_kind(kd) ==> v == NO_PART && sc == 0)
    &&& if kd == KIND_INT32 || kd == KIND_DATE || kd == KIND_NUM32 {
        &&& (kd == KIND_NUM32 ==> v == NO_PART)
        &&& ps[p] is I32 && i32s(ps[p]).len() == n
    } else if kd == KIND_INT64 || kd == KIND_NUM64 {
        &&& (kd == KIND_NUM64 ==> v == NO_PART)
        &&& ps[p] is I64 && i64s(ps[p]).len() == n
    } else if kd == KIND_NUM128 {
        ps[p] is I128 && i128s(ps[p]).len() == n
    } else if kd == KIND_DICT {
        &&& is_code_part(ps[p]) && code_len(ps[p]) == n
        &&& code_width_ok(ps[p], u64s(ps[p + 1]).len() as int)
        &&& ps[p + 1] is U64 && ps[p + 2] is U8
        &&& dict_ok(u64s(ps[p + 1]), u8s(ps[p + 2]))
        &&& forall|i: int| 0 <= i < n ==> 0 <= #[trigger] code_at(ps[p], i) <= u64s(ps[p + 1]).len() - 1
    } else if kd == KIND_SDICT {
        ps[p] is U8 && ps[p + 3] is U32 && ps[p + 2] is U8 && sdict_wf(u8s(ps[p]), u32s(ps[p + 3]), u8s(ps[p + 2]), n)
    } else if kd == KIND_TEXT32 {
        ps[p + 3] is U32 && ps[p + 2] is U8 && text32_wf(u32s(ps[p + 3]), u8s(ps[p + 2]), n)
    } else if kd == KIND_TEXT64 {
        ps[p + 4] is I64 && ps[p + 2] is U8 && text64_wf(i64s(ps[p + 4]), u8s(ps[p + 2]), n)
    } else {
        false
    }
}

/// The SQL value of row `i` of the column of kind `kd` from part `p` (scale `sc`, validity part `v`).
pub open spec fn enc_value(ps: Seq<PartView>, kd: u64, p: int, sc: u64, v: u64, i: int) -> Val {
    if v != NO_PART && u8s(ps[v as int])[i] == 0 {
        Val::Null
    } else if kd == KIND_INT32 {
        Val::Int(i32s(ps[p])[i] as int)
    } else if kd == KIND_INT64 {
        Val::Int(i64s(ps[p])[i] as int)
    } else if kd == KIND_NUM32 {
        Val::Num { coeff: i32s(ps[p])[i] as int, scale: sc as nat }
    } else if kd == KIND_NUM64 {
        Val::Num { coeff: i64s(ps[p])[i] as int, scale: sc as nat }
    } else if kd == KIND_NUM128 {
        Val::Num { coeff: i128s(ps[p])[i] as int, scale: sc as nat }
    } else if kd == KIND_DATE {
        date32_val(i32s(ps[p])[i])
    } else if kd == KIND_SDICT {
        Val::Text(entry32_at(u32s(ps[p + 3]), u8s(ps[p + 2]), u8s(ps[p])[i] as int))
    } else if kd == KIND_TEXT32 {
        Val::Text(entry32_at(u32s(ps[p + 3]), u8s(ps[p + 2]), i))
    } else if kd == KIND_TEXT64 {
        Val::Text(text64_at(i64s(ps[p + 4]), u8s(ps[p + 2]), i))
    } else {
        dict_value(u64s(ps[p + 1]), u8s(ps[p + 2]), code_at(ps[p], i))
    }
}

/// The encoding kind `kd` (scale `sc`) is one for a column of declared type `ty`; a validity part only for a
/// nullable column.
pub open spec fn kind_fits(kd: u64, sc: u64, v: u64, ty: SqlType, nullable: bool) -> bool {
    &&& (v != NO_PART ==> nullable)
    &&& if kd == KIND_INT32 {
        ty is Int4 || ty is Int8
    } else if kd == KIND_INT64 {
        ty is Int8
    } else if kd == KIND_NUM32 || kd == KIND_NUM64 || kd == KIND_NUM128 {
        ty is Numeric && ty->Numeric_scale as int == sc as int
    } else if kd == KIND_DATE {
        ty is Date
    } else if is_text_kind(kd) {
        is_text_type(ty)
    } else {
        false
    }
}

/// Two well-formed encodings over the same parts have the same row count.
pub proof fn lemma_enc_rows(ps: Seq<PartView>, kd: u64, p: int, sc: u64, v: u64, n1: int, n2: int)
    requires
        enc_ok(ps, kd, p, sc, v, n1),
        enc_ok(ps, kd, p, sc, v, n2),
    ensures
        n1 == n2,
{
}

// ------------------------------------------------------------------------------------------------ key indexes

/// The row of position `p` of a key index: `p` itself when the column is sorted (no permutation), else `perm[p]`.
pub open spec fn index_row(sorted: bool, perm: Seq<u32>, p: int) -> int {
    if sorted { p } else { perm[p] as int }
}

/// The integer of an integer value (0 for any other value).
pub open spec fn key_of(v: Val) -> int {
    match v {
        Val::Int(x) => x,
        _ => 0,
    }
}

/// Bucket starts of `n` rows: `starts[0] == 0`, the last is `n`, nondecreasing.
pub open spec fn starts_ok(starts: Seq<u32>, n: int) -> bool {
    &&& starts.len() >= 1
    &&& starts[0] == 0
    &&& starts[starts.len() - 1] == n
    &&& forall|a: int, b: int| 0 <= a <= b < starts.len() ==> #[trigger] starts[a] <= #[trigger] starts[b]
}

/// Row `r`, of value `v`, has a position in the bucket of `v`.
pub open spec fn in_bucket(lo: int, sorted: bool, starts: Seq<u32>, perm: Seq<u32>, v: Val, r: int) -> bool {
    exists|p: int| starts[key_of(v) - lo] <= p < starts[key_of(v) - lo + 1] && #[trigger] index_row(sorted, perm, p) == r
}

/// `(lo, sorted, starts, perm)` is a sound and complete key index of the column values `vs`: with
/// `m = starts.len() - 1`, the positions `starts[j] .. starts[j + 1]` (bucket `j`) give, in increasing row order,
/// exactly the rows whose value is `Val::Int(lo + j)`; every row's value is an integer in `[lo, lo + m)`;
/// positions are rows themselves when `sorted` (then `perm` is empty), else `perm` maps every position to a row.
pub open spec fn vindex_ok(lo: int, sorted: bool, starts: Seq<u32>, perm: Seq<u32>, vs: Seq<Val>) -> bool {
    let m = starts.len() - 1;
    &&& starts_ok(starts, vs.len() as int)
    &&& if sorted {
        perm.len() == 0
    } else {
        perm.len() == vs.len() && forall|p: int| 0 <= p < vs.len() ==> (#[trigger] perm[p] as int) < vs.len()
    }
    &&& forall|j: int, p: int| #![trigger starts[j], index_row(sorted, perm, p)]
        0 <= j < m && starts[j] <= p < starts[j + 1] ==> vs[index_row(sorted, perm, p)] == Val::Int(lo + j)
    &&& forall|j: int, p: int, q: int| #![trigger starts[j], index_row(sorted, perm, p), index_row(sorted, perm, q)]
        0 <= j < m && starts[j] <= p < q < starts[j + 1] ==> index_row(sorted, perm, p) < index_row(sorted, perm, q)
    &&& forall|r: int| 0 <= r < vs.len() ==> (#[trigger] vs[r]) is Int && lo <= key_of(vs[r]) < lo + m
    &&& forall|r: int| 0 <= r < vs.len() ==> #[trigger] in_bucket(lo, sorted, starts, perm, vs[r], r)
}

/// `vindex_ok` stated of column `c` of `rows`.
pub open spec fn index_ok(lo: int, sorted: bool, starts: Seq<u32>, perm: Seq<u32>, rows: Seq<Row>, c: int) -> bool {
    let m = starts.len() - 1;
    &&& starts_ok(starts, rows.len() as int)
    &&& if sorted {
        perm.len() == 0
    } else {
        perm.len() == rows.len() && forall|p: int| 0 <= p < rows.len() ==> (#[trigger] perm[p] as int) < rows.len()
    }
    &&& forall|j: int, p: int| #![trigger starts[j], index_row(sorted, perm, p)]
        0 <= j < m && starts[j] <= p < starts[j + 1] ==> rows[index_row(sorted, perm, p)][c] == Val::Int(lo + j)
    &&& forall|j: int, p: int, q: int| #![trigger starts[j], index_row(sorted, perm, p), index_row(sorted, perm, q)]
        0 <= j < m && starts[j] <= p < q < starts[j + 1] ==> index_row(sorted, perm, p) < index_row(sorted, perm, q)
    &&& forall|r: int| 0 <= r < rows.len() ==> (#[trigger] rows[r][c]) is Int && lo <= key_of(rows[r][c]) < lo + m
    &&& forall|r: int| 0 <= r < rows.len() ==> #[trigger] in_bucket(lo, sorted, starts, perm, rows[r][c], r)
}

/// The key index entries `(st, lb, sp, pp)` of a column of values `vs`: no index, or a sound and complete one
/// held by the U32 parts `sp` (starts) and `pp` (permutation), smallest key `lb - 2^31`.
pub open spec fn ix_held(ps: Seq<PartView>, vs: Seq<Val>, st: u64, lb: u64, sp: u64, pp: u64) -> bool {
    st != IX_NONE ==> {
        &&& st == IX_PERM || st == IX_SORTED
        &&& sp < ps.len() && pp < ps.len()
        &&& ps[sp as int] is U32 && ps[pp as int] is U32
        &&& u32s(ps[sp as int]).len() <= u32::MAX
        &&& vs.len() < u32::MAX
        &&& lb <= u32::MAX
        &&& vindex_ok(lb - LO_BIAS, st == IX_SORTED, u32s(ps[sp as int]), u32s(ps[pp as int]), vs)
    }
}

/// An index of values `vs` that are column `c` of `rows` is an index of that column.
pub proof fn lemma_vindex_rows(lo: int, sorted: bool, starts: Seq<u32>, perm: Seq<u32>, vs: Seq<Val>, rows: Seq<Row>, c: int)
    requires
        vindex_ok(lo, sorted, starts, perm, vs),
        rows.len() == vs.len(),
        forall|i: int| 0 <= i < rows.len() ==> #[trigger] rows[i][c] == vs[i],
    ensures
        index_ok(lo, sorted, starts, perm, rows, c),
{
    let m = starts.len() - 1;
    let n = rows.len() as int;
    assert forall|j: int, p: int| #![trigger starts[j], index_row(sorted, perm, p)]
        0 <= j < m && starts[j] <= p < starts[j + 1] implies rows[index_row(sorted, perm, p)][c] == Val::Int(lo + j) by {
        let r = index_row(sorted, perm, p);
        assert(starts[0] <= starts[j] && starts[j + 1] <= starts[m]);
        if !sorted {
            assert(perm[p] < n);
        }
        assert(vs[r] == Val::Int(lo + j));
        assert(rows[r][c] == vs[r]);
    }
    assert forall|r: int| 0 <= r < n implies (#[trigger] rows[r][c]) is Int && lo <= key_of(rows[r][c]) < lo + m by {
        assert(rows[r][c] == vs[r]);
    }
    assert forall|r: int| 0 <= r < n implies #[trigger] in_bucket(lo, sorted, starts, perm, rows[r][c], r) by {
        assert(rows[r][c] == vs[r]);
        assert(in_bucket(lo, sorted, starts, perm, vs[r], r));
    }
}

} // verus!
