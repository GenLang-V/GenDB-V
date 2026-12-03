//! Interface of storage family `colpack`: the one stored copy of every column of every table of the schema (table id
//! `t` = position in `crate::schema::schema_spec()`), each table in canonical row order (stored row `i` is source row
//! `i`), each column losslessly encoded by its declared type (schema free), in the encoding the instance's plan
//! chose (the builder checks the plan against the data; `format`):
//! - integers as I32 (`integer`; a `bigint` whose values all fit when the plan narrows) or I64 (`bigint`);
//! - dates as I32 days since 1970-01-01;
//! - numerics as I32 coefficients (plan narrows, all fit), I64 coefficients (NOT NULL, all fit), else I128;
//! - nullable non-text columns keep a U8 validity part (0: NULL);
//! - text as a sorted dictionary (strictly increasing distinct entries, U64 offsets, U8 bytes) with one code per row
//!   in the narrowest of U8 / U16 / U32 / U64 that holds every code, where the code one past the last entry is SQL
//!   NULL (the default, and every nullable text column); or, when the plan asks for small dictionaries, a NOT NULL
//!   column of at most 256 distinct values as a sorted dictionary with U32 offsets and one U8 code per row, any other
//!   NOT NULL column as plain U32 offsets (bytes that fit U32) or I64 offsets and its U8 bytes;
//! - an own-table key index of an integer column when the plan asks for one and the data allows it (keys in the
//!   `i32` range, key range at most `4 * rows + 1024`): bucket starts (U32, one more than the keys `lo ..`) and the
//!   rows by key (U32, stable), the permutation dropped when the column is sorted ascending.
//!
//! Parts (the family's part template, expanded in table and column order): per table one layout slot, then every
//! column's slots by type class (integer 3: I32, index starts, index permutation; bigint 4: I32, I64, index starts,
//! index permutation; numeric 3: I32, I64, I128; date 1: I32; text 5: codes, U64 dictionary offsets, U8 bytes, U32
//! offsets, I64 offsets), then for a nullable column one validity slot (empty for text, whose NULL is a code).
//! Unused slots are empty parts. Part 0 (the first table's layout slot) is the layout of the whole store (U64):
//! entry `t` (for every table `t`) is where table `t`'s column entries start in it, and from there eight entries
//! per column `k`: the encoding kind, the part its data starts at (a text column: its first slot), the numeric
//! scale (0 otherwise), its validity part (or `NO_PART`), its key index status (0 none, 1 with a permutation, 2
//! sorted), the smallest key plus `2^31`, the index starts part and the index permutation part. The other tables'
//! layout slots are empty.
//!
//! `represents(ps, rels)`: `rels` holds one relation per table of the schema; every row has one value per declared
//! column and column `k` of row `i` of table `t` is the value the layout's encoding of `(t, k)` gives
//! (`column_held`); every key index present is a sound and complete index of its column (`ix_held`). Readers:
//! `packed_rows`, `packed_column` (one whole column as typed borrowed slices, `PackedCol`, no copy), `key_index`
//! (the key index of a column, no copy).
use vstd::prelude::*;
use crate::gendb_entry::layout::PartView;
use crate::gendb_entry::stored::StoredParts;
use crate::gendb_entry::source_check::date32_val;
use crate::schema::schema_spec;
use crate::spec::text::lex_cmp;
use crate::spec::types::{Column, SqlType};
use crate::spec::value::{Row, Val};

pub mod format;
pub use format::*;

verus! {

/// Part 0 holds the layout.
pub const LAYOUT: usize = 0;

// ------------------------------------------------------------------------------------------------ the layout

/// The number of declared columns of table `t`.
pub open spec fn width(t: int) -> nat {
    schema_spec()[t].columns.len()
}

/// Declared column `k` of table `t`.
pub open spec fn column_of(t: int, k: int) -> Column {
    schema_spec()[t].columns[k]
}

/// The layout entries (part 0).
pub open spec fn layout_of(ps: Seq<PartView>) -> Seq<u64> {
    u64s(ps[0])
}

/// Where the column entries of table `t` start in the layout.
pub open spec fn tab_base(ps: Seq<PartView>, t: int) -> int {
    layout_of(ps)[t] as int
}

/// Entry `j` (0..8) of column `k` of table `t`.
pub open spec fn ent(ps: Seq<PartView>, t: int, k: int, j: int) -> u64 {
    layout_of(ps)[tab_base(ps, t) + 8 * k + j]
}

pub open spec fn col_kind(ps: Seq<PartView>, t: int, k: int) -> u64 { ent(ps, t, k, 0) }
pub open spec fn col_pos(ps: Seq<PartView>, t: int, k: int) -> int { ent(ps, t, k, 1) as int }
pub open spec fn col_scale(ps: Seq<PartView>, t: int, k: int) -> u64 { ent(ps, t, k, 2) }
pub open spec fn col_valid(ps: Seq<PartView>, t: int, k: int) -> u64 { ent(ps, t, k, 3) }
pub open spec fn col_ixs(ps: Seq<PartView>, t: int, k: int) -> u64 { ent(ps, t, k, 4) }
pub open spec fn col_ixlo(ps: Seq<PartView>, t: int, k: int) -> u64 { ent(ps, t, k, 5) }
pub open spec fn col_ixsp(ps: Seq<PartView>, t: int, k: int) -> u64 { ent(ps, t, k, 6) }
pub open spec fn col_ixpp(ps: Seq<PartView>, t: int, k: int) -> u64 { ent(ps, t, k, 7) }

/// Column `k` of `rows`.
pub open spec fn column_vals(rows: Seq<Row>, k: int) -> Seq<Val> {
    Seq::new(rows.len(), |i: int| rows[i][k])
}

/// Column `k` of table `t`, `rows`, is held by the parts: a well-formed encoding that fits the declared column,
/// whose values are the column's values row for row, and its key index (if any) sound and complete.
pub open spec fn column_held(ps: Seq<PartView>, rows: Seq<Row>, t: int, k: int) -> bool {
    let (kd, p, sc, v) = (col_kind(ps, t, k), col_pos(ps, t, k), col_scale(ps, t, k), col_valid(ps, t, k));
    &&& enc_ok(ps, kd, p, sc, v, rows.len() as int)
    &&& kind_fits(kd, sc, v, column_of(t, k).ty, column_of(t, k).nullable)
    &&& forall|i: int| 0 <= i < rows.len() ==> #[trigger] rows[i][k] == enc_value(ps, kd, p, sc, v, i)
    &&& ix_held(ps, column_vals(rows, k), col_ixs(ps, t, k), col_ixlo(ps, t, k), col_ixsp(ps, t, k), col_ixpp(ps, t, k))
}

/// Table `t`, `rows`, is held by the parts: at least one declared column, its layout entries inside the layout,
/// rows of one value per declared column, every column held by its encoding.
pub open spec fn table_held(ps: Seq<PartView>, rows: Seq<Row>, t: int) -> bool {
    &&& 1 <= width(t)
    &&& 0 <= tab_base(ps, t)
    &&& tab_base(ps, t) + 8 * width(t) <= layout_of(ps).len()
    &&& forall|i: int| 0 <= i < rows.len() ==> #[trigger] rows[i].len() == width(t)
    &&& forall|k: int| 0 <= k < width(t) ==> #[trigger] column_held(ps, rows, t, k)
}

/// The parts represent `rels`, one relation per table of the schema: the layout part, every table held.
pub open spec fn represents(ps: Seq<PartView>, rels: Seq<Seq<Row>>) -> bool {
    &&& rels.len() == schema_spec().len()
    &&& ps.len() >= 1
    &&& ps.len() <= usize::MAX
    &&& ps[0] is U64
    &&& rels.len() <= layout_of(ps).len()
    &&& layout_of(ps).len() <= usize::MAX
    &&& forall|t: int| 0 <= t < rels.len() ==> #[trigger] table_held(ps, rels[t], t)
}

/// One table: the parts determine it.
proof fn lemma_table_determines(ps: Seq<PartView>, a: Seq<Row>, b: Seq<Row>, t: int)
    requires
        table_held(ps, a, t),
        table_held(ps, b, t),
    ensures
        a == b,
{
    let w = width(t) as int;
    assert(column_held(ps, a, t, 0) && column_held(ps, b, t, 0));
    lemma_enc_rows(ps, col_kind(ps, t, 0), col_pos(ps, t, 0), col_scale(ps, t, 0), col_valid(ps, t, 0), a.len() as int, b.len() as int);
    assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
        assert forall|k: int| 0 <= k < w implies a[i][k] == b[i][k] by {
            assert(column_held(ps, a, t, k) && column_held(ps, b, t, k));
        }
        assert(a[i].len() == w && b[i].len() == w);
        assert(a[i] =~= b[i]);
    }
    assert(a =~= b);
}

/// Lossless: the parts determine the tables they represent.
pub proof fn lemma_represents_determines(ps: Seq<PartView>, a: Seq<Seq<Row>>, b: Seq<Seq<Row>>)
    requires
        represents(ps, a),
        represents(ps, b),
    ensures
        a == b,
{
    assert forall|t: int| 0 <= t < a.len() implies a[t] == b[t] by {
        assert(table_held(ps, a[t], t) && table_held(ps, b[t], t));
        lemma_table_determines(ps, a[t], b[t], t);
    }
    assert(a =~= b);
}

/// The same as `lemma_represents_determines`: the represented relations are unique.
pub proof fn lemma_represents_unique(ps: Seq<PartView>, a: Seq<Seq<Row>>, b: Seq<Seq<Row>>)
    requires
        represents(ps, a),
        represents(ps, b),
    ensures
        a == b,
{
    lemma_represents_determines(ps, a, b);
}

// ------------------------------------------------------------------------------------------------ readers

/// Dictionary codes, one per row, as stored.
pub enum Codes {
    U8(&'static [u8]),
    U16(&'static [u16]),
    U32(&'static [u32]),
    U64(&'static [u64]),
}

pub open spec fn codes_len(c: Codes) -> int {
    match c {
        Codes::U8(v) => v@.len() as int,
        Codes::U16(v) => v@.len() as int,
        Codes::U32(v) => v@.len() as int,
        Codes::U64(v) => v@.len() as int,
    }
}

pub open spec fn codes_at(c: Codes, i: int) -> int {
    match c {
        Codes::U8(v) => v@[i] as int,
        Codes::U16(v) => v@[i] as int,
        Codes::U32(v) => v@[i] as int,
        Codes::U64(v) => v@[i] as int,
    }
}

/// One column of the stored table, as typed borrowed slices (the whole column, no copy).
pub enum PackedCol {
    /// Integers (`integer`, or `bigint` whose values all fit), one per row.
    I32(&'static [i32]),
    /// Integers (`bigint`), one per row.
    I64(&'static [i64]),
    /// Numeric coefficients at the scale given, one per row.
    Num32(&'static [i32], u32),
    /// Numeric coefficients at the scale given, one per row.
    Num64(&'static [i64], u32),
    /// Numeric coefficients at the scale given, one per row.
    Num128(&'static [i128], u32),
    /// Dates: days since 1970-01-01, one per row.
    Date(&'static [i32]),
    /// A nullable column of one of the kinds above (`inner`), with its validity (0: NULL).
    Null(&'static [u8], NonText),
    /// Text: row `i` is dictionary entry `codes[i]` (entry `d` is `bytes[offs[d] .. offs[d + 1]]`, strictly
    /// increasing), NULL when `codes[i]` is the entry count.
    Dict { codes: Codes, offs: &'static [u64], bytes: &'static [u8] },
    /// Text (NOT NULL): row `i` is entry `codes[i]` of a sorted dictionary of at most 256 entries (entry `d` is
    /// `bytes[offs[d] .. offs[d + 1]]`).
    SDict { codes: &'static [u8], offs: &'static [u32], bytes: &'static [u8] },
    /// Text (NOT NULL): row `i` is `bytes[offs[i] .. offs[i + 1]]`.
    Text32 { offs: &'static [u32], bytes: &'static [u8] },
    /// Text (NOT NULL): row `i` is `bytes[offs[i] .. offs[i + 1]]`.
    Text64 { offs: &'static [i64], bytes: &'static [u8] },
}

/// The values of a nullable non-text column.
pub enum NonText {
    I32(&'static [i32]),
    I64(&'static [i64]),
    Num128(&'static [i128], u32),
    Date(&'static [i32]),
}

pub open spec fn nontext_len(c: NonText) -> int {
    match c {
        NonText::I32(v) => v@.len() as int,
        NonText::I64(v) => v@.len() as int,
        NonText::Num128(v, _) => v@.len() as int,
        NonText::Date(v) => v@.len() as int,
    }
}

pub open spec fn nontext_value(c: NonText, i: int) -> Val {
    match c {
        NonText::I32(v) => Val::Int(v@[i] as int),
        NonText::I64(v) => Val::Int(v@[i] as int),
        NonText::Num128(v, s) => Val::Num { coeff: v@[i] as int, scale: s as nat },
        NonText::Date(v) => date32_val(v@[i]),
    }
}

/// The SQL value of row `i` of a packed column.
pub open spec fn packed_value(c: PackedCol, i: int) -> Val {
    match c {
        PackedCol::I32(v) => Val::Int(v@[i] as int),
        PackedCol::I64(v) => Val::Int(v@[i] as int),
        PackedCol::Num32(v, s) => Val::Num { coeff: v@[i] as int, scale: s as nat },
        PackedCol::Num64(v, s) => Val::Num { coeff: v@[i] as int, scale: s as nat },
        PackedCol::Num128(v, s) => Val::Num { coeff: v@[i] as int, scale: s as nat },
        PackedCol::Date(v) => date32_val(v@[i]),
        PackedCol::Null(valid, inner) => if valid@[i] == 0 { Val::Null } else { nontext_value(inner, i) },
        PackedCol::Dict { codes, offs, bytes } => dict_value(offs@, bytes@, codes_at(codes, i)),
        PackedCol::SDict { codes, offs, bytes } => Val::Text(entry32_at(offs@, bytes@, codes@[i] as int)),
        PackedCol::Text32 { offs, bytes } => Val::Text(entry32_at(offs@, bytes@, i)),
        PackedCol::Text64 { offs, bytes } => Val::Text(text64_at(offs@, bytes@, i)),
    }
}

/// A packed column of `n` rows is well formed: one value (or validity byte) per row; dictionary codes at most the
/// entry count of a well-formed sorted dictionary; text offsets inside their bytes.
pub open spec fn packed_wf(c: PackedCol, n: int) -> bool {
    match c {
        PackedCol::I32(v) => v@.len() == n,
        PackedCol::I64(v) => v@.len() == n,
        PackedCol::Num32(v, _) => v@.len() == n,
        PackedCol::Num64(v, _) => v@.len() == n,
        PackedCol::Num128(v, _) => v@.len() == n,
        PackedCol::Date(v) => v@.len() == n,
        PackedCol::Null(valid, inner) => valid@.len() == n && nontext_len(inner) == n,
        PackedCol::Dict { codes, offs, bytes } => {
            &&& codes_len(codes) == n
            &&& dict_ok(offs@, bytes@)
            &&& forall|i: int| 0 <= i < n ==> 0 <= #[trigger] codes_at(codes, i) <= offs@.len() - 1
        },
        PackedCol::SDict { codes, offs, bytes } => sdict_wf(codes@, offs@, bytes@, n),
        PackedCol::Text32 { offs, bytes } => text32_wf(offs@, bytes@, n),
        PackedCol::Text64 { offs, bytes } => text64_wf(offs@, bytes@, n),
    }
}

/// The variant of a packed column follows its declared type `ty` (numerics: at the declared scale).
pub open spec fn packed_fits(c: PackedCol, ty: SqlType) -> bool {
    match c {
        PackedCol::I32(_) => ty is Int4 || ty is Int8,
        PackedCol::I64(_) => ty is Int8,
        PackedCol::Num32(_, s) => ty is Numeric && ty->Numeric_scale == s,
        PackedCol::Num64(_, s) => ty is Numeric && ty->Numeric_scale == s,
        PackedCol::Num128(_, s) => ty is Numeric && ty->Numeric_scale == s,
        PackedCol::Date(_) => ty is Date,
        PackedCol::Null(_, inner) => match inner {
            NonText::I32(_) => ty is Int4 || ty is Int8,
            NonText::I64(_) => ty is Int8,
            NonText::Num128(_, s) => ty is Numeric && ty->Numeric_scale == s,
            NonText::Date(_) => ty is Date,
        },
        PackedCol::Dict { .. } => is_text_type(ty),
        PackedCol::SDict { .. } => is_text_type(ty),
        PackedCol::Text32 { .. } => is_text_type(ty),
        PackedCol::Text64 { .. } => is_text_type(ty),
    }
}

/// Where table `t`'s column entries start in the layout.
fn read_base(st: &mut StoredParts, t: usize, Ghost(rels): Ghost<Seq<Seq<Row>>>) -> (b: usize)
    requires
        represents(old(st)@, rels),
        t < rels.len(),
    ensures
        final(st)@ == old(st)@,
        b as int == tab_base(old(st)@, t as int),
        b as int + 8 * width(t as int) <= layout_of(old(st)@).len(),
{
    proof {
        assert(table_held(st@, rels[t as int], t as int));
    }
    let d = st.extent_u64(LAYOUT, t, t + 1);
    d[0] as usize
}

/// The eight layout entries of column `c` of table `t` (kind, first part, scale, validity part, index status,
/// biased smallest key, index starts part, index permutation part).
fn read_entries(st: &mut StoredParts, t: usize, c: usize, Ghost(rels): Ghost<Seq<Seq<Row>>>) -> (r: &'static [u64])
    requires
        represents(old(st)@, rels),
        t < rels.len(),
        c < width(t as int),
    ensures
        final(st)@ == old(st)@,
        r@.len() == 8,
        forall|j: int| 0 <= j < 8 ==> #[trigger] r@[j] == ent(old(st)@, t as int, c as int, j),
{
    let ghost ps = st@;
    let b = read_base(st, t, Ghost(rels));
    let lay = st.extent_u64(LAYOUT, b + 8 * c, b + 8 * c + 8);
    proof {
        assert forall|j: int| 0 <= j < 8 implies #[trigger] lay@[j] == ent(ps, t as int, c as int, j) by {
            assert(lay@[j] == layout_of(ps)[b + 8 * c + j]);
        }
    }
    lay
}

/// The four encoding entries of column `c` of table `t` (kind, first part, scale, validity part).
fn read_layout(st: &mut StoredParts, t: usize, c: usize, Ghost(rels): Ghost<Seq<Seq<Row>>>) -> (r: (u64, usize, u64, u64))
    requires
        represents(old(st)@, rels),
        t < rels.len(),
        c < width(t as int),
    ensures
        final(st)@ == old(st)@,
        r.0 == col_kind(old(st)@, t as int, c as int),
        r.1 as int == col_pos(old(st)@, t as int, c as int),
        r.2 == col_scale(old(st)@, t as int, c as int),
        r.3 == col_valid(old(st)@, t as int, c as int),
        enc_ok(old(st)@, r.0, r.1 as int, r.2, r.3, rels[t as int].len() as int),
{
    proof {
        assert(table_held(st@, rels[t as int], t as int));
        assert(column_held(st@, rels[t as int], t as int, c as int));
    }
    let lay = read_entries(st, t, c, Ghost(rels));
    let kd = lay[0];
    let p = lay[1];
    let sc = lay[2];
    let v = lay[3];
    (kd, p as usize, sc, v)
}

/// Number of stored rows of table `t`.
pub fn packed_rows(st: &mut StoredParts, t: usize, Ghost(rels): Ghost<Seq<Seq<Row>>>) -> (n: usize)
    requires
        represents(old(st)@, rels),
        t < rels.len(),
    ensures
        final(st)@ == old(st)@,
        n == rels[t as int].len(),
{
    proof {
        assert(table_held(st@, rels[t as int], t as int));
    }
    let (kd, p, _sc, _v) = read_layout(st, t, 0, Ghost(rels));
    if kd == KIND_TEXT32 {
        st.part_len(p + 3) - 1
    } else if kd == KIND_TEXT64 {
        st.part_len(p + 4) - 1
    } else {
        // Every other encoding's first part holds one element per row (values or codes).
        st.part_len(p)
    }
}

/// A text column read from its slots at `p` (kind `kd`), whole.
fn text_column(st: &mut StoredParts, kd: u64, p: usize, Ghost(n): Ghost<int>) -> (r: PackedCol)
    requires
        is_text_kind(kd),
        old(st)@.len() <= usize::MAX,
        enc_ok(old(st)@, kd, p as int, 0, NO_PART, n),
    ensures
        final(st)@ == old(st)@,
        packed_wf(r, n),
        r is Dict || r is SDict || r is Text32 || r is Text64,
        forall|i: int| 0 <= i < n ==> #[trigger] packed_value(r, i) == enc_value(old(st)@, kd, p as int, 0, NO_PART, i),
{
    let ghost ps = st@;
    if kd == KIND_DICT {
        let (l0, l1, l2) = (st.part_len(p), st.part_len(p + 1), st.part_len(p + 2));
        let offs = st.extent_u64(p + 1, 0, l1);
        let bytes = st.extent_u8(p + 2, 0, l2);
        proof {
            assert(offs@ =~= u64s(ps[p + 1]));
            assert(bytes@ =~= u8s(ps[p + 2]));
        }
        // The code width is the narrowest that holds the entry count (the code of NULL).
        let codes = if l1 <= 0x100 {
            let x = st.extent_u8(p, 0, l0);
            proof { assert(x@ =~= ps[p as int]->U8_0); }
            Codes::U8(x)
        } else if l1 <= 0x1_0000 {
            let x = st.extent_u16(p, 0, l0);
            proof { assert(x@ =~= ps[p as int]->U16_0); }
            Codes::U16(x)
        } else if l1 as u64 <= 0x1_0000_0000u64 {
            let x = st.extent_u32(p, 0, l0);
            proof { assert(x@ =~= ps[p as int]->U32_0); }
            Codes::U32(x)
        } else {
            let x = st.extent_u64(p, 0, l0);
            proof { assert(x@ =~= ps[p as int]->U64_0); }
            Codes::U64(x)
        };
        proof {
            assert(codes_len(codes) == code_len(ps[p as int]));
            assert forall|i: int| 0 <= i < n implies #[trigger] codes_at(codes, i) == code_at(ps[p as int], i) by {}
        }
        PackedCol::Dict { codes, offs, bytes }
    } else if kd == KIND_SDICT {
        let (l0, l3, l2) = (st.part_len(p), st.part_len(p + 3), st.part_len(p + 2));
        let codes = st.extent_u8(p, 0, l0);
        let offs = st.extent_u32(p + 3, 0, l3);
        let bytes = st.extent_u8(p + 2, 0, l2);
        proof {
            assert(codes@ =~= u8s(ps[p as int]));
            assert(offs@ =~= u32s(ps[p + 3]));
            assert(bytes@ =~= u8s(ps[p + 2]));
        }
        PackedCol::SDict { codes, offs, bytes }
    } else if kd == KIND_TEXT32 {
        let (l3, l2) = (st.part_len(p + 3), st.part_len(p + 2));
        let offs = st.extent_u32(p + 3, 0, l3);
        let bytes = st.extent_u8(p + 2, 0, l2);
        proof {
            assert(offs@ =~= u32s(ps[p + 3]));
            assert(bytes@ =~= u8s(ps[p + 2]));
        }
        PackedCol::Text32 { offs, bytes }
    } else {
        let (l4, l2) = (st.part_len(p + 4), st.part_len(p + 2));
        let offs = st.extent_i64(p + 4, 0, l4);
        let bytes = st.extent_u8(p + 2, 0, l2);
        proof {
            assert(offs@ =~= i64s(ps[p + 4]));
            assert(bytes@ =~= u8s(ps[p + 2]));
        }
        PackedCol::Text64 { offs, bytes }
    }
}

/// Column `c` of table `t`, whole, as typed borrowed slices: row `i` of the column is `packed_value(r, i)`.
pub fn packed_column(st: &mut StoredParts, t: usize, c: usize, Ghost(rels): Ghost<Seq<Seq<Row>>>) -> (r: PackedCol)
    requires
        represents(old(st)@, rels),
        t < rels.len(),
        c < width(t as int),
    ensures
        final(st)@ == old(st)@,
        packed_wf(r, rels[t as int].len() as int),
        packed_fits(r, column_of(t as int, c as int).ty),
        forall|i: int| 0 <= i < rels[t as int].len() ==> #[trigger] rels[t as int][i][c as int] == packed_value(r, i),
{
    let ghost ps = st@;
    let ghost rows = rels[t as int];
    let ghost n = rows.len() as int;
    proof {
        assert(table_held(ps, rows, t as int));
        assert(column_held(ps, rows, t as int, c as int));
    }
    let (kd, p, sc, v) = read_layout(st, t, c, Ghost(rels));
    if is_text_kind_exec(kd) {
        proof {
            assert(sc == 0 && v == NO_PART);
        }
        let r = text_column(st, kd, p, Ghost(n));
        proof {
            assert forall|i: int| 0 <= i < n implies #[trigger] rows[i][c as int] == packed_value(r, i) by {
                assert(rows[i][c as int] == enc_value(ps, kd, p as int, sc, v, i));
            }
        }
        return r;
    }
    let len = st.part_len(p);
    if kd == KIND_NUM32 {
        // Never with a validity part.
        let x = st.extent_i32(p, 0, len);
        proof { assert(x@ =~= i32s(ps[p as int])); }
        return PackedCol::Num32(x, sc as u32);
    }
    if kd == KIND_NUM64 {
        // Never with a validity part.
        let x = st.extent_i64(p, 0, len);
        proof { assert(x@ =~= i64s(ps[p as int])); }
        return PackedCol::Num64(x, sc as u32);
    }
    let inner = if kd == KIND_INT32 {
        let x = st.extent_i32(p, 0, len);
        proof { assert(x@ =~= i32s(ps[p as int])); }
        NonText::I32(x)
    } else if kd == KIND_DATE {
        let x = st.extent_i32(p, 0, len);
        proof { assert(x@ =~= i32s(ps[p as int])); }
        NonText::Date(x)
    } else if kd == KIND_INT64 {
        let x = st.extent_i64(p, 0, len);
        proof { assert(x@ =~= i64s(ps[p as int])); }
        NonText::I64(x)
    } else {
        let x = st.extent_i128(p, 0, len);
        proof { assert(x@ =~= i128s(ps[p as int])); }
        NonText::Num128(x, sc as u32)
    };
    proof {
        assert(nontext_len(inner) == n);
        assert forall|i: int| 0 <= i < n && (v == NO_PART || u8s(ps[v as int])[i] != 0)
            implies #[trigger] nontext_value(inner, i) == rows[i][c as int] by {
            assert(rows[i][c as int] == enc_value(ps, kd, p as int, sc, v, i));
        }
    }
    if v != NO_PART {
        let vl = st.part_len(v as usize);
        let valid = st.extent_u8(v as usize, 0, vl);
        proof {
            assert(valid@ =~= u8s(ps[v as int]));
            assert forall|i: int| 0 <= i < n implies #[trigger] rows[i][c as int] == packed_value(PackedCol::Null(valid, inner), i) by {
                assert(rows[i][c as int] == enc_value(ps, kd, p as int, sc, v, i));
                if valid@[i] != 0 {
                    assert(nontext_value(inner, i) == rows[i][c as int]);
                }
            }
        }
        PackedCol::Null(valid, inner)
    } else {
        match inner {
            NonText::I32(x) => PackedCol::I32(x),
            NonText::I64(x) => PackedCol::I64(x),
            NonText::Num128(x, s) => PackedCol::Num128(x, s),
            NonText::Date(x) => PackedCol::Date(x),
        }
    }
}

// ------------------------------------------------------------------------------------------------ key indexes

/// The key index of one column, as borrowed slices (no copy): the rows of key `lo + j` are, in increasing order,
/// the rows of positions `starts[j] .. starts[j + 1]` (`ix_row`).
pub struct KeyIndex {
    /// The smallest key.
    pub lo: i64,
    /// The column is sorted ascending: positions are rows, `perm` is empty.
    pub sorted: bool,
    /// Bucket starts, one more than the keys `lo .. lo + starts.len() - 1`.
    pub starts: &'static [u32],
    /// The rows by key (stable), when not sorted.
    pub perm: &'static [u32],
}

/// `ix` is a sound and complete key index of column `c` of `rows` (`index_ok`).
pub open spec fn key_index_ok(ix: KeyIndex, rows: Seq<Row>, c: int) -> bool {
    index_ok(ix.lo as int, ix.sorted, ix.starts@, ix.perm@, rows, c)
}

/// The key index entries of a held column, when present, name a sound and complete index of the column.
proof fn lemma_ix_rows(ps: Seq<PartView>, rows: Seq<Row>, t: int, c: int)
    requires
        column_held(ps, rows, t, c),
        col_ixs(ps, t, c) != IX_NONE,
    ensures
        ({
            let (st, lb, sp, pp) = (col_ixs(ps, t, c), col_ixlo(ps, t, c), col_ixsp(ps, t, c), col_ixpp(ps, t, c));
            &&& sp < ps.len() && pp < ps.len()
            &&& ps[sp as int] is U32 && ps[pp as int] is U32
            &&& u32s(ps[sp as int]).len() <= u32::MAX
            &&& rows.len() < u32::MAX
            &&& lb <= u32::MAX
            &&& index_ok(lb - LO_BIAS, st == IX_SORTED, u32s(ps[sp as int]), u32s(ps[pp as int]), rows, c)
        }),
{
    let (st, lb, sp, pp) = (col_ixs(ps, t, c), col_ixlo(ps, t, c), col_ixsp(ps, t, c), col_ixpp(ps, t, c));
    let vs = column_vals(rows, c);
    assert(ix_held(ps, vs, st, lb, sp, pp));
    assert forall|i: int| 0 <= i < rows.len() implies #[trigger] rows[i][c] == vs[i] by {}
    lemma_vindex_rows(lb - LO_BIAS, st == IX_SORTED, u32s(ps[sp as int]), u32s(ps[pp as int]), vs, rows, c);
}

/// Column `c` of table `t` is held.
proof fn lemma_held(ps: Seq<PartView>, rels: Seq<Seq<Row>>, t: int, c: int)
    requires
        represents(ps, rels),
        0 <= t < rels.len(),
        0 <= c < width(t),
    ensures
        column_held(ps, rels[t], t, c),
{
    assert(table_held(ps, rels[t], t));
}

/// The key index of column `c` of table `t` (at most three requests and two part lengths): `None` when the column
/// carries no index (the plan asked for none, or the builder's checks failed: a nullable or non-integer column, keys
/// outside the `i32` range, a key range above `4 * rows + 1024`, or no rows).
pub fn key_index(st: &mut StoredParts, t: usize, c: usize, Ghost(rels): Ghost<Seq<Seq<Row>>>) -> (r: Option<KeyIndex>)
    requires
        represents(old(st)@, rels),
        t < rels.len(),
        c < width(t as int),
    ensures
        final(st)@ == old(st)@,
        r matches Some(ix) ==> key_index_ok(ix, rels[t as int], c as int) && ix.starts@.len() <= u32::MAX
            && rels[t as int].len() < u32::MAX,
{
    let ghost ps = st@;
    let ghost rows = rels[t as int];
    let lay = read_entries(st, t, c, Ghost(rels));
    let status = lay[4];
    let lb = lay[5];
    let sp = lay[6];
    let pp = lay[7];
    if status == IX_NONE {
        return None;
    }
    proof {
        assert(status == col_ixs(ps, t as int, c as int));
        assert(lb == col_ixlo(ps, t as int, c as int));
        assert(sp == col_ixsp(ps, t as int, c as int));
        assert(pp == col_ixpp(ps, t as int, c as int));
        lemma_held(ps, rels, t as int, c as int);
        lemma_ix_rows(ps, rows, t as int, c as int);
    }
    let ls = st.part_len(sp as usize);
    let starts = st.extent_u32(sp as usize, 0, ls);
    let lp = st.part_len(pp as usize);
    let perm = st.extent_u32(pp as usize, 0, lp);
    proof {
        assert(starts@ =~= u32s(ps[sp as int]));
        assert(perm@ =~= u32s(ps[pp as int]));
    }
    let lo = lb as i64 - LO_BIAS as i64;
    let ix = KeyIndex { lo, sorted: status == IX_SORTED, starts, perm };
    Some(ix)
}

} // verus!
